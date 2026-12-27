import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s23998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965375500340) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 1008906379203444790) (lf 14966579351) (lf 14966579351)) (node (lf 14564253833) (lf 6494019617145101828134) (lf 14564253833) (lf 14564253833)) (lf 7584210991)) (node (node (lf 1155085) (lf 810731502924365848) (lf 1155085) (lf 1155085)) (node (lf 860199) (lf 1044909888193232904) (lf 860199) (lf 860199)) (lf 1728595) (lf 210014640521278)) (node (node (lf 12013723795) (lf 8486322014807327686684) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8191102041038283653128) (lf 12148170899) (lf 12148170899)) (lf 14564384981) (lf 3309887)) (node (node (lf 2214797321) (lf 1117010363385823276) (lf 2214797321) (lf 2214797321)) (node (lf 4094074909) (lf 8559964871516177481748) (lf 4094074909) (lf 4094074909)) (lf 7181492323) (lf 3473779))) (node (node (node (lf 1204363) (lf 1035930178205564986) (lf 1204363) (lf 1204363)) (node (lf 123705863938201) (lf 9150620990736868098106) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044953874766004360) (lf 8781587019075087368230) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 958563)) (node (node (lf 1187979) (lf 837753100688637976) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 999890384593862694) (lf 58827831877675) (lf 58827831877675)) (lf 118761551708356) (lf 3326217)) (node (node (lf 99516339658901) (lf 1116978477548535836) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309031) (lf 8781623031379431981064) (lf 4228309031) (lf 4228309031)) (lf 15101272217) (lf 3490125)) (node (node (lf 972865490711134344) (lf 8264979113515059462196) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12752126112) (lf 7969714098252183502870) (lf 12752126112) (lf 12752126112)) (lf 1892455) (lf 3539325))) (node (node (node (lf 10000343173) (lf 126453166194790) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 136347495776332) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 8781695125257353756746) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 1140957193) (lf 9150548914451132366872) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 7453115184498247565320) (lf 3288719403) (lf 3288719403)) (lf 103367511432038389123694614) (lf 3326231)) (node (node (lf 47832447000599) (lf 98961147199532) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8191020978444014092300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820749) (lf 3342681)) (node (node (lf 18143888187405) (lf 8265105214304626065460) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 7674737329858134196246) (lf 15235375299) (lf 15235375299)) (lf 128108608413863) (lf 83567984181259))) (node (node (node (lf 1368199) (lf 9150287705672744402968) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 9150593984532266614870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972619) (lf 16577650871)) (node (node (lf 14026940553) (lf 85769423519772) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 8191047997842755108872) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061472918) (lf 3260715)) (node (node (lf 7895918115861830975622) (lf 102259682132012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576115739) (lf 7010483400919983849484) (lf 34638576115739) (lf 34638576115739)) (lf 53332690018385) (lf 3457383)) (node (node (lf 4228128799) (lf 954863182198439990) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 7674755346455666966554) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584161895) (lf 98959536521223)))) (node (node (node (node (lf 286731) (lf 954863185889493046) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 9150620988537844842550) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638143173) (lf 7453277330577507614758) (lf 15638143173) (lf 15638143173)) (lf 16040902830)) (node (node (lf 81000833945388945089052676) (lf 819738700165857304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046832165) (lf 747674511809495052) (lf 7046832165) (lf 7046832165)) (lf 1745107) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 837755297698627612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8560081958509419560968) (lf 12550824099) (lf 12550824099)) (lf 136904298930391) (lf 3195205)) (node (node (lf 88520954929301) (lf 1117019159478976556) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341791) (lf 7010456383720266088468) (lf 4228341791) (lf 4228341791)) (lf 1859779) (lf 3424633))) (node (node (node (lf 1597587) (lf 136347495530507) (lf 1597587) (lf 1597587)) (node (lf 15100813465) (lf 1035944469373550668) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 8781650069469870669862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 679987)) (node (node (lf 1695889) (lf 963853888912982040) (lf 1695889) (lf 1695889)) (node (lf 95668988559498) (lf 999895882152001584) (lf 95668988559498) (lf 95668988559498)) (lf 118761551593620) (lf 3211535)) (node (node (lf 117110136316053) (lf 954848890023739420) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 5682263784414951669772) (lf 34638307581975) (lf 34638307581975)) (lf 14967005387) (lf 3260753)) (node (node (lf 10404224882845061103626) (lf 9150422829054728552500) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033730115) (lf 6494001593950499291158) (lf 5033730115) (lf 5033730115)) (lf 61029808365639) (lf 3441023))) (node (node (node (lf 11074117765) (lf 136348770959466) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 9150548947436481200212) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 8781695132953935151192) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 2214731785) (lf 1035911484293300248) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 5903624711100845686792) (lf 3154468903) (lf 3154468903)) (lf 122610110881991) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 1035926877187244076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450585) (lf 7231799293808627335180) (lf 450585) (lf 450585)) (lf 6510338135) (lf 3293535)) (node (node (lf 85837127663780156267462668) (lf 1008905279691817012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295802051) (lf 8560262110191096102934) (lf 14295802051) (lf 14295802051)) (lf 135805726941383) (lf 963853892469833752))) (node (node (node (lf 10268778629) (lf 83567984345112) (lf 10268778629) (lf 10268778629)) (node (lf 819750800901554310) (lf 1117010363386036310) (lf 819750800901554310) (lf 819750800901554310)) (lf 16040845519) (lf 13872496543863466164312)) (node (node (lf 7674638256168252833928) (lf 810733699934355484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 6125057697579801018376) (lf 1450033) (lf 1450033)) (lf 66526426882133) (lf 3522861)) (node (node (lf 1253401) (lf 102261695397932) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 8781397853597086302220) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12986944728738600517712) (lf 3457387)) (node (node (lf 6375596059) (lf 100062672289846) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 8781415878990712094752) (lf 15503843527) (lf 15503843527)) (lf 1908967) (lf 116557561364524)))) (node (node (node (node (lf 548899) (lf 100064887128118) (lf 548899) (lf 548899)) (node (lf 10625756950164884619280) (lf 1008908577555447866) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335753) (lf 8560145025396877279270) (lf 14564335753) (lf 14564335753)) (lf 131407076245678)) (node (node (lf 85771571798154) (lf 8486322012608304431128) (lf 85771571798154) (lf 85771571798154)) (node (lf 401417) (lf 1044912087216488460) (lf 401417) (lf 401417)) (lf 14430134467) (lf 3350935)) (node (node (lf 46731190542357) (lf 837755299711893532) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074901) (lf 7674728314962298044424) (lf 4094074901) (lf 4094074901)) (lf 136903762043033) (lf 3260743)) (node (node (lf 119307817394327) (lf 7822239241346715402292) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819325087) (lf 6125039689778361270292) (lf 12819325087) (lf 12819325087)) (lf 15638225093) (lf 3187075))) (node (node (node (lf 872488965) (lf 116557561593940) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1008923970718318668) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 8560145030894435418160) (lf 44535388921925) (lf 44535388921925)) (lf 2023603)) (node (node (lf 1302663) (lf 7896161310237346398232) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 936859781019861066) (lf 26941055131661) (lf 26941055131661)) (lf 52232775721031) (lf 3326223)) (node (node (lf 6641530511650192507012) (lf 9150548916650155622428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 6272559594774731063308) (lf 105015642742935) (lf 105015642742935)) (lf 14899888330) (lf 3424597)) (node (node (lf 12550660251) (lf 98963563315252) (lf 12550660251) (lf 12550660251)) (node (lf 13356277955) (lf 7010528442413815775254) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798918) (lf 100064886702087))) (node (node (node (lf 13221798021) (lf 702645107706527768) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 9150593983432754987092) (lf 12148056227) (lf 12148056227)) (lf 6375989319) (lf 7986798679)) (node (node (lf 5436088337) (lf 1116976278525575192) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 5903633718300100444168) (lf 7449468967) (lf 7449468967)) (lf 122609976631495) (lf 3244321)) (node (node (lf 100615582834835) (lf 100060658843692) (lf 100615582834835) (lf 100615582834835)) (node (lf 991285) (lf 6051225687487578062860) (lf 991285) (lf 991285)) (lf 15101321423) (lf 3408225)) (node (node (lf 720662262378037388) (lf 1035926877858742324) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295801989) (lf 6125039693076896153626) (lf 14295801989) (lf 14295801989)) (lf 9076870068535266394310) (lf 1116976279800709144))) (node (node (node (lf 106507) (lf 1116976278525018136) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 123152819372128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53331750395921) (lf 16712122584)) (node (node (lf 1812127763) (lf 810733701947621404) (lf 1812127763) (lf 1812127763)) (node (lf 11879694480) (lf 8781388844198808289288) (lf 11879694480) (lf 11879694480)) (lf 66526426882073) (lf 3309881)) (node (node (lf 2214797335) (lf 123151745384492) (lf 2214797335) (lf 2214797335)) (node (lf 104466155454634) (lf 8560081960708442816524) (lf 104466155454634) (lf 104466155454634)) (lf 123710025179345) (lf 3375473)) (node (node (lf 10805829787) (lf 8486457137089800208438) (lf 10805829787) (lf 10805829787)) (node (lf 14027382981) (lf 8191102056431446442020) (lf 14027382981) (lf 14027382981)) (lf 1630363545429098570) (lf 9329000492)))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 1335429) (lf 1335429)) (node (lf 10805829785) (lf 9150539925943575281722) (lf 10805829785) (lf 10805829785)) (node (lf 972891882010476680) (lf 8781541983078813581350) (lf 972891882010476680) (lf 972891882010476680)) (lf 1657386792662138960)) (node (node (lf 385035) (lf 837753098675372056) (lf 385035) (lf 385035)) (node (lf 10920940892388130586632) (lf 792721503199559712) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 102762974726248130400632900) (lf 3383707)) (node (node (lf 99516071190675) (lf 1008892084881031196) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148162708) (lf 8560199052099731406856) (lf 12148162708) (lf 12148162708)) (lf 16711885013) (lf 3195211)) (node (node (lf 119307817394313) (lf 819754095341912116) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819243169) (lf 8781370836397368541204) (lf 12819243169) (lf 12819243169)) (lf 1908901) (lf 3416479))) (node (node (node (lf 4630618117) (lf 117657073221718) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 123152819290188) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 7674755370644922777670) (lf 44535388872717) (lf 44535388872717)) (lf 135255098540210)) (node (node (lf 1695903) (lf 9150539907251877609496) (lf 1695903) (lf 1695903)) (node (lf 11068262641749675245580) (lf 1071978764957499486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 52232641372183) (lf 3211543)) (node (node (lf 7822230220957683957892) (lf 9150620974244193681436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 7305577262904345001996) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122059885199514) (lf 3408215)) (node (node (lf 18143888236565) (lf 8486457135990288580660) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 8560145016600784257046) (lf 13624729795) (lf 13624729795)) (lf 128108608643239) (lf 819738704393715736))) (node (node (node (lf 319495) (lf 702645109854011416) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 116555749605460) (lf 6912532515) (lf 6912532515)) (lf 14027448519) (lf 16712130775)) (node (node (lf 11879456909) (lf 85767007600668) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 7969669054559328321544) (lf 12819243183) (lf 12819243183)) (lf 9076798002144061571270) (lf 3260711)) (node (node (lf 118209782161559) (lf 1035927976698888236) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 7453178237092054122508) (lf 1531963) (lf 1531963)) (lf 14967038159) (lf 3514795)) (node (node (lf 87971467526284) (lf 1116991671688364084) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687883331) (lf 8560036932408750424090) (lf 56630687883331) (lf 56630687883331)) (lf 9076870068535266164902) (lf 85771235721244))) (node (node (node (lf 1155211) (lf 7822230218754297856024) (lf 1155211) (lf 1155211)) (node (lf 401447) (lf 1117019159479058534) (lf 401447) (lf 401447)) (lf 12396716473473078771728) (lf 208914994659388)) (node (node (lf 10403094675) (lf 819740899189112860) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 7305658325498614562824) (lf 3959840787) (lf 3959840787)) (lf 66526963769369) (lf 3522875)) (node (node (lf 5972893719) (lf 116555346772012) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 5903633724897170210836) (lf 4094124085) (lf 4094124085)) (lf 123709958062240) (lf 3482023)) (node (node (lf 10671579287) (lf 8265105215404137693238) (lf 10671579287) (lf 10671579287)) (node (lf 14564335815) (lf 8560081973902582349860) (lf 14564335815) (lf 14564335815)) (lf 62129856929895) (lf 819754097556504628))))) (node (node (node (node (node (lf 155653) (lf 98965375549492) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 1008906379606097974) (lf 14966841503) (lf 14966841503)) (node (lf 15637995657) (lf 7010528451209908797478) (lf 15637995657) (lf 15637995657)) (lf 7449960551)) (node (node (lf 42333143932933) (lf 810731503327019032) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046750217) (lf 666609718516678668) (lf 7046750217) (lf 7046750217)) (lf 5839167571) (lf 210014103650366)) (node (node (lf 14161207443) (lf 819740901202378780) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8560036922513145774088) (lf 12550856883) (lf 12550856883)) (lf 136903762043093) (lf 3350935)) (node (node (lf 48930482233353) (lf 123152416636972) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094009373) (lf 6051225691885624573972) (lf 4094009373) (lf 4094009373)) (lf 6913024067) (lf 3252619))) (node (node (node (lf 1335435) (lf 102263910383674) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 1116994970223247418) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8191327237512327004198) (lf 1663051) (lf 1663051)) (lf 974947)) (node (node (lf 1187975) (lf 837753101091291160) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1044926380867649574) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 118761551708308) (lf 3244301)) (node (node (lf 117108525703317) (lf 7896161312436369653788) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309015) (lf 8560289124092278980616) (lf 4228309015) (lf 4228309015)) (lf 136904298930329) (lf 3178833)) (node (node (lf 972865490711117960) (lf 8486340042399976734772) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1441952) (lf 8560009908611962896406) (lf 1441952) (lf 1441952)) (lf 61029942616135) (lf 3359103))) (node (node (node (lf 11074084997) (lf 126451354222603) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 136347495825484) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 8560262142076933308496) (lf 5436465227) (lf 5436465227)) (lf 991351)) (node (node (lf 2214731789) (lf 8486511163792654336024) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 7674476113383164837896) (lf 3288719399) (lf 3288719399)) (lf 122610110882003) (lf 3195163)) (node (node (lf 47830836371475) (lf 954862082686615596) (lf 47830836371475) (lf 47830836371475)) (node (lf 450613) (lf 8559955859918876213260) (lf 450613) (lf 450613)) (lf 6241820701) (lf 3211615)) (node (node (lf 33537319477269) (lf 963869283418030132) (lf 33537319477269) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 8191246163922941165590) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526599) (lf 954846693215076376))) (node (node (node (lf 1630343) (lf 810731499300421656) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 1035945569556414550) (lf 127005338427555) (lf 127005338427555)) (lf 16040714443) (lf 1117028512710705334)) (node (node (lf 11879587985) (lf 1116978477548273692) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8559982879317617229832) (lf 12819226791) (lf 12819226791)) (lf 9076798001593970114710) (lf 3309867)) (node (node (lf 7896026202252887867526) (lf 954865381221548076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 7453205258689818394636) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018337) (lf 3359083)) (node (node (lf 6375612447) (lf 963870381587398710) (lf 6375612447) (lf 6375612447)) (node (lf 14430036163) (lf 8191291202118238208026) (lf 14430036163) (lf 14430036163)) (lf 8121032807) (lf 98959536521227)))) (node (node (node (node (lf 548875) (lf 963870385144250422) (lf 548875) (lf 548875)) (node (lf 53328528777233) (lf 1116992771199942710) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564237449) (lf 8560081975002093977638) (lf 14564237449) (lf 14564237449)) (lf 131407076245678)) (node (node (lf 81000834017446539126980612) (lf 7822239225953552613400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 303113) (lf 792710508083281932) (lf 303113) (lf 303113)) (lf 14295916739) (lf 3260675)) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8781442887394336833544) (lf 12550824083) (lf 12550824083)) (lf 123709622509721) (lf 3162439)) (node (node (lf 84122774184073) (lf 136347495776300) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732412989545260630046) (lf 7453178241490100633620) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1859747) (lf 3449251))) (node (node (node (lf 1597603) (lf 136348770959436) (lf 1597603) (lf 1597603)) (node (lf 15100813457) (lf 116555346772044) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 8781695105466144456742) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13651122103079349665842)) (node (node (lf 1302667) (lf 1035911484024651800) (lf 1302667) (lf 1302667)) (node (lf 102266259726474) (lf 936853183950094398) (lf 102266259726474) (lf 102266259726474)) (lf 1761367) (lf 3244303)) (node (node (lf 99516339626117) (lf 954848890426392604) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 5903624713299868942348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14967005339) (lf 3342673)) (node (node (lf 10671595675) (lf 954862082686812212) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 8191102048734865047574) (lf 5033746499) (lf 5033746499)) (lf 56631493189671) (lf 3473791))) (node (node (node (lf 13221601413) (lf 136347495825415) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 8486511196778003169364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 974951)) (node (node (lf 3288473609) (lf 1035911484695953432) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 7674512142180183867400) (lf 4228243499) (lf 4228243499)) (lf 122610110881943) (lf 3522845)) (node (node (lf 84023517546408279848181766) (lf 98963563118636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 991287) (lf 7453160222693544607756) (lf 991287) (lf 991287)) (lf 6510338127) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 1008905280094470196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 8781650060673777647638) (lf 1614019) (lf 1614019)) (lf 135805726941351) (lf 1008889888743620632))) (node (node (node (lf 10268844169) (lf 954846689523761176) (lf 10268844169) (lf 10268844169)) (node (lf 1035923583015338118) (lf 1035951066711900256) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1712209) (lf 136905775456473)) (node (node (lf 1204243) (lf 7822230220953321111580) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 6493992579054663139336) (lf 7583703087) (lf 7583703087)) (lf 48934106603545) (lf 3522869)) (node (node (lf 18143619768341) (lf 102262098051116) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584825526706189451290) (lf 7010528436916257636364) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12986944728738600517664) (lf 3539307)) (node (node (lf 4228112407) (lf 1116992771199696950) (lf 4228112407) (lf 4228112407)) (node (lf 15503909063) (lf 8560262115688654241824) (lf 15503909063) (lf 15503909063)) (lf 16712016103) (lf 117657073008684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064887177270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164750401552) (lf 1116994970222952506) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638077577) (lf 8781505954281794551846) (lf 15638077577) (lf 15638077577)) (lf 62129856913489)) (node (node (lf 85771370446980) (lf 819738702179123224) (lf 85771370446980) (lf 85771370446980)) (node (lf 860209) (lf 936830094205911060) (lf 860209) (lf 860209)) (lf 14430134419) (lf 3449251)) (node (node (lf 46732801155093) (lf 837755300114546716) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 7674737322161552801800) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15101272277) (lf 3293511)) (node (node (lf 119307280507017) (lf 7896026217641687826484) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 6272613642368306118676) (lf 12819292335) (lf 12819292335)) (lf 15638225061) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1117009265149542484) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1117010363385823308) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140427) (lf 8781695110963702595632) (lf 51132727140427) (lf 51132727140427)) (lf 1859795)) (node (node (lf 1433735) (lf 8265096191712208519192) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 999910175803162698) (lf 24741897609229) (lf 24741897609229)) (lf 52232775720983) (lf 3424531)) (node (node (lf 7822122132367603810436) (lf 1008892085954936860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 6493920523659648335884) (lf 135802505322663) (lf 135802505322663)) (lf 14899888282) (lf 3490133)) (node (node (lf 12550627475) (lf 1116991671688069172) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 7674611229068567592982) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798886) (lf 83572212203544))) (node (node (node (lf 7231862348606289805445) (lf 6641530511643681980440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1035944469642133588) (lf 12148056197) (lf 12148056197)) (lf 7449731143) (lf 7986798647)) (node (node (lf 5436219409) (lf 810733698323677212) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 6124994647185017716744) (lf 7449600047) (lf 7449600047)) (lf 122609976631447) (lf 3277089)) (node (node (lf 118207768879251) (lf 954863182198259756) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120606745) (lf 6125012663782550487052) (lf 8120606745) (lf 8120606745)) (lf 15101321375) (lf 3440993)) (node (node (lf 87971467575444) (lf 9150620987438333214772) (lf 87971467575444) (lf 87971467575444)) (node (lf 1613957) (lf 6272613645666841002010) (lf 1613957) (lf 1613957)) (lf 9076870068535266394278) (lf 85771235459100))) (node (node (node (lf 221195) (lf 6715425574329711493144) (lf 221195) (lf 221195)) (node (lf 319525) (lf 1117015860944126048) (lf 319525) (lf 319525)) (lf 62128917192721) (lf 136905708339416)) (node (node (lf 3422740499) (lf 810733702350274588) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 6272640657369000624136) (lf 3959857203) (lf 3959857203)) (lf 66526963769429) (lf 3359035)) (node (node (lf 48930482233367) (lf 136347495530540) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 7674737324360576057356) (lf 104466155454618) (lf 104466155454618)) (lf 123710025179297) (lf 3408241)) (node (node (lf 10805829783) (lf 954863183674900534) (lf 10805829783) (lf 10805829783)) (node (lf 14564253893) (lf 8560036937906308562980) (lf 14564253893) (lf 14564253893)) (lf 1630363545429098538) (lf 136348502523948)))) (node (node (node (node (lf 1597573) (lf 954865384912748602) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 8265105217603160948794) (lf 15100813471) (lf 15100813471)) (node (lf 1044949476048404616) (lf 8560199068592405823526) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1657386792662138928)) (node (node (lf 647199) (lf 7822257240352062128152) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 936836691275677728) (lf 1400875) (lf 1400875)) (lf 102762974726248130400632852) (lf 3178761)) (node (node (lf 99516339626131) (lf 1035913683047907356) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517749035156) (lf 8191291192222633558024) (lf 99517749035156) (lf 99517749035156)) (lf 14564368537) (lf 3342667)) (node (node (lf 720660063086346376) (lf 819754095744565300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12752126112) (lf 8781415872393642328084) (lf 12752126112) (lf 12752126112)) (lf 15637979301) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1117015860944044043) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 1117015860944044108) (lf 11476967587) (lf 11476967587)) (node (lf 12249052440094493458500) (lf 8560199086184591867974) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 991349)) (node (node (lf 1695919) (lf 8265105198911463276568) (lf 1695919) (lf 1695919)) (node (lf 11068316686594672508940) (lf 5460866824533992112136) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 103367511432038939215151174) (lf 3227927)) (node (node (lf 7822230220957885309060) (lf 1116978477548830748) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161174) (lf 7453151215494289850380) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510321749) (lf 3424599)) (node (node (lf 18143888236557) (lf 954862084163272756) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 8781505945485701529622) (lf 14161600707) (lf 14161600707)) (lf 131407277777095) (lf 837753097467133959))) (node (node (node (lf 581639) (lf 7822122132363240767512) (lf 581639) (lf 581639)) (node (lf 3691372583) (lf 1117009263874359380) (lf 3691372583) (lf 3691372583)) (lf 14966989007) (lf 16712130743)) (node (node (lf 14026940557) (lf 954848888547016732) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8191029983444245594120) (lf 16040468655) (lf 16040468655)) (lf 8191327264458147414166) (lf 3309863)) (node (node (lf 118209782145171) (lf 100062672109612) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399019) (lf 6051252709085342334988) (lf 34638710399019) (lf 34638710399019)) (lf 1008928926440472734) (lf 3359079)) (node (node (lf 1302559) (lf 8264979114614571089974) (lf 1302559) (lf 1302559)) (node (lf 12027664488512300269574) (lf 8781415875692177211418) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870067985174806694) (lf 85771235967004))) (node (node (node (lf 1269899) (lf 7896017195049270280216) (lf 1269899) (lf 1269899)) (node (lf 3288653833) (lf 136347495825514) (lf 3288653833) (lf 3288653833)) (lf 15101206735) (lf 7449862207)) (node (node (lf 12013707411) (lf 7822239228152575868956) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 7453232278088559411208) (lf 12282405043) (lf 12282405043)) (lf 12691792317210438565912) (lf 3162431)) (node (node (lf 2214797333) (lf 116555749425196) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 6124994653782087483412) (lf 4094124077) (lf 4094124077)) (lf 123709957996704) (lf 3506545)) (node (node (lf 12819095707) (lf 8486466144289054965814) (lf 12819095707) (lf 12819095707)) (node (lf 15638077639) (lf 8781442902787499622436) (lf 15638077639) (lf 15638077639)) (lf 7584211051) (lf 963869285632622644))))) (node (node (node (node (node (lf 548869) (lf 1116991672963498036) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 9150593966940080570422) (lf 1318945) (lf 1318945)) (node (lf 14564335813) (lf 8560054953404329705510) (lf 14564335813) (lf 14564335813)) (lf 110620845065368920025317422)) (node (node (lf 42334217805837) (lf 9150395792063801491480) (lf 42334217805837) (lf 42334217805837)) (node (lf 401445) (lf 720652914045222924) (lf 401445) (lf 401445)) (lf 5839151123) (lf 3162371)) (node (node (lf 12013756563) (lf 819740901605031964) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8781397851398063046664) (lf 12282388643) (lf 12282388643)) (lf 119311441764505) (lf 3547567)) (node (node (lf 5972959257) (lf 1117015860944044076) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 6125012668180596998164) (lf 1564735) (lf 1564735)) (lf 6913024035) (lf 3375481))) (node (node (node (lf 1597579) (lf 102263910432826) (lf 1597579) (lf 1597579)) (node (lf 10805780625) (lf 963886874261880908) (lf 10805780625) (lf 10805780625)) (node (lf 58829174317131) (lf 8781623047872106397734) (lf 58829174317131) (lf 58829174317131)) (lf 811091)) (node (node (lf 1302673) (lf 9150422813661565763608) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 1071947978631921702) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 972894631594852500) (lf 3260685)) (node (node (lf 99516071190661) (lf 8265096193911231774748) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691307031) (lf 8781695088973470040072) (lf 3691307031) (lf 3691307031)) (lf 16711884953) (lf 3211601)) (node (node (lf 1269787) (lf 837768493851426868) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 6125057705276382412822) (lf 1597507) (lf 1597507)) (lf 61029942616103) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1117019160754192486) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 8265105231896812109908) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 8781695128555888640080) (lf 5436465223) (lf 5436465223)) (lf 8121147495)) (node (node (lf 3288473613) (lf 1008889886931681304) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8559919828922833928200) (lf 4228259887) (lf 4228259887)) (lf 119311441748167) (lf 3277083)) (node (node (lf 84022336846697872777953286) (lf 963869282075574316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421721) (lf 8781316788803793485836) (lf 3691421721) (lf 3691421721)) (lf 6241755165) (lf 3244383)) (node (node (lf 33537319477261) (lf 9150548929844295155764) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 7674755344256643710998) (lf 1613893) (lf 1613893)) (lf 131407143526567) (lf 963853888912556039))) (node (node (node (lf 1122313) (lf 819738698689380376) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 9150621006130030886998) (lf 127005875298467) (lf 127005875298467)) (lf 14966972615) (lf 2039929)) (node (node (lf 14027071633) (lf 6715425576528734748700) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 6125039683181291503624) (lf 16040452263) (lf 16040452263)) (lf 1777753) (lf 3375405)) (node (node (lf 7896026205551489900678) (lf 1008908577555300396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 32439015923739) (lf 8560027917512914272268) (lf 32439015923739) (lf 32439015923739)) (lf 53332689952801) (lf 3391851)) (node (node (lf 2080595991) (lf 1008906378532192310) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 8560036935707285307424) (lf 15503777987) (lf 15503777987)) (lf 8121098345) (lf 100064886702124)))) (node (node (node (node (lf 286739) (lf 1008906381418037302) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 1116992771199991862) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637979273) (lf 8781442903887011250214) (lf 15637979273) (lf 15637979273)) (lf 16040706222)) (node (node (lf 702640716170477700) (lf 7896026202248525037592) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 860197) (lf 936825696159399948) (lf 860197) (lf 860197)) (lf 14295916691) (lf 3293443)) (node (node (lf 46731190509587) (lf 8264979100320919928860) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 8560145008904202862600) (lf 1482805) (lf 1482805)) (lf 16711885015) (lf 3211591)) (node (node (lf 119307280507029) (lf 136347495825452) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325111) (lf 8781343814799604269076) (lf 12819325111) (lf 12819325111)) (lf 15504007363) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 963886877818667092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8264866511433774596240) (lf 116555749425228) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13893198019) (lf 8560081977201117233194) (lf 13893198019) (lf 13893198019)) (lf 2023651)) (node (node (lf 1433739) (lf 83569997873176) (lf 1433739) (lf 1433739)) (node (lf 102266058326154) (lf 936857581996605510) (lf 102266058326154) (lf 102266058326154)) (lf 52232775721043) (lf 3260687)) (node (node (lf 117110136348821) (lf 9150539909450900865052) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 6051198665889813790732) (lf 105015642841255) (lf 105015642841255)) (lf 14966939803) (lf 3375445)) (node (node (lf 10537361555) (lf 1008905279020564532) (lf 10537361555) (lf 10537361555)) (node (lf 6644359235) (lf 8560036930209727168534) (lf 6644359235) (lf 6644359235)) (lf 61029808136231) (lf 3506559))) (node (node (node (lf 11074183301) (lf 136347495825419) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1008922871877861460) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 974935)) (node (node (lf 5435957257) (lf 9150620972045170425880) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 7969660047360073564168) (lf 7449468971) (lf 7449468971)) (lf 135804250415303) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 1116991671687872556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623129) (lf 7674521151578461880332) (lf 8120623129) (lf 8120623129)) (lf 12913153249393488019486) (lf 3342687)) (node (node (lf 88521223397525) (lf 9150593965840568942644) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 8781695096670051434518) (lf 14295802051) (lf 14295802051)) (lf 131407143297191) (lf 83572212711448))) (node (node (node (lf 684626317392527492) (lf 963853888912719896) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 1035951067114553440) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53331750412365) (lf 136905708339416)) (node (node (lf 1543675923) (lf 8264952078723155656732) (lf 1543675923) (lf 1543675923)) (node (lf 7583703085) (lf 8191093033839028895752) (lf 7583703085) (lf 7583703085)) (lf 66526963769431) (lf 3424567)) (node (node (lf 1677910037) (lf 1116994970222805036) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 8560054939110678544396) (lf 105015911276699) (lf 105015911276699)) (lf 12986944728738600452128) (lf 3285391)) (node (node (lf 6375596055) (lf 7896161326730020814902) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 6494001601647080685604) (lf 127008023044291) (lf 127008023044291)) (lf 2040041) (lf 126450682658827)))) (node (node (node (node (lf 1138821) (lf 1116992771199516679) (lf 1138821) (lf 1138821)) (node (lf 88521357631641) (lf 7896161328929044070458) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638143113) (lf 8781532975879558823974) (lf 15638143113) (lf 15638143113)) (lf 62129856716849)) (node (node (lf 253969) (lf 819738702581776408) (lf 253969) (lf 253969)) (node (lf 7046832137) (lf 936831193717538838) (lf 7046832137) (lf 7046832137)) (lf 1728707) (lf 3482023)) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8781541966586139164680) (lf 99517816152213) (lf 99517816152213)) (lf 136904298930389) (lf 3342663)) (node (node (lf 88520954912905) (lf 8264961099116549947444) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292319) (lf 7010483405318030360596) (lf 12819292319) (lf 12819292319)) (lf 1859749) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1008923973604081750) (lf 4630585349) (lf 4630585349)) (node (lf 3422871587) (lf 1035951066443415628) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 7674737355146901635140) (lf 44535388921869) (lf 44535388921869)) (lf 1859763)) (node (node (lf 1695879) (lf 8486457120597125791768) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 999913474338046032) (lf 26941055082509) (lf 26941055082509)) (lf 48934106488855) (lf 3195157)) (node (node (lf 7822230220957885309074) (lf 9150593952646429409308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 7010429357724455305228) (lf 135801968320663) (lf 135801968320663)) (lf 14899822746) (lf 3539285)) (node (node (lf 6862900449933387776138) (lf 7896161325630509187124) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 8560081966206000955414) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118569510) (lf 810731505138958360))) (node (node (node (lf 73735) (lf 6715317487938654404632) (lf 73735) (lf 73735)) (node (lf 98967120789636) (lf 1035944470044786772) (lf 98967120789636) (lf 98967120789636)) (lf 7449862223) (lf 7986667575)) (node (node (lf 9731940489) (lf 819740897712635932) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 6493929528659879837704) (lf 11879702699) (lf 11879702699)) (lf 135804653068487) (lf 3211559)) (node (node (lf 100615985504407) (lf 963870381587218476) (lf 100615985504407) (lf 100615985504407)) (node (lf 991257) (lf 6272586616372495335436) (lf 991257) (lf 991257)) (lf 123710025162959) (lf 3473761)) (node (node (lf 87971467575436) (lf 98963563561012) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295801989) (lf 7010483408616565243930) (lf 14295801989) (lf 14295801989)) (lf 8781695141208057757862) (lf 819740903416971292))) (node (node (node (lf 352267) (lf 6862999526919656341528) (lf 352267) (lf 352267)) (node (lf 2617548809) (lf 1117015860944175200) (lf 2617548809) (lf 2617548809)) (lf 12396644407632502292496) (lf 16712007896)) (node (node (lf 82814444134824463330082835) (lf 9150395794262824747036) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959873587) (lf 6494001586253917896712) (lf 3959873587) (lf 3959873587)) (lf 53332287332377) (lf 3391803)) (node (node (lf 1677910025) (lf 963886874261880876) (lf 1677910025) (lf 1677910025)) (node (lf 104466155389082) (lf 8191291194421656813580) (lf 104466155389082) (lf 104466155389082)) (lf 123710025113761) (lf 3441009)) (node (node (lf 12819112095) (lf 954863184077553718) (lf 12819112095) (lf 12819112095)) (node (lf 15637995717) (lf 8781397866791225835556) (lf 15637995717) (lf 15637995717)) (lf 1630363545428901930) (lf 136348770959404)))) (node (node (node (node (lf 1204359) (lf 963872584167505978) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 9150548933142830039098) (lf 88521223381137) (lf 88521223381137)) (node (lf 1044953874094915720) (lf 8781559997477323096102) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1657386792661942320)) (node (node (lf 647215) (lf 7896044216647034552344) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 999887086058979360) (lf 58827026571307) (lf 58827026571307)) (lf 102762974726248130400518164) (lf 3227913)) (node (node (lf 117110136283283) (lf 85769021128732) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148048020) (lf 8560226073697495678984) (lf 12148048020) (lf 12148048020)) (lf 136903762026649) (lf 3391821)) (node (node (lf 972865490711134356) (lf 9150404814656219037748) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1556656) (lf 7674755343157132083220) (lf 1556656) (lf 1556656)) (lf 1613989) (lf 3473789))) (node (node (node (lf 4630814725) (lf 1117015862219309152) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 126451354222668) (lf 12013838499) (lf 12013838499)) (node (lf 12249052440094493458444) (lf 8781560015069509140550) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 958549)) (node (node (lf 7600842271574581133446) (lf 963853890255241240) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068316686594672459788) (lf 6124949611188743929864) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 103367511432038939215151126) (lf 3277079)) (node (node (lf 1237015) (lf 819754091852234796) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 7674512144379207122956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510321741) (lf 3490135)) (node (node (lf 33537319477275) (lf 954862084565925940) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235342531) (lf 7453367393773962166294) (lf 15235342531) (lf 15235342531)) (lf 131407277777063) (lf 837753097467133963))) (node (node (node (lf 1122439) (lf 8486204919017992585240) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 1117009263874408532) (lf 6912598055) (lf 6912598055)) (lf 16040730831) (lf 16577781975)) (node (node (lf 10805715081) (lf 1035913683047645212) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8559964864919107715080) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571222) (lf 3408169)) (node (node (lf 118209782210711) (lf 100063074762796) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064422427) (lf 6125039685380314759180) (lf 33539064422427) (lf 33539064422427)) (lf 1843297) (lf 3408231)) (node (node (lf 2214846491) (lf 837769593765707830) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 7674737332057157451802) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1908841) (lf 85771236016156))) (node (node (node (lf 1400971) (lf 8264952076524132401176) (lf 1400971) (lf 1400971)) (node (lf 7046832167) (lf 747672312786239496) (lf 7046832167) (lf 7046832167)) (lf 15101206673) (lf 210014640652382)) (node (node (lf 14161191059) (lf 7896026204447548293148) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 7674593206973476683784) (lf 12550840499) (lf 12550840499)) (lf 12691900407449987498008) (lf 3244351)) (node (node (lf 1677893641) (lf 1117009263874179116) (lf 1677893641) (lf 1677893641)) (node (lf 4094124061) (lf 7674521155976508391444) (lf 4094124061) (lf 4094124061)) (lf 1013431976446263456) (lf 3359091)) (node (node (lf 14966579355) (lf 963870383332311094) (lf 14966579355) (lf 14966579355)) (node (lf 14027382921) (lf 8560145024297365651492) (lf 14027382921) (lf 14027382921)) (lf 7584211047) (lf 1035926877187244043))))) (node (node (node (node (node (lf 155659) (lf 837769595577647158) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 1035927977370370102) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027366537) (lf 7010555472807673069606) (lf 14027366537) (lf 14027366537)) (lf 16040902862)) (node (node (lf 80999653353768227677749252) (lf 6863008534118911098904) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288637449) (lf 738667312554737676) (lf 3288637449) (lf 3288637449)) (lf 14430150867) (lf 3195139)) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8560054936911655288840) (lf 12282388627) (lf 12282388627)) (lf 15101272279) (lf 3178821)) (node (node (lf 5972893705) (lf 126451354222636) (lf 5972893705) (lf 5972893705)) (node (lf 4228341815) (lf 6272586620770541846548) (lf 4228341815) (lf 4228341815)) (lf 1892579) (lf 3408249))) (node (node (node (lf 1335443) (lf 1116994971498381370) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 1008922871206674508) (lf 123705863905425) (lf 123705863905425)) (node (lf 12175202411205714526218) (lf 8560289140584953397286) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811059)) (node (node (lf 1433745) (lf 954846689524023320) (lf 1433745) (lf 1433745)) (node (lf 837765199679471754) (lf 1071950177655177258) (lf 837765199679471754) (lf 837765199679471754)) (lf 117112082825364) (lf 3162383)) (node (node (lf 117108257235077) (lf 8486457122796149047324) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 5534689831825006821388) (lf 30239992635415) (lf 30239992635415)) (lf 9150593986187843240088) (lf 3244369)) (node (node (lf 10404098780955983101962) (lf 837768494254080052) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4765294659) (lf 7010501420816051503126) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3408255))) (node (node (node (lf 10000375941) (lf 9329049706) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 963886876006727764) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 8781650096957661364312) (lf 6376005711) (lf 6376005711)) (lf 8121147479)) (node (node (lf 5435957261) (lf 9150593950447406153752) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 5534689829625983565832) (lf 7449485359) (lf 7449485359)) (lf 119311441748119) (lf 3293467)) (node (node (lf 84023517438318590189256710) (lf 1008905279020367916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623157) (lf 6272568601973985820684) (lf 8120623157) (lf 8120623157)) (lf 1826911) (lf 3277151)) (node (node (lf 51129505521677) (lf 8486511179185817124916) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459208065340948484) (lf 8191291199919214952470) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 127008828350631) (lf 963853888912556043))) (node (node (node (lf 9739988966106397196292) (lf 837753097467297816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1117010363385987158) (lf 127005875364007) (lf 127005875364007)) (lf 16040714439) (lf 8121147481)) (node (node (lf 14027202705) (lf 6862999529118679597084) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8560009900915381501960) (lf 16040583343) (lf 16040583343)) (lf 53332287348821) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 1035930175722176556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455804051498) (lf 8560036924712169029644) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53332287299617) (lf 3441003)) (node (node (lf 4228112411) (lf 1035927976699068470) (lf 4228112411) (lf 4228112411)) (node (lf 14430101703) (lf 8781397864592202580000) (lf 14430101703) (lf 14430101703)) (lf 16712016103) (lf 102263909990444)))) (node (node (node (node (lf 548883) (lf 1035927979182309430) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 954865381221695546) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638143185) (lf 8191210143922015158310) (lf 15638143185) (lf 15638143185)) (lf 131407076245678)) (node (node (lf 79174300680324) (lf 8264961083723387158552) (lf 79174300680324) (lf 79174300680324)) (node (lf 7046733833) (lf 999876090942701580) (lf 7046733833) (lf 7046733833)) (lf 1761491) (lf 3318163)) (node (node (lf 29139004497941) (lf 8486340029205837201436) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187605) (lf 7453367386077380771848) (lf 3557187605) (lf 3557187605)) (lf 14564384921) (lf 3227975)) (node (node (lf 88520954929289) (lf 819754093328646196) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325103) (lf 6051252713483388846100) (lf 12819325103) (lf 12819325103)) (lf 15504007331) (lf 3506553))) (node (node (node (lf 1089541) (lf 116557561544788) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 1117009263874179148) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 8781623050071129653290) (lf 113263322349706) (lf 113263322349706)) (lf 2023635)) (node (node (lf 1695883) (lf 1116976278525280280) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 999907976779907142) (lf 26941055131685) (lf 26941055131685)) (lf 48934106587207) (lf 3293455)) (node (node (lf 117110136283269) (lf 8265105201110486532124) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 6124985642184786214924) (lf 100617327796375) (lf 100617327796375)) (lf 14161633435) (lf 3391829)) (node (node (lf 12550643867) (lf 98963160662068) (lf 12550643867) (lf 12550643867)) (node (lf 5570650179) (lf 8781397859094644441110) (lf 5570650179) (lf 5570650179)) (lf 65427854647335) (lf 3539327))) (node (node (node (lf 13221666949) (lf 136348770959472) (lf 13221666949) (lf 13221666949)) (node (lf 3557138469) (lf 1008922872280514644) (lf 3557138469) (lf 3557138469)) (lf 7449731147) (lf 974903)) (node (node (lf 3288604689) (lf 1116976278525526040) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8559955857719852957704) (lf 4228243495) (lf 4228243495)) (lf 119311441649815) (lf 3211553)) (node (node (lf 87421443301523) (lf 837769590141796396) (lf 87421443301523) (lf 87421443301523)) (node (lf 434201) (lf 7969669056758351577100) (lf 434201) (lf 434201)) (lf 15101321431) (lf 3375457)) (node (node (lf 88521223397517) (lf 1035926877456089140) (lf 88521223397517) (lf 88521223397517)) (node (lf 1745093) (lf 6051252716781923729434) (lf 1745093) (lf 1745093)) (lf 135805189808295) (lf 83572212760600))) (node (node (node (lf 1138699) (lf 1008889885857513496) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 9150621011627589025888) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 62128917192781) (lf 16712122600)) (node (node (lf 1812111379) (lf 8486313007608072929308) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 8560027915313891016712) (lf 62125695672337) (lf 62125695672337)) (lf 53332287348761) (lf 3178809)) (node (node (lf 18143619768329) (lf 116553870311468) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8781415867995595816972) (lf 105015911211163) (lf 105015911211163)) (lf 12986944727638820388896) (lf 3342703)) (node (node (lf 6375858207) (lf 8265096208204882935862) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489704943750) (lf 7010510435711887654948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076604459) (lf 126453166161964)))) (node (node (node (node (lf 1204357) (lf 1116992771199516683) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 8265096210403906191418) (lf 10805829789) (lf 10805829789)) (node (lf 1044953874766020804) (lf 7453376409769309945894) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 62129454063665)) (node (node (lf 647185) (lf 9150404799263056248856) (lf 647185) (lf 647185)) (node (lf 860169) (lf 936833392740794394) (lf 860169) (lf 860169)) (lf 1728659) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 954848888547278876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148162724) (lf 7674755336560062316552) (lf 12148162724) (lf 12148162724)) (lf 123709622493337) (lf 3162443)) (node (node (lf 119307817394325) (lf 8486322028001467220020) (lf 119307817394325) (lf 119307817394325)) (node (lf 860289795624386718) (lf 7453205263087864905748) (lf 860289795624386718) (lf 860289795624386718)) (lf 1908933) (lf 3391869))) (node (node (node (lf 1409392645) (lf 117657073172566) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 123152416637004) (lf 3422904355) (lf 3422904355)) (node (lf 42336231399437) (lf 8781695121958818873412) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 1433759) (lf 954846691403137048) (lf 1433759) (lf 1433759)) (node (lf 11068316686594672508964) (lf 1071971068376105040) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 52232641470535) (lf 3162391)) (node (node (lf 7822230218758660702340) (lf 1035913683719208988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 7231790286609372577804) (lf 855784546461073558) (lf 855784546461073558)) (lf 14094516378) (lf 3359063)) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8191210135125922136086) (lf 15235326147) (lf 15235326147)) (lf 131407277777123) (lf 819738698689216523))) (node (node (node (lf 188423) (lf 6862891440528599253016) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 9150621005030519259220) (lf 1368103) (lf 1368103)) (lf 14027448523) (lf 16712130791)) (node (node (lf 10805715085) (lf 837755296490553372) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 7674521149379438624776) (lf 11879702695) (lf 11879702695)) (lf 122609976533143) (lf 3227943)) (node (node (lf 118208171548823) (lf 1008906378532012076) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405189058061565976) (lf 7010456379322219577356) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 123710025162911) (lf 3490145)) (node (node (lf 86321998758028) (lf 1116991671688314932) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 7453205266386399789082) (lf 1630279) (lf 1630279)) (lf 9076843046387410583718) (lf 837755301926486044))) (node (node (node (lf 614411) (lf 810731500911099928) (lf 614411) (lf 614411)) (node (lf 7046750245) (lf 1117019159479009382) (lf 7046750245) (lf 7046750245)) (lf 12396716465226540220432) (lf 761917)) (node (node (lf 10134659219) (lf 6863008536317934354460) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 7010510420318724866056) (lf 3959840803) (lf 3959840803)) (lf 66526426865689) (lf 3473723)) (node (node (lf 48929945346057) (lf 1008922871206674476) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816283967642) (lf 8781695091172493295628) (lf 102816283967642) (lf 102816283967642)) (lf 123709958062288) (lf 3457393)) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 13356277897) (lf 8560054952304818077732) (lf 13356277897) (lf 13356277897)) (lf 1957999) (lf 819754091852234759)))) (node (node (node (node (lf 1335431) (lf 1035930175722176523) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 9150593969139103825978) (lf 10805813401) (lf 10805813401)) (node (lf 1044953874766020744) (lf 8560226090190170095654) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1657386792259289136)) (node (node (lf 81605370723245044590002182) (lf 8486340027006813945880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32438613270563) (lf 792723702222815268) (lf 32438613270563) (lf 32438613270563)) (lf 117112149942421) (lf 3260681)) (node (node (lf 86321931657349) (lf 85769423781916) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 8560262102494514708488) (lf 1499191) (lf 1499191)) (lf 16711950553) (lf 3457357)) (node (node (lf 972861642219094152) (lf 837768491838160948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1556640) (lf 7674539171474529533974) (lf 1556640) (lf 1556640)) (lf 127558517031076) (lf 3506557))) (node (node (node (lf 9463472261) (lf 126450951569419) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 1117019159478976588) (lf 15235063971) (lf 15235063971)) (node (lf 12249052440094493409292) (lf 8781587036667273412678) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 958517)) (node (node (lf 1187857) (lf 963853890657894424) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 7231754255613330292744) (lf 1433647) (lf 1433647)) (lf 103367511405016791359471638) (lf 3293463)) (node (node (lf 47830836387863) (lf 837768490630152236) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 7969660049559096819724) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321693) (lf 3277145)) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 7674728322658879438870) (lf 14161633475) (lf 14161633475)) (lf 135805324288167) (lf 837753102903230488))) (node (node (node (lf 1237127) (lf 702645111867277336) (lf 1237127) (lf 1237127)) (node (lf 6912663591) (lf 1008923971792142422) (lf 6912663591) (lf 6912663591)) (lf 13893198023) (lf 16577781943)) (node (node (lf 11879456905) (lf 85769020866588) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8781325793804024987656) (lf 12819226795) (lf 12819226795)) (lf 9076770979996205891734) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 1116992771199516716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 6272613637970259607564) (lf 34638576115755) (lf 34638576115755)) (lf 53332690051161) (lf 3424615)) (node (node (lf 2214846487) (lf 9150422830154240180278) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511622) (lf 8191246166121964421146) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 66528037642343) (lf 1116978478823964700))) (node (node (node (lf 1663115) (lf 8486313005409049673752) (lf 1663115) (lf 1663115)) (node (lf 319497) (lf 999873891919446024) (lf 319497) (lf 319497)) (lf 123159329751184) (lf 210014640652350)) (node (node (lf 10403111059) (lf 8264961085922410414108) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 7969741112153366380552) (lf 12148170915) (lf 12148170915)) (lf 123709622509781) (lf 3277119)) (node (node (lf 5972893717) (lf 1008923970718318636) (lf 5972893717) (lf 5972893717)) (node (lf 4094074925) (lf 7969669061156398088212) (lf 4094074925) (lf 4094074925)) (lf 123709555343520) (lf 3391859)) (node (node (lf 12819095703) (lf 9150548930943806783542) (lf 12819095703) (lf 12819095703)) (node (lf 15638143175) (lf 8781695104366632828964) (lf 15638143175) (lf 15638143175)) (lf 7584211023) (lf 98965107064884))))))
set_option maxRecDepth 524288 in
private def p23998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d23afc78b0ebd1cee3c5873a8ddb1e2c37647598f321e5238ec7990e391a263c186888e2f1e4468d46858f221a12382c7910e2d1be638286f88dd71c1437546e98e0a1ba2365c7050d951d5e3ac87568e7b1d6439e47338eb21cca390c7590e411b263ac86c88ec71de43b447618ef21d8238fc7790e3d1a363d2868c8eb71e943b1474d8f4a1d6a381c7030edd1d2e381874c8e831c0c3a0472b8e061caa378c74b0de11d1e3b687468e7f1db439f46d38eda1b4a343c7930d0d1c263c987088cf31e8433c47978f3e19e23cac7970cf11e063ca86788efb1e7433c46b38f3619e2315c7810c551a363be862a81eb1acc07a40138d1a004a345c68b00251a2634480128d0f1a1c00946858d0a004a6a8c36303ce0b2c1c54ccf81e2015c6674d0980c23422666c05d199932a632b8ca88a0719642814c8180fa3202638c04d18e1024e03c8092811f01e4047426980c209a2217c07f085d09c6030827084db0184136426b80c209aa137c06104dd0a9e03e82a6855301f415442ab80fa0aaa156c07d0559057e02f815e82cb017c0b2416780be059a046c0790119024603c809082c7017c0b1416180be05820dac07b03691b3e0f9805f03121b3a373c7790dcd2e5e02f81f3031e057a5b1cb63037606e459d4b6396c606fc5cb46bb80be07cc0c786ba80db00fc02e806c87df018c1f74d4f8ab6353624785368e031d2c380471b8e061c6a639c04318e505ae076816b0289352e03d81fd1a8135260f980bc9a8f0fac26f46ad830a084204fc6ad013d3516290857e9a87039c22c80bc9a83039c69ec45b01791aee0af801719991aae02a809f00aa1aac3c186bb1a7a051269fc61508ed34f618f82689a7701d467a4d398e161a6a348c05500ee1a4466f4d379a1a084269ac3ab1a4134ce2a28c549a631c3438cc7930e31334e03e82d501791c3e071822c8d4f027c669814680cf027c35386ab0f221e0c34d870f00ce00141ed4d2f86620e5a696c5070afd34ae03082d7017934a60f3807301e20ca467a408b8062022a66fc44300aa337a693c05507b9349602a800500cd1ac6358809e9a4701540b781469a4317bc2154d1f8d3a1c9a68ec69107bd346e353809e8eff1e643bf862a9a3301540334d1780aa00d40334d158aca11e237fc76d0dfd330e04f8cc304213326009809f19921a1a371c74b0dc5344e02f82010996058238ac7030e291aa6354809e9a23013411c82549a1f1a743514cb780c232da151c07505451bd63cc86f49a1b33543684ced80f203646764d0b840a0e7a684c2d704d1336633c87870f321e5a058c0a501623362683c189073d1a5e34b8732996f0b5c65b47898f161e22357c6af013d34161c2839e9a071cf43ac87ac8e5f1e643974d0184460e8267fc64d0a921a021b4c2f5070e0da23d1c7a50f463282666c0dd199933f622e80bc99cf035467346df854a027c66486de80db03540364cfb846616b413046d78f061b5a67cc6d10d3b1e0c34e4cf782de083267ac057013e334c0a646f38f4a1bca679c0b9072d3156315867918aa1df2678c68119df19e462a87a299db01240464ceb8f261b7a674c2230745339e03c803f011933962fd89868d231c5404f86910d61338e355809e99c3027c1ee86ab0e271e0c38746db8db61d2c3894cdf87560f7266ec3ab09720f8266dc0f119a13366020806c99af334c04f4cd199a2027a66ac7830d75334e35d87830d5533463568c6902891ade3c886b69977027c65d869a8d8b1db43624ccf83ca0512666c18f00d9332e02e806c8d871e4c361470b8f221c2a664c7930d51331e0678cc5841a027c661ccbb0d991b661cb82d907451b3e07b815e8d7b1af43b686d88d6b1adc3c8869a822f083408b86cf0f261ad265ec07d19791a3e34786da99830b8c19e47658f321d9265fc6db013e1a3c3574cbd85be0aaa65dc7910d4d32e603082e3196f08e41344cb580c20b8c11c826a99671eac3bbc61b0d2b1a543bb4cb18c8619fc626cc4d0cd11a6600d802b04a91a4e3d187a90d321a4c3b8875f0c3609e42d94caf81be0bc2656c66102b20c1419d45038a0619c2655c243048a18e2654c519194f17ac33646978d2e1e3a652c53f041215aa651c159067932863218680993f048464ec2fb0631324e33c856d19261e5a64dc65b0ce1326611e802c992f15ac31e84830ea61cc424d4c958c9e1a02649c7990ea1324624385050246128a647c2fd191b04a418c4c8b8cb2143433847318f161cc2644c0e50745321e39687378f4a1cda642c37306ea0c241544c838caa13bc0a084bc99030b741544c7f8cfa186463ec7a30f4a1dc263dc56918f31e243c5875298ef0dcc1bb807d04760b7c1544c7589ae13440844c7380ba037c0364c71862a03ec0984c6f81ee04c237dc7910df531b605480b9045931ae3888c698eda1af2633c2fd062d02d605780b5005908f611e823f0c71319623480bc98c7195c3394c6181ee04ca62fc51f0ce9317638587910e45138616d860e89b7138431784da98b70fc426d4c598922124c31b831718af094c128802c8987134c261819c98ab1e943ca4c53856e314633c86e70ef21e72627c47b08fa02f2626c78518971e943d14a5f8c6618bc2eb85d105ca09a2523ca47149e13a452f4a4789da13cc523448d89161234016443b8a7a10ea334c63b0cd1) (q (ReplayFast.packedGroup 6 0x13a471f87810eb21cf46258787097619f433483d70b4617dc2ee85d1101d1a2e345816a9c9b08a40ce4e4b84520e8a724c2f51c79391611481329c7b0e1c1244e37989619fa408ce3d1b2e20341a687ca8f732d84408834b0aba0dec31d87d50f7238dc404853b0f2e1d5c03c807b1c8a391e10281d49c8b14ec2b58e438a8e1fe603f807b0a691ee603c807b03aa075c10f812d0f720d4c3fc481190220d2c5e988089027146c251481196c213cc29f8e43069602b4011826900fa0dec31d88110cf20a843748e450bca204a722cc0504f209cc15b4e4386f618ec2ee87590f0e390632186689c7f0dec31d87969b2f01e403d8d969c5b19746a34b9389fe36ba5afcb8f03762cb25aac07d16aa2d7c0dd81bf17252d7e5aa807900fa2cc40dc8b5e9b2f088c0ea4bd380fe01ec5e94d4d890613ac24d4c878a8619540a084eb022212f4643849a97a7122429b4b878efa1a5430c46f78ec61bda3bbc7770ef92d5603c807d00f62d545e981c1170d33be6cb85f297ab33bc33f424986f609225b0c34b0fc92d5e5b08b56972b02ac0108d0f02cd2d867168b95037e2d825abcb5717a9343e03f807b1a99022e0188d191a1e022a71ec07900f638ee10f81d49c73087c1cf4e37901213cc40646978d2e126a71ac0ad01420bc2719c6950ef9366e6cd86b29c63371424c4e2f904e0d2c4034d938c76364a5c4c6590a2219c25abcb8903822d5a716c1b903762cd2715c2dd048209aa714c6b50289389e0718dea9c4b0b5c710424985421e043798366848f091c12486389c471d442b54e21847209aa70fc55b014a11fa70ecd310855386e2b9855a9c33039c23f4e178b5a0f7a078c0f10d4d38560238de69c27192c33f4e1181c607d405e4e0f81c638360fb80bc96133834584827f18151e6e06e879a9c1b0a4c13c829116051e8e3d187849c0b017c7024e0b886a10c459b4e098c36381e34a878c9a7334e41ed4177967e05dc5934e0580c6136a701c0e501ae2cf2700c04d026d37fe2e682709bfb1d5c3cb4dfb819a110c3534df981da03c459446a780ae1a9a6fbc051005937d62c68df38cbe18e26f8c0a9014e18326f7c4530b460f726f6c1f901fe059a66bc1df19ae052a6f5c2d705e137a62f9838505360dc26f3c0d9011d37961c6830306e1378e29085789bc30b641cb4dd39ba60e8a6efc46909c1377633b8dcf0a921cb46edcc4b0cf9376629286749baf19dc2a4883f192e342e1c28d0a9bab17f42378c7e9b9708a46e54dd39aba15fa64bc67709ce325a6e8c5fd0c35373e24184e7093520fe241883e9b9b15ac421c7570f5920fe2738cff09361cc43d447fd82420c623f6c48f0a6504ee07c81b4826b04ec00b81348ed717ec33f42b9908601c403a883f0fda1dac37482ed05760ae41bf837b049a1ff26e5c57f0af20e8c6ae839e9b931df434a861e9b8f036c0474dc58e661e5a6e1c6590ce13706114857e9b7f06bc6dec2fd06ed36ee24484a6907f01dc03a883e9b730bf418c4db78f021d6c2fa4db58cc2138a6d9c2fb1b5136c6330833a89530f3c2544daf890e128a6d6c547194136ae28984a09b5319840ac833a907f210c41f8da78bf617d26d2c223073d368e33081590a1e13726d0c1af0a65367e1e784a09b3b12242504d9b8e62126a6ccc58b0b1200b26cbc75b0f01365624485309b2733643344d9185fa0dc26c7c2f306d5363611d82a8903f01dc0388d8a8ffb207c63387fc8ecf19a43c487669b1711bc21e4d89802e0952315c5b30ec218aa6c3c1f701ca34f23bcc05709721de4635814c9b0b0b146c1c6af0e020e2a6c0c03507ba34e669c8d189aff07e407f81b49afb0c8c0a24d7b83d60ca40a24d79891e153c2984d7782be059c26581a29aeb03e40f881cd0369170e2e185c90c7135ce1948d50877b0ef41dd86389ae310440ce4d6f85f60c5a6b6c05f03fe02f26b5c03108723464044cd0f011135a639584789acf08040af4d65802e332a6b1c2db05e1352620a819c8da3017c6a4420d841a1b4434e8d189ac303040188d189abf0b3467143b7872202f2043c3b7010d357616c82031a81356e16c8cae98cb080c6324d59826604ec07d83169aaf159c23a4d55874e0f6a6a9c0f702cd004600883dc9a8711a46914c6585ce319269ac0dd199534a62c986389a1b10e4044468b98d21a2a107c5630966083c68681469a4f12e40a64d2385ce183a68ac027002e3452690c359072d346e25585a107dd3456080831904a933ee2d38cdd874e0f723d2c45907dd1e860ff86a581ee057a1dbc6a50da608321dac3b7076a18e20cac0dd032a0104665479f8f2e1d5c2b4479d8e421e5a3cdc04319951e660b78cce867f05843308338866f0cdc318833e8db71b6c1ee46e18dc21bfc1c546ab80c21aaa348c44b0d211e562238d148f2701dc690479180ee34d23c5c2cf1a511e0e02d8cfa8ef3113466e416b83be05aa3b7c0631a851db60ef8d228ed31114693408b80e2022a152c0750549069e03981a6835301cc0d443dd80b60f72043c071010d10a603b842887b7016c1ed43e180b60f821efc05b07bd098602c8260829b015c0a6414780ae051a0a4c0570291052e02b814a828b015c0a2442780ee109a044c071011110ee237843a862718fc189449d8c7a127224dc63d093510ae03b842a893318f424c40f58f16) (ReplayFast.packedGroup 6 0x19f2529ca590bfa294a75bc5fb0c0629b275ac5fb0c062952759c4930c713ac61a589949d5f03dc19e4db58926056c6da4ead93320d2c4eb4e639cc606826c7c3791b1d3aae1aa887c9d530d544404ea78e661e3c7204ea5827a12f26b6cd6d03393a8e2fd8cb09d4324ec08a8a5c9d3f18ec31e89be9d3b17f4709490d86f20e044864a01868e280266bc05719ad1d9e32185df0ecd3a6e1bc838112213a66479837d134d3a5e1a588729d2b0674205819a9d2308141cd440f881e3a42749c24105ba0a9a748c3f90ba927ce1a389f2916313b44584e8f85c21832746c4f309ce27124d2c9a506fa23c26bbc2011aed083e0f1820e976303345d84da3891e368a062c071018937763268ddc9c3f116c70f477983da1de2348c0cd0d2138fe02c8e3e97670b5c5d94e1783d206a2686c4531c2d031e0638d0c9c230b647084c878906321a70dc1f71c353a2e07382f09ad7031c6b5479581a21e523c9c44f0f251e4622587908f070b343c14e55888639520c4c1f303112d260ff8b489d13037c6f54dff85ca37fa6e7c53b1b9d05ae02b816a9ca316e47284e819d02023c743c01900363a1615480bb085d3a0e0d785330c6e0dda740c0a701520aa4015842e9cff11bc2b44e7d844615ea73dc1af1cb539e662882ba9cef0c0c19c4d4d8226353273ac2e9074539ce3f586ce9ce314042504e6f8a263672736c50f09b539ae16b826e80cf019c000800b1a7139a611c826c9ccf18d42eb4e658c6e0cf2731c1651aa6068a730c0db0121182e23182e10c1520be119882e958f0e041c1894c82ff05fc5634e5f8cbe161c2e84e5d8ace11e272dc4890a6539662c7802c989b190c626867c9caf14ec2798d929cab0ea421884269ca70ddc1cb4c81848232021e0c07f00be0cd41978cab0c720f0401646098baa174419a865d02cd181e30380bb0c11394631686331956393e16b826a959b2b340ba8b7e9c9313ac27784f114a1073e0e7808c9bfb37f42b74e4783be033c35340878382030c0434e438972051a71fc07504661a1a58bc17303be0842561cb17086e2b0a717c7110e2631a46718007028d3816319862d09bd176638c86d48bab176431685d49b03190c33e4d7d8756109a078c1e501e134be102819a9a4b1964337449989061262664c5ed0ce933161d38d80981f05c45634ac995a205b45644b79830205f40ba8b789813098435e814c9807376c3a74c018cb619ba5f7c1af03a52efe2c385d6977701845dd829105162fb25ddc06100ba2bd41428ae8976f1cdc3a74bb3999600641344bb18d3e1c4469283da972b0a9c181837296d717047104b4985c634ba5a3c0a9014e184241fc1e11989031616380c519c520de6558268906b07ac076816d1af906260c48160905f0b24130482d83d60532415c5070aee3814627482588c60f042174821834a108c29a481d80be058401080bc903701841358023017920363228668900f121c3fdc6610c711e9620e87a508411fc629d883e8fdf07540e98047011d1fae33084d88f3b0c0408e831a887714f43ce843a8fd317e42c085f08fcb0f2c1e9802c8097012c04947db8c0616ca086c5e1108901be32b866e8027004c7178013100e1f94037810d0cde17ac41087e7015e02b4050807f00fa209417882ed04be302460088230c1617bc60647b986462fba086c659021909263968737097901be403807f00f6365c40887d7103a092428a8523103601bc3df4249902220743f28807172a02bc05680ab0ce2195c4108611072e208c301824902821efc378c229073d09265dd8321175d004e00982491b2e1bc440887e50f721fac3f486710fb61fc23f4c7d300fe01ec28a85230fd21ecc037c48300de321a3edcb95015e02b405586570fde18441cb8603070e2eec1928c128f731f946cb8b95015a02ac03e87fb0fb60a841cb83870f711fee1c387fb0542204403f807b106e2f4c29a8537105e151c240862f190e19c429187cc8ff71f945ca80ad015601f41cb87b88f93150c0888d4c8f73300c1928bb08de309246cb80130f721fd43ef882b010a1bc415088488de32e5405680ab00f201f45a38323072e2daa124cbd30491140e29d863d1c91092605780a108fe2e543dc80130a061fd441e884f105620cc29d863d00fa11bc42482f5054209241918bb28a07322c009880d1c861bc428187eb106a20b41bd87c90a7618f403c807b1c8e370a3e4c0ad015613d45a487c88a0701e403d850303aa075c10f812d0f920d143fd46f19a1e1bc2406ce4310192d2610f8397073d203e4078b4d08622d22407c435086e2efa406c01309561f945ca80af015a02ac1cb855b070e202e5db8325181d20261d58cc88fcb02b43eac02304d11ec6237879e8de3043433880ad01560284292822d053f0bc41d1410d815e02ac03f807b0c5e156c29c40138f7201fc03d87e5101e20345e988091a1e202c009806f8a8e14d2009c37b0a7618f43cb87330f6201fc03c806f00f6139c2418dc3040a126424d803b021607443ea8209022a04340e081b916aa2d641ab829f07521bc40094dc39bfa15aa407c7b9101e20625b0c51f0ce120462848dc2901f02bc05680ab00fe01ec6bc85350a6e0e5c31786711c360e7a3dcc07f00f618ec5b0837b0f7220441a587d5101a2f4c40485431af214d429b880b0a8e120431786330c8e))) (q (ReplayFast.packedGroup 6 0x364226cc4df1ace13627abc1af0a6d3d563258a649c1317ec7048e409ea7005409b8f1c9a5b088c6964f4b8c9a340c33e4f438c9a193c4ff4e759cea186a653c6570a3e329a79bc5230ce1204e3d3867e8247048c4094f258cba18e472cc58d1cb13c660d783729e230d2c1aa888e9a07340c25e4f0b89da13cc4ba4f058a0236ba651c661194537d62488df49df306bc7424ee389ee13a445d4ed58e7612f271bce370ee13736669839c8ce7373434045118a2219ca6fec46f1bf9300e32685fb180615aa672c60319c939ee2c086530bf2321612f85b293e7093463343bd877a0fba48cc2e5106d205e24182488ab302a42ad42ef93e639ec48c82ef035e3cdc64286591712123c2ac86390a6e0c2c40b4c85835e32142ad84610a6e18bc2f6866e93e706bc4f94eb98922315a743c0b908fd328617e87fc98ab0bb430d49bd9c0e3902398c731137a126a500c765189637a24f9c2fd18ee319a4dec10b0631205e217801b026e3cea40ac54914b11dee3ab877a8bb70f4c2cf43478a8228e2177c1af1cf60bbc1a389d9139a26cc23789bf0a82275c48c85fb0a8e3a144ce84250f561eb434a87570c3a15b4174820507450d3629e853b13550d1e1a38e7b035e0bbc74f89190a8e205433b881709e6176c1a68f150f5a1d5c62a856a869b3a144d7899908de15a43a78c4b069a328444083851c71176e0d78e851e6e266c2ed87ad0eae0d342b58883040a074c0ea811f1e49176e4ea8ca11dde36041c285db13a1205e2a389ab13763ae44de481598aa205429d84f31b8520564d589bb137a14f47a54347835e0bbc7428eb085df39ec0d78e851232151c1a38a0105de19dc1bf897d131625cc4c6895f08de10943d387ad0e3a1d5c2b4856d09ce081440a898085df18fc0d78f3706b227cc29d87590f4e3a1c76a842505dd20560ea848f010214dc211843c884b17ec327867c85df1e043ad87590f4e1dcc4f5881512be205c23785fb19261a0c33e861d03c2188c1778d85084a17c276aca0d192a3bbc327838514f219f42edc37506e617dc64086370c62176c76185369d0f282c53d8f1914b2193c2738a770cfa3d0c53349f394b628bc52e89f70a7a27ca500c63f14a228ec4c28a7314ea28142a0837f13e7193c2fd897b8eb21e9c33e43479cf606bc48c85471d0a28044f9867706fe25ec2798e871e160d1c788895092f7151c4bc896f12f63ae632185fb08de179463f49f3835e3a1431f8e7b13e614ec2798dc318ab08140e981d5008e3c924f9c63f1daa14f44f987590f4e3c5475c4a01835e3a14500837f18a928060d78e7b1d0a3b8c782863f1232151c7a58a009dc73b8c0d78e850a823be2771c1af1d0a39ec7714f5188c210ba48cc1af123214d2406cf0d1c0e20327a7c78d0ec216ca763c5871d8d3d361a5898e9e9717ec3c08c4b1b013cf632e8f3c9e930b941344f4787d6107a383c23b1e351a163428707078d3d162c3859e9e8717dc2f48ec787d63b1a7a0c4350c393cfe31b84d89e7b0fac2eb4f3b83a6075c06b808e9be7161c6f94f3985da0ada62dc6cf18b53cde31a858b05bd32160558c849e6b11842ad4f3386120dc2798c05f00ba067a73dc3cf1cf53cbe2c085f90be53cb63248647132539ee2448bd31cf606bc2508537190a1184280855a9e573cac43e84f113813cae27c84ed10f53ca61a5899a9e4f0ba41cd4f259bce0e8a791c0d905e13c866f6819a9e3f01ec03e837486130c24185802c9e3b01ec03c81d69bf701dc6fd4f1b85aa0aa23d8c53d0f613c6631f8a7b1482262c237853d06fe1e7a788c5fb08de3c4278bc3b3085d3c562fd8d809e270c242c586389c27121c7384cdb80ae336a6f4c5810c0637a47094f119d7e3602787c38d1ced3c362fe85df0c31321605b820319093c2e1a3895c9e1315242768c4c9e0f08f412a4f05868e280a781c2e50c193b661818ed89e0317ac0374c638a4a318a741c46f010a10f248cc9191d0528067428a00994b15246524eff871a0e7a6edc7810c9617f42a48dda9dfb0dfc46f4efb86fe238a76cced906e10dde06c808c85bf0ddc1b982df05513be61a389e49def273429f88f49deb3bd4490853d12693bd62a2853f14753bce77989ad0a8a23b2779c53d0a7e23a2028c48900a201342534c7b98f63902778c21f03b13bbe301864b0cf931561a38956861f0c3c62a4eed810a072a775c25f17e92ece06f8bb29dd3152433e4ee78a821df24cbc645132d3b9627989c69dc70d1c4f74ee18cbe0cf23f5c48f0fd514be29786389c6318f47184edd8c7a3b743cb4edf9bca0e3476c4edd8e66353276dc65d07d6136276ccc811ced3b5e02480929dab0d1c4f04ed3845215e2743c34712b52da612f8b689d03160430185f0923324647438e81035e07540eb821f026d3a16181838d06e5246601380291d09245e48c8ed3122e14f44924ed38a7e151451349198a8214ec2a189189da324b42a28a2e9d9f13cc47f4ecd88ae15da5ccc4570af52e365c68b9903762d12765c497036614ca764c457085d37166e2849c9d8f19742e84ec58a92370a761c3b908be10ba497c4e9125d39ce73984da9d8319742ed47678ece1fa275fc8430ad131e62b58c790cd13a6e248802c842b085405e49a59d36269275ec65f06713aee249802c9d730d1c4fa480d8bbe203252cc64b0bfa) (q (ReplayFast.packedGroup 6 0x9540568271015e37646918819109220143fa8845049e180c775461190823c7c05680ab00fa01ec2ee8e530c2218c480f48419e3e02b401185dd04d202b4055807d00f6399c7294611815a02bc308802304e22be42d388409e3f3c7c0094e678c62399a810c07d1bc9407e3378844908302b4057860f015a008c138807f15f601f45798b050b462102579caf30bde2c126dec71307b92c5603e807b1b792be658a85a515f13f967f28530a03b15940f18210a03731cc1d1501988c6348a80bc8c708de22ba80ac34f1171404e1a589c4a0230ffc2714eb186a23ac267cc3e709bd084e68c8cf90425403e11185789e1f37b47878d7ea01b11a42e8482b8aaa20aa45aca4b09f222d2805c4f309ee230a089c92d022623d2804c4f309ee2312803c3431411401632f8340a007193c1c3837d17a932163298c848abf17e42af87e8a00309a412183169f270dec7c94093808e024a7ffc2ff062d383e2348e0e9f1f07f47c74ffd8cc2056426f4d038c9a340c340408f8906193467f854909ce340a01fc03f011d371e0248dc69ff72e4c27f804f09413fe62348ff09fef03e407e853296a707040dc8b52987b08e41988c3b85c609a260ec1e101a21ac25f6cc1d05260a341408bec983b30741398285181530765fc827917e5305e31e85430eb12e465c88c1b187616b46204b919722305c2d18c1c9723169c2d28c3c970b2cbc5c281bb17213fd6506834313b11f563ea80bc9fe700cc68c4ff185ce18327f7c5bd04d53fb61d5844b07b93a461c28e909fd7144c2514fe98206059a78bc4571e2d3f9e04288709fcb07f40da4fe384020592607c17b040a2de46074fe18892114c5b94fdf83be34dc0a24ba586422e927eec04304a93f6e12082dd04d102c607b80b102bd031e07f80c698df01046374fd988be0ee41f74fd785f6013418c43b387663d4222ac455089215a22a5c5ff0a9619f27cac0f702c53d3e0ff81649d9b154476685309b9b0edc6e68d909e1b05640d04ea7888611da437c79d005a046418c486b890613a4753849a8e930bec7ca8f788e8b04a428d84a48e8704b464e46e18dc221bc279886a8dfb25f44c284f510e11b8627c84f712ed1a4e31883168c5712b43b5455f88621862256c3851f65113610c839507350ebe3b087aa86bf124c26f42eb843e0e6a12cc37d0eb108de2c085fb0c8618ec1a586931e9e1dac78a81ef046e186c3b987750eca1d7c3f485f30b6216cc16584b104b20d7c150838b05d61bf21afc2cb03de0d7c3ac835b0dc10d7e258844d0abe15343a282eb8e263f1211bc6430bf61604349876b1e2a07bc7a7834b0c760bb417582790b661d743af87650eea1fa42f98f0d089a158411b862b095a0ebc2a687430e921c0438c838b084e0d6c2198758846f0d7c11b86e18dc20a8a7a7c5810bf6190c704866904f23d3a7eac2790c353f4e2fd8643073e0e143b58e758f561a5473a4fd18ea21e9c2b486130cf93f3e0f881b49a7f034c69f4fcd995609b27e5c23904d13f262288d549f8f111425a8d549a7b038402e82031a793f1622583ab07b5349e0f68d269f871a7c68c4fc18a7a1d627dfc0ed090a12f273fc53d1cfd3ef624184ba841b03241064bab86460c845d545058a0a3ec27ddc5470f453ee628d8fb08d2f1a5c3344fb78e5e12627dac52519353ece174839c9f630f3c6ce424785c2091c5ca4e2f8b9a3d82284c6590a11207e29e881e831303dc0c44d858cb63cda668c05719a134e60f08d849763015c717476d82de2ec4634876d001e000c69c40f180e603c27d7c56910861a027d6c3eb0a1e107a284c5090cd93eae28985789f530c0418c4e0f85b6383a7d3c5171da51e8e3d18e409f4b0d541a888789f4702dc05c860c9f4301ec03f85369f3f056c19e40d58c5e18c4084408f81aa023a790cf2103a13d563218f548b97172c31c4f9d844607621eac65f0bad0f361ea83cc9c0307640ea80f91c0104de02781369f3712441e14f998606328a3cfc5490f3d3da61298f689f2f09547cac23919453e4e15082b68fdb153c3f64f919f22294429e8a2e9f2314ec2a08a3a9f0301fc7c04f8f84060dca7c6cf630ff53e2e1508db685570b5415547fb891e1fea7c4cd4f0a693e1e16a82a6818f07e40b040398072031a11dc23b05592b661a48acd869e26720becacd02fa05b456c4f858542314a7c1c1f901fe057a6c4c0271b113e061d9802c92cb0dfc1bc89649eff051c00387169efb3dac4a64f7b8c86364a75cc63706313ace19e833903fe058219fc33f1d663ae274fc63f1d3d3d563268f549ef305646518db11eef0b8c1354f759e6a14da19fc2fb0ff506b619f8336816b125c0d680b51ea214da05ac5310a6610bc0d680b49ed3315c3ce8f689ee7197c7b186389ee31d6c2f94f6f820618e27b6cf6306713dae4d482a113ad3da608d83189d6719847594f67823600b23cec2ff060200b21e6c3cd0f393d8e1828f629ecb08040d04f63860e00b27b0c2e504d51e76096879c9ebf151c298479d8f3a0c6c17f802c9ebb198424983070c713d6e0ac83369613048418e406780b6019a376c6ed0f512bd6584829705260a0457a4f5981f603f431c4f5393a617844ec4f438c863d0a10ec1f70ab5085610e8214876f0e3c1db497580423d4a436c97509d213dc436497592ea13c44354d8d9b1a) (ReplayFast.packedGroup 6 0x112c2298f8916762d14597807f05ca02f27f7c05f02b2063c6fb81a317b62cf455d83fb1fc30a5c5a14bdb888a110c223844916722cec5a08b4500fe3f647078bdb166537de0c78abb02b237dc59e84450886112459c8b3b168a3f642e68f7184fe2cba6fbc44102b205541fc8b3908a237dc5a0418f8326063a7b6c283168537de2b8855a831f063c6fb8f71167937de0ac805f088a110c2248b3916762d1403f83b91fb237dc32f85cd00d23db27d0c1591f4201ac0d14fa19c06038c222844308922ccc59c8b3b168a2f6c7ec4f719ee203840d14f719ee2068a7c4c4410896114c59d8b4500fe02f416d827b16653dc60aa805f08820ff459c844b08a62cec5a2807f017a3bae17282db165e3a9e13c8b329bef01fc223844916822d140358c649aaf0a4414b8b331ca22d0a1dac3b51bed1ca6068805b088601dc02e872916660b0c775872719c607840f181df03ba2cd45a08b27165203fc6ab8847167e064c6894d5780f618545a28df118c91ca606883ab0886017406f840d1c163a9c5a08f710e5207840ef81dd166a2c9c594819300f62cfc6328d57168a1c9c3898fc507ba12ac2d68ded06622cba394cf7102d210347058e6701a2110c2b38d570e521b4c1084f719d4e2d042068e0b166e037c0688443082a332c59f80171aae1c9c3898fc51f8e12ac5938f1d84020582753c40d1c160344221856508ea1c9c3898ea71f893bae3898fc509563bac0f081df03ba2cd45938b291bda0cc42694eeb8586016c03b844301a21c5c391841501a2110c59f8eeb1aad0b0e15f82c105860b1c5988b2f168a09047f74eeb881a382a6d8c2871665359611c8b2d1a7f0a345a14d3d88922d12690cb2d19d70a245994bf381be2ccc2018bb385122d0a5b1c45117e62d02151c2a309a709e459742a383ae2d1417285bd1c420a161428b2c83af3bac2fb81d7164e2ecc59984d302d209e459782c708a603742068b371aaa1c34388871319d631a43938b63063e0c8c7ed8b35166207d41718cb904d22cb411782af1a420a8a5b1c05d0292052c6fc81db03d607b403d8b3516820b8c69e80bd167a11845b18d3e97673bac229840d166e35543888c69176605a46b283231c8935960a581eb1c892ece2068b3708a63bac20a8b3f1aaa1c446348c73165a35945d9831f07322cd40bc81eb029535961398b2e89a70374665840d166e3bac229801b082a2cfc2098d55167a1c4c30a80d30e4e11dc23c8b6f0ac23d445a041d799ee2d140c78d6503ae2ccc63986bb165a19841cc8b3504e62cbc1978e510c72134c116c67b1681075e5a284531dd603740c7840d166e0e9c1ed87130e4e11ac0f98db10c2a034c69f8b3f08f22dbc2ae8561045a2d0429681d69dd712ac7758b271acb07cc6b24eeb896a399a6b2c0dd031e35940b04ea78962399e20a8b3e9cbb0a345964e4587322cd2717c0d30c2e11e26fec0bd05ca37be13e8b2e9b630a4c68fc415168533de2098b3c97e7112c2228b3b167a01fc69e4be9965603a40f08c6516692f6e2e685bb165e2f5e13e8b4297a70a4455d4bcf9c562cc25d5c28716592e7636680d118e605a40c98b3f0ace084236dc6db171f0a045a146db881a2cdc201841316723f842d683a70db601d416885ad0f06114c18f86bb1656103459b83a700b2104c20a8b3d167e0f7406887130e4e338c6ab81e303ba2dbc5c6cb410a5a2ca25c5c317193a13360268132898b133426286389707134426a8caa8dfb032467b46e18dc21bf25bccf631b6105760ae866109b92dbe5b18b9d086e2cf25b1c43908622cea5acc16f02952d561d38dee95d3119c71785cd00560fba564c1df096a052a423c4451cb903b60768cd090171124405408b8182022a392c431106217bc214c7250e3210a241cc04f027120c62188ea69017033423c8d1f1a311f9e3538bb1001e0f6a3eec7dd17e60a5c57447dd85160a3458147d99756202a13bc27705062bc23ebc10503691f4e5bc8c0f159118462a18545145107460968f1c821b18440e8810d02522d8a086c1d10c2204344208b631ade327c08588390fba1f4c3eb85e510611f5e31d848309d2366c2a185410fb11f4e58a87e70fae0dec3e9483985f6123c6f987488fbb04342f2883883a301e4010801500f607443ee8bd303aa04e23eec611043e0744010801517a604e20e8c1d10fba06fa401c53d1bf91f7611486108adf11bc2b741cb86fe021408a81ca8f9f120c274849a83a32f4c03c807b03a202bc05687cf1006211c3ee883116aa2d6408a85ef0c1a2e325b1cc9d10811f9e58a838306fa1f9a5acc07f00f201ec5b18b6f17ae07045ac4b6f80fe01e403d8b631715213e1e78e128fbf144c25447cf8bca0432308c10d0bca0d543e7410d821a06fe05780ab00fe01ec7c4410d8c2202bc01285dd021a142465383ee821b1fd403e810d1bca209c4248d970fbe213c05780ad00f2008400a807d00f60a842fd860d17b62dbc0df81bb17362fa45e98e44821b04342ee80af015a008c7d0860d0c5e18cc13485d296bf18c431a85d08dcb3e4c1508f710dc92d6e5af8b8295f32d6c5e781bf171d202622588088c230a5c57c8e670c212d760df8b5c9ccf1774600810c95f318442ee8e5f015e02b4306410d821a213a420cb15002518462ee8f1f1082184400980a1002a332c0118b15002a)))) (q (q (ReplayFast.packedGroup 6 0x75c55d4c1d83b607fc0fd8203164e37e47218b408b1f170413543e182ea2aea117c1711655007e00f8b2703fe080459a8b4107c208bc806903287c3007c59381f3165602940b483e11576332c0218b2d030a0a3468f8b3e87c3319400fc01f07c22aec0ba822e803f029405b82690032007c0b48ccb1a3a2aea00fcfdb166201d405b826904de015c052822f03ae2cac2c784030b9a10041fe801f16862d1459f8b3d166a0b34224861301a2159c6b48c1c8b1f02dc1348239165a09bc7288b39016e09a41178fdb166201d411c8b2d03b62d1422982cd1a7e075c595841508262cfc59e84b501a21f9a1f0c58f0b42075c595902d0b7a17045a28b3907c205cc73343e1881a2cdc18f81d7165633dc22983a701a20f841ee8b350e2207ec1018c691bf2349c5a0502d84ca04f47e3cb43082218122c7c0a5016e3884135826f165a006418f8ccb02d2163c69f468788a62d122c7c1d716561054206840308262cfc59b8b39167a2b246358fc6845f02dc55d822f1c424072117c4c3168616f45a2858f164e07fc100822e8b1f130c5a185bd168a170459c8453205a1a1c5a081f70b1d40b655d80b704d208e480e458f8b1e2caa343cb39097216840ed831f02961b0438a8686a01b02dc81681551f964034137502d814a02dc6658019008609ac806cb2d1ca316f469f4d7183e606145954d6d967e05dc0c181f3165534760c08b2b03e6335e0ba8b2698cb2c9c0f9818116551a1e25c83de8b7f0c8c59a458f9576163c80e43e183b60b4c22983e109722d040fe8b291bf201cc66843e19762335c03a800b16620f842d08e2a8b1f130c5a18abb019202dc5b58e21167216842de8b4508a633142cd8b3689870a5c55d4241852a2aea117c22d1669007e2e685c1003e2d0c55d8239051e2cb200fc2e3004600640eb8ccb003e2ce420083e91ad9007e00c81d71656332c1208b31168a0b3403a826504720b8c2c780270b420f5c229801f07be08bc59381ff0c12333c2df841319562cf426180d11682078c68e422f82d2075c595813d03be2ec40688d711679007e01384ab199e2c9c00f84b904062d020a1c241166201d411c8b2d164e319417184b91682080c11785a1003e1a1c59d8143167a039c6d8468784ca090412182e3040614b4729401f965a2c9c25a8b3f09722d041178023003e02f422d8461167a2cec0a190351575050e1d5805b0066337c348870d02861a1a632c241166208e459684ab0056008c00f82cd168a39446328b4109722ce42e68ff388ce0fba728c2cd168a0b045998ff30489333e0ff81668e0711845a04411964e075c595902f01be0b5c5a1810d063e018413585a10cbe1c0c6658169033a3a542088401166e2cf459c83a7088a0f743888c69199e052c0a28b29097203ac5a0802d03fa16348068f808e071c0c5a1467b99ee103459b8335065e394431c81d716560cc459a902f01a219ec0eb8b2b01a20cd41978e510c72040c1988b35063e037c16b8e2b04d62cc400c8403205a332c59c816902aa016c37f467b8b4217042de8b39168a016c22283a705a60f743898ce300e619ec594852b168140e6712901d85162cb2368c0e30da11a260668181203908c62018b42807b00f41d380d1088a016c393872b0e263f1c6aa83dd164e12ac25885a1168238ac1008b3100ea08c416686890d6203ac8178166a06f2d0c2b28e2ea06b0a3468f4e2786462c9a0ebc2a303ae2d0c1498e27166540ce33d8b449ac7100459c42a3965e2e3c0ebc0dd08062ce40eb8b450546358c5994e5d881a2cda381c0431cb918161498b328aeb100459f4571817602dc33d8b410ab615742ba857116562cfc0b9821081a70b74598807505ae2ccc1728b4500ae0afc06984490c2a1ac435487030d8618142f7867b16762d042968b291bf20d8c0d44c0983d6015c194800919c633d436b800d04c100260038009181140c681880d300ea0afc68ec4ab0b420fac59c805b1a3940c65a2845307d62ce2817c1df03c22c9c1988b349fe716f45a180a9014a029c0508ff315763e046754ff38b7a0a3c5a14f6f82023dba58bc0df05162aea122c0df1576039c59e80a704fe2cbc122902d04d5091606f8abb04fe2cbc0538b17167209141354b1781c62cac06f8abb02de077c03a805501ce2cf405f876d09723fcc5a0869b0d3a1c5c7f782cd166a13166a18b44848b02fc06f8abb01ce2cf40718b2b04fe2cbc1218245005605bc05483ef098a2cfc7f985670d3e1b4c58b502d888611142238b3b16722d045c18fd8a0570fec814cabb204f0a545a1502581be2ccc2018f7f85262d0a391c7270e4633547bf502380fe043459d8b4308262cf480fc4030e522ce27d0c5a10c1d3e0602e80df01793956039809900022ca41c5820d172b0d640db81b4805f02fc0518ff31a3209fc596802f165e08e47c0470580ca038c0d1816901ce2cf405f870507e62ce466f82970e2a2d0c3508ff30b362cb2382c0e7167a02fc59b8d170d361c1472a4b4783c20b1438b452f86622cd4172832f066a37dc0a8815500be05a418f807f08c602f405f8fa1167e064459586ff166209045a38b950b8a14ba37fc1e100ea0b2c04f883f0dfe06dc6a8838b16520d640da4fef80ea0b2c6714fa180ca13940d180e31f130a445994df782aa017c220818f157637dc7d08fef1672) (q (ReplayFast.packedGroup 6 0x3e0138479057e0b2c13880ff02060cd41988b35048e003a184c30701fe0cc41b942cb8582119c59c846316760eac2348b4108f202740758029002e007401085a107ba1c3436182cb06b20c2470b84fb020e2ca2165c2c10b42118c59d84691682119c59c8479057e03ac013801f054e2cc41658b35072e2d2418f8779164d0b0623c82bf0042009c00f854d054e2cc41608b331f022aec13585758b7a3f822a6c021057e007423c8029002e009c184849704d613ee2e285ca88f30afc0138b2f05920aa4598444f966e0fd48134429889211ac59d8b6f05a217bc1d4842888131124229844f167a2ce459d807f0edd003e1658b30800b07ac02b80cd02de0014122869b0d3a1c2c35b8b59028a12ac003800f00be2d145748b39088a1da47f785a1179d09160668d18800b07ac02b80cd000200140018033028a2cb43608cd51c4a1c542d08769167217345a2805f88920b4c671403d9672017c2d085a30b5a2d0c59784151c4a2cfc596803d0bfa1e5202fc56503c62ce41d3844507ba1c4438987470e4e1e543098b43082a2cfc258854c80a72cdc59c83a7088a016c03f80cd003e118402f8b4508122cac029805d01be3e046958cd305b22cbc5988b350b5a07846de8fee80a701fc230805f168a10245958b39166e007c55d84790b4216b45978e2505ae34ac59680531c5639ac1358b31004e091429483c1164d11e622280cd03023312204c01f03ae038c2048aba80bf118459c8b3708d6007c16d8f811576106c20c805f1656038c204cd2b1ee1017e00f846105b63e0455d8445019a10242d08cc502d205bc593805f0996344c7f180170052040c2db8f72881300d41d3844500b603343058d4316622cd403a81e10596338c354869d1a2e05a40b78b272072344c59780eb1c7d0b3e3a58715166e159c06680631672016c2228847074e355430a83dd09622d142d08b410c16350c5988b3500ea07845a386cd0d59018e2b380631682111c0f187951c5e18545a18b450b763f64255854c80c72cdc2b380630806102455d8b45006a060c30a880a80c70ee4031856709ca11ac5a184211c5e11245a28825059e14a4596804308f23fcc2e485c3047a1e747ee44798086018c26a8f8d047a37fc6f744098ace0814066846b00c60ba420183f515762cdc0c18d170d3e1a84369872b05a201fc5f4821085a303342358b3b16de110c23a42cf9766100c1438aba8463119c00f82db1f02043411842a385b633f2107c0c9030634620f8cbb107b506f622481bc81e3007c15f82c701e106f60ef8057019a159c309872308f103c67c08b3281331a3c417401f971e2cf406680f11672007c5978099088e2d04100820303fa07dc5938b3516522cac19481bd157605bc3cc828318d22d0c34f840883b7345c59b41bd81e22ce42ba801f165e2e3c59e8099088e2d041018b3504022c9c19481f7165607f46fc80cd0ace05cc7ef4099971e2cf4066801f165e076c0f882a31656390c55d8099059e2cd40ff81fb04062c9c5948df9168215940b88ac9167e12cc10786a7028e06f416886c10e8213f427d8c170c86204a564ce43157603c46b142cf971e2cf406681f11c862aec04c82a3165603c459c801f165e01640ed82cf013e1b4c5648b2704022d042b28211080235c459f4ac9803e2cbc02c8b8f167a033404c81db059e338c36b80f116720ca4130800d080233440fcc173167d02665c78b3d019a03c459c801f165e01cc04c8b2903f207ec0fe8b27166a2d0460484b30ae9102668b83f5166d0a8e00f8b2f0546097613f8aba819b03340688c6483e316840788b39003e2cbc05c80b704ba2aec2018b430b4a07c212ec409003e0974597440981e22ce400f8b2f08122b2460ecb3707ea3db2564cd6d003e2cbc02c81db1a2e1a6c12f86b70e2e01cc0038b29028a07e4593440981e22ce400f8b2f07fe3db2078cb8f167a007c597805903b602e405b844501e22c9c0ff81f9040207cc59a8b2916822cac167807301a2338c3898c1d15762b242588b3f19f62d147d083dd05060e9c5a18409166d33ee5c78b3d183a2aec00f8b2f00b203c459381f31656034422281f9165201cc0ed81ff166a0b3c671869d0e2634742d68d19000a0f72564c01f165e03c459381ff166a0b3c0ed81f9165201cc5c78b3d03e62cac0688059088a338c38980b9016e2b2260ecb8f167a11140788b2703f22ca403981db003e2cbc02c81f3165603440ff8b35059e338c3898201168202e405b878b167e12c4564c3df1a1a183e2d081f18c1e2d12078cb8f167a111400f8b2f00b2076c5648b3f03e22cac06880f109722d0410181fd166a2ca46fc82cf065201cc6718cd10e2605bc55d878b882a102c5a18cfb166d03c65c78b3d03e22cac06884450f162cd40fd8b29183a05c40784c1d803e2cbc05c82d105922d147478b308f172e3c59e81f116561114068876d15762b2459f801f165e0b3c60485a71a3d07c65c78b3d088a007c59782a303e207dc0fa8abb16522d0459a80cd09721e2a564cb8f167a111400f8b2f096a2b2459582a303e207d455d8b29166a03343c54ac9971e2cf40ed80d10ace05cc69b8ac8971f007c597900d171d2b260b9801f165e2b2460e8d3ea01b390c2098aba9ca30fec59c4e43803e3dc26b4c283165d34fe1948b34819f033c0658c659656) (ReplayFast.packedGroup 6 0x3560318b39034e009c2298b4505ca0354138409f834a069c013809f05c609a406ac307092e0422065c1a7164e0794039800f01d63344148817118c9027e0d381a501aa009c04f80cf16663424183833a813f069c59385a1166a027c5a185bd168a0d7402b80631672114c0f2800f00e61c5c36680eb19ea12ac0658027028f034c59882cb034e2c9c03981e5001e015c6c140d3834e2c9c03981e5001e015c2dd40cb83ca034c2b88b3c813f2cd40d280631672069c00e8021003e177406582e5013e110422282410179027e0d38063034a177406582e506122c9c0f280731672015c00780eb013e31a41ae8d27168211a416040cb81aa2d7c2e886330211026e0d38325164d018e11681a7164e091c04d8abb00c608b418f80270b8234242958b42813708b40d38b270b7e018c00e8021003e0fa42019025168602f416c82e31bde2cca04bc1a7164e0074010801f03f1018e0d38b2701d600a416783ef0956018c59e83f907fa2aec0bb80cb0136025c0a386b503b5032e1678063167a0ff455d81a707f62d0c593801d0042007c0de8b4103da0f8405f80cb017a2ccc16b8d68837b018c59e82cf045a069c593801d0042007c0de8b3303f335740738b351a560ca459741bd80c62cf41fe902a80c700a416783ef034e2c9c00e802108d603342278b410992018c55d8177037a026c0ef81eb03ca2cac59a8b291c222ccc81483f5166e345c350872b03f211dc2968b6e83f3185426241bd80520b3c1f7844f168213240d38063157605dc06684ab164e003c075814707c237ec6348b3b0d3e0ea468b8c1d165d018e01482cf07de113c5a084c9167e12ac0d38b27001e03ac01081d708060fdc0fc8b2b16862cdc0ef8567037a051c5a286c104621cac3a58b3300c60b42227c0cd08d600a416783ef092612ac0d38b2700ae003c075854703da111c1f08abb03ae100c20081f916562d0c59f84dd0afa1a9c39187950ac6196415c85df10750f8601482cf07de12ac0d38b27001e03ac1f08147096e1a9a1f0c1a719ad0b3e116831f034e2c9c01380bb04e2091e1928b2e845b069c5938057001e03ac116844108ca117c22c846716822cec59e8b4503da01dc06686b119ea1cac2598b3f07e60ffc59b8b430c2620c2116c1a7048e31a434f82cf15760f84597822d1666109c0bb83ff204d109e0678d17089d076e1fc83f103b50ea60d380270892111c5a28b411bfe0c1c2968529021108b6013801f045a0b5c20483a887c30b3c55d824718d21a7c13d83e11666025c11642cf848e1b04395802103ae0ff41fb840116562cf459b8b3f0ace0b441678b33045a08c469e43e1834e0a0c5a183ff07ea076e0bb81da848f069c59385af166a0f8404d81df045a2cac59981d71576091c171842687c3069c59380eb028a07e41f045af834e2c9c075801d03d620b40a284ab03f22aec0bb816f07f20ffc5958b3d16862f6c116852b852a2cca0fcc1d7080207e4595422d834e2c9c02b800f01d600a429582db05ae0b6416a8b45165e2cd459881eb00ea08b467180cd167a0fe41fd8b430b4a20bc34783fd0d7e2aec0bb8d7a8b571af4417452b834e2c9c00780eb003a008400f80bd1f0202fc0718abb165605bc0ef814519a212de63480011f85109e0d38b27004e07b40f28b41165214ac082847904d50ea65a285cd04d50d760d38e26845b335436b814d1a3620ba0f3c6c70e0235ca0d3c1a703ce3bac5a241e7834e0d7459982d905aa0b5c59a8b31165e079c36a822d0b420c84417422d83ce1b540d3835d16660b5c59782d9166a0b54598822d16720c843c1422d834e0d7459980ff05b22cd408080bb00520fbc63a822c83cf03fc59481a706ba2ccc16c8b3505aa2cc41b181e701d60d9636181a886bb2f4c0d38279165e0b8c0eb8f2683cf069c05d80ff1652007401081dd03ce2cac59a81d71c220b8c55d8b33048f09ec59741a78042007c0d38247165e09e459981e99f0209720d3c247165e016407f8b2900e6003c0758a830882172c2e28b3107522ce42e78b4508d2118c5a08b3b03d20eac04f8ce30d621b14389871b1c2e069c2db8fc5084e0d741b285ab0b5e12da2e7cb310db609721d4c247165e172c2e28b310882016407f8b2900e6003c232845f08ce2d0459d8b4503d21ac438d83a90f2512de25b8d328b9703fc08180cd167a116c22b85388b930e6459545c5848e2cbc07f8b290b8a07742e3cb2b03ae09722e2c441048e2cbc02c80ff165201cc007809f0d8a03ac01382a70b870d640d445b788820f721d4c3ab07522ce459b83f707ea3db455d427d803e09f41418b331f022aea2a6cb33066b09ec55d4309803a008400f80bf019a02f422e8b3c80230044130424781fe2ca403981030202003c123831f066a05441988639166a079c2a68b3900b60afc27d8b4506123a4c2298b310b6e16ee35787011aa116de00b80bf1996355c55d454d848e0cc459a810102060cd431c815b0052171c7f983ef168a119411644798b8e173c31c42cb86b20a9a160c01f1a4e05140a68b41095612d42ad8b3f0ae608ba120cb3d01ce03841208b32857f009c1354247804e09a2007c479057e009c1348479001e2d141668b311d260b4c1c68b34801f11e415f80eb004e0b04233846908c62ce45a08b3b059609c418f800f164e12e46938c6b1f89))) (q (ReplayFast.packedGroup 6 0x2ce209fce5d082a134c16181d716562cfc3948b3b074e11140668185028e2c9c09f8284828f077c25a81f0827f002402e807f008608e401683bf03ae2cac00f8c3d07822cd47348fcb1fb6059c0f085bd20622cc2082c44519b903560eb8b2b088a118c2348b3b16821ca481b40d3a072034c2328b3301aa0fbc25584d717062c9c0bb84270d361adc136826b063e0b8c0a581eb16690356066802b074a0ec41dc8b371676110c7158f6116622d1430a872481a70ffc5a190390a55027e0c080c9063e0154004801f013e2ccc16b86ff0812032e5a2829705162d0c59685bd1c49027e1748e90813735dc5a04099a05e084204bc033041e2cac14380e31665018e0318b331686104c5e9409585ca16f440d40639686018c2de8b2f08260972031c45d09c1007616b826906622c9c0ba801d167209ac2d0801f0aea2d142048cc50192172200ec2d704d20cc42c78b430822130a008c0e70545003e55d8011003a007c00782db1a81007603f810d16762d0c2258e50802301847b8400f97a62cca004c0631672027c594800908a2112c0d48b408013027c59481a7164e003c075801d0042007c0048b410022025404b8b45019611a405e8099167a380c6a580e116562ccc55d816f1c8d026604b8b4501a62cbc0048b41003a008404c8b2b03ae383c2a64099812a032c0048b41013600440698b2f00c62ce40d38b2700ae003c07581df0eda1a9c6718abb02e61c4c06a409780122d0404a809b0022027c59480631672069c593800f01d6005c00e8021003e025c5998d4b167a026459581df0eda2aec7c080df08c2332c59d816900ee1a9a04cc09500122d0404b8b330022069c59380d3165e026c0078063167216b46048e44812f034c26940958022034c59780631672069c593800f012a04145a285ad18122cd416c8ea6812b02ec00880d3165e00245a080631672069c59380eb012a03340678b3d1666025c16d82d5029a2d1459886bf0b5a0262082c01101a62cbc0d38b27001e03ac17382e1166a2cc40f583291a7500460698b2f00122d040318b3900220334067809b167a2ccc05d809705b60b545a28b310b5a20bc2ec81048023069c59380d3165e00440ef85c68023069c59380d3165e0c940318b39034e2c9c25a8b3f095600245a0800f01d604fc0088b450196079c1178cd08023034c59780631672069c5938057001e16b40ed8ce30e261b5c008413f80122d0404f8b29037a04fc59980a701a62cbc0d38b27001e03ac00b8cd102d209ec6658aba827f034c59780631672069c5938057001e0b6c16a8b45166216b403a8cbf105d034e0048b4101a60b7459882e5168a01d400782d71666033c0d38b2700ae0b8c59a81eb0d621c6c082c09f1652018c59c852d0f222cea069c0d300c62ce40d38b2701d6009c0d98abb057e16841ef871118d209a418f81750291034e06980091682027c59480631672069c593800f004e041409f81b3157614b459d81470d2104160828abb0367027c5948107034e00a400b801d0042009c134826b1ee616e47e34105834e2c9c0048b410136027c5948107020a003c0758027003e076c35581df03d62cac59a81b3072e0e641998db10c72165459641e788d2386a0edc0091682027c59481bd80ee06a62968b3a81a700245a0809b013e2ca40d38b27001e03ac00e8021004e007c59e8d8708b62cac05e81df01c22aec0b7852d167601dc355409b803a008400f80bf019a02f422d8b3c8013009c0048b2f01360b8c069831f04d1034e0048b2f01360b8c0d38b2703da018c59c84b9013e2ca400780eb01a633d403a8b3106de3a4a069c02701a5026e0048b2f004e2cd41ae809b019e2ccc16b80d381a6051e2d0826a81372cd40318b3901d6069c593835d1a4e33540048b2f03da12e402b800f19ea3fbc59882dd0195002604d82791666018c59c8147168a16b40d481a7164e07b425c800f01d6034c0048cf48353018c59c81a7164e03ac16a82d916622cd419485ab1a4d051e13c8b33034e2c9c0f68063167212e400780eb05b60c240658cf5028e0ca47228b2a8197027c594802700ea032c598414784f22ccc16d8309034e2c9c0f68063167212e400780eb02e21a9a06ac78b167d032e0d982a6813f051c59a80d5166606a404f8b2f00c62ce40de8147166a035459981a9003e033c0d38b2703ca01cc02b800f01d61aa436180cb063e170c1cb40cb81aa2ccc06780ca828f0354599809f165e069c5938329028d035606a8b45013e2cbc010801f05b60c240f480d5168a069c59381e500e6018c59c8057001e110423184690d622cec5a08715075612e41ed41bd96c60cd20a3c1a9019e027c5978027028e018c59c801d0042007c2208445017a2cf40708334835303545a2809f165e069c59381e501d60b9c1708b3516620d8c0f381a881ab027c5978ea701aa018c59c809f165e069c59381e501d60b5416c8b31166a0d8c194878306ca1b5206ac0631672027c59785ad034e2c9c06a832501a503560d38b27013e2cbc19280631672114c0d38b2703ca003c03980570d621c54357868f013e2cbc2d6801081a7018c59c81a7164e03ac00e8021003e02fc06680bd167a116c22b8b410ef22cea04fc027013e034c0678e4f1665034e0d2809f01aa069c59381bd05ba0b8c5988b350646034a0dec09f057d) (q (ReplayFast.packedGroup 6 0x2c9c05f800b1576001c0a2859b18d22cdc34f8d1680bf00bc12b8336805f014c0058abb00be038c595818101aa00bc033831f012e1bec029805f01c62cac073800b157640e4198832f205e2cd404c835907160b4c5a285cd09f616f4263841e8133002c55d805300be038c595806706622cd404f8b31207209947c3406780ce03345974067803e00240af805300be038c017800b0132025c385805300be038c59580e7167a00bc25580bf00162aec00484451a1a3f141ef8b45167616843058b310592019c0f1809a819b014c02f8cb7162e2cb204cc1a3099e2ce204bc05f005e002c55d80cf165e40e432e8097167e131c6558d0900a6017c0738b3d01c62cac0178097167e132c5a08565019e2cbc36680bf00162aec0c08098812f00bc029800b1576017c0678b2f2072197434d80e3165602fc05180a10012060c04b8d17165a2cdc65b8239065e0ed202fc063166500be0058abb1f12002400f816700162aec0178b3506623dc2017c053019a2ce4004801f02ce05846fb81690152029c0178b2f00be16b4307405f80a602fc0058abb04ea2cb46628283166e166c5a1402f80a6038c59581e1019a2ce40058abb01ce2cf4004801f02ce05846fb8169063e02fc02a90390b4233143828b37167600bc297869b0d3a2d1437d8e5500bd03360058abb019a0ffc7f040cd8012007c0b080530016033470181a2819b002400f816100a6002c07880cd166503c6005846b0012007c0b0805305d2089407440cd81c6068a04ac19102c1014e029806380162f4a029c00b15762ccc0298b4300c6033c59785c12071018e06a8053012a018c5a280f10016007c03082d70faa34ac6698de500f601fc5988b29167617bc4118363166a0cc41cc819b0fa61f3204ac0f1003e0254598807d020902560058abb1ee22ce4066800b15762cf409f8b3b19be1c3438c80f100a62d0c00f80950f222d120a4c6d7105d051e16a82f0827f03c400f807f020b34ac06a40f181760bc2066c0cd01ab2cbc067c00b04b903362d0800b20722aea029c00b098500f6655826a8017033c2d080f100160334599400b81e200f45a2800b1686043402e801f00a62cf422e8dfc80a703c406785a100a62ce401e8b4500162d0c086805d003e111408282e5017a118c06a8b3b0e4e0eac6de40f180162d0c06f8604819f002c5a1810d019e2cbc07880a7015209f2078c0531672002c5a180cf165e169c01e8b45021a075c595805d003e03c40828b3300220b6c0bb8b3d017a2cec222846907562d041ee8c5d0f290416597800b17ad03c60298b3900162d0c0678b2f0b4e00f45a2810d03ae017400f80cd1666185c59e845d017a0b9c1cd40cd80a62ce401e8b4500162d0c08681d71656017400f801105b605dc59e80bd16760334222846907562d041ee81e30aca1c4438986d30e4e084423a81691c1601160228cca819f00f45a2800b1aca3d82029c00b007a2d141188f7f166500f60058b43021a0174004803d0b4216942d18b2f167238ac59883fd167a0334224861300a62cb40218239005a0e941d883b9166e1c9459d405380162d0c01e85a316722fcc0058b43007a16842d18b3907fa2cf42d28b2f1c562cc408681d71656007c1fb8401166e2cfc2b3842908be34ac675403d80162d0c01e8281165d00f607882b9027e2ce4229803d167a101c59b83a707ba1c5402d81d7165638ac59882cd020a40bc35880cf16663894029410580162d0c7358e691a4103c609f8b3908a6002c5a1803d167a101c59b83a707ba1c4c02d85f7021a075c595805d0012007c2ea80f1008608e4016858d0ba2182432f8b27196e3f6c65c81df16662cc459a80cf1fdd03c62fb800b027e1754029c00b168600f459e80e11bd6348201ec0f1167e04fc59c800b16860a4c5998613019a075c595840b166e041401e871316821c9c029814681e3052415c813f1672002c5a18613019a114c02d810d03ae2cac42387270e561c4c1ee83df075612c459d8b410296118407886b0829304fc59c800b16860a4c59980df0c26033422985f7021a075c595801f0baa34ac0a48b3708162cfc42387270e260f741ef83ab09621c0c59d4149827e2ce42fb800b0baa2d0c086801f05262ccc06f8d2b0c2603340eb8b2b020a00f43898b410e4e11840a3c831167504fe09f83e9027e002c5a18459167a184c0eb8b2b08ca2d042b28a6d080215f209fc00b168618140058b43021a03c40eb8b2b00ba007c06f8cd31f0234ac59882d9165e01d411986db166a016459381e107fa0ca459e8261019a1b5c02f400b8292053459982c3027e2c9c2098b3d03ae2cac0668e67088a077c0b984b5028e002c3f3414782e6051a0a6c1d71656408c0c7814d1689063e2098b3d03ae2cac00f823102ee2ce43948b3a829b103459b8413167a075c5958403167200f43948b4100a62cea09fccf7029a04fc599840d0326063c5a084d700a5064e0eb8b2b203e2cea0c7c13f1666075c5959023003e05dc5a28403027e2ccc2068b3703ae00f4595417788c60b6c7c0414d83ae2cac004801f02ce05840c78193167e100c2098b39167a1ca459d814b027e2ccc206867b166e2cbc1d3814d168212c41ed82730e162e74596414d88262cf40eb840316722cac3948b3b027e2ccc206805282972cac0f181dd171904fe09f81498806) (ReplayFast.packedGroup 6 0x17747d9861e83ef26bc4ea8141139214f423782cb18f5018e0fb8062824712240914127824e0f4425240339386275401985dd057217a44e742b98282272452c85fd0f561a540bb89ae8067322c4eb89d50282272415c89cf006617f462684e509e626ec2438d9e857319741f5824b8b0e2efc2e882e505810596132824a82830b0c4eb8b6113aa05042a382c313ae195c4e78a590f521d7c2fe86070cb205944e1865b1332190415c851f04be16d42f68bcd096a312215cc2c313ae177462f418f8c7a366a0b2c2b9028208040c781650586326c4eb418f8586275c0a085730a46063c68980f703a505966f68d5302ca08840e942b98282080416189d7057226ec28a8c9b1fd2354c25142b98282080416189d70a8e275416781650a460ae411482c5139e17f473a8a58859f270c24188f10586275c6c28c9b1102031c2728e85134a033a161cea90a420504161854f13850b366e98da485870b344dd86430282151c4ea848309d208a4167813d033a042c2f28e410f461a5c3c383850cee369416142cf89d2120c0a085471a0a340a166c5170ffe20046e542cb8bca2752164c5131f610b06234860c8283050416489d68283147c0a042bf8cfe31f430e40cf8c7a033a0a0c2c913ae326c80788f1057e22042bc821b058226ec09a81111022266444089c302ca05042758b7e85830b042bb42c9857e3aa2162c5dd0ce90b0e60b88f08583367478b8d94857f08a46f142b98cae19c213bc27709410ad6115857e856717ac63142b18bce3002157c2af14f2180c53d42af8bf617f453b42a78bfa2322151c86f024a3272142c5810fb50a0e1c180850a8a314415e427d9c6e186213dc0750dbd09de2bb8c5b0af109d632c851084e3178473d426185e60de4189425d835e0b7a12bc33b067a0b8c01e42478bfa07e2122c2fb067d09061c683031b5108c62ae823109e6139c2f687f30fea1b844c0824512be09046d98d6f193a03c417d813f0726046471082391bea00b2120c2310bda13cc4a6855d0dc2139c4c0824512be056433085dd048e157437084f309ce26044c482571f32090212bc4f3131238ac6f2824192da0de4120410582b21a640828f631f2d091611884f30bda0912123c48f032509162ee898b0bf617a44c48581190a1d843af87ab0eea0912120c5fd0a7618f43ac8b870f4e0902122c6190483158452c42338eea1d7c64242318bda15744be86e11e160d441a5894312a635bc2f48748845f00242e9422d8542363a0c7c4cb018d060e0c781828423150467841f98c361dc4625868283e306bc1cb41ed88fa15fa0f4c38306fa25b20f3c63d1b89077e5888435161d076e4078bbc83af00640138132837b035c04841b380ee20220d4c2a11e5d03f607e8e9a811b17cc37b8366808f011c04641a7892e125462b41938a1e351a0c7c2810fb9060e3ee827f04e62bba0bfc1af17de38540ea417d9b32167a0bbc46f0c3105ce0b98c2b17fe09d4592417384ee2c141478bf482df2c042b28afc829b2b9c2b28b228297167c31a831a8287161c2f485da827f3f5c6b74105809a010c0cf40f185f6328a06ac3eb177d033e2a180ce81a7141c26d40cf8222366a066c029003604c2065c98d130a11bc4b940999c92026427b84f91489027e80588b4813b01fc2308e0c8007000c5b88b65055e2db204dc34f138902667248a611c9213d45244097812e231c45c84e71181025e04b8ee31165025e27988b080cf0d44441406398da156a02fc62f0c6e0cea029c0b704d500ce4e785df13a900be3178d9e803f0a8417a838706f60d9a00ec37b1341003e6d08f571f1e3cd2005c2030ab5002631a862d0671001e2fc85810dc900160be8179030e05fa001c003185a0acc5fc4003856a0ac45fb400180162aec7b8800100162aec0018b35058a0b4c0658b328007000404e800b1576000c002901c80030024599800b157609ec5978009166600040058abb000e2eaa004c00100a6002c55d80e7167a3dc40048b3900162aec223844916822d142e680d28013002c222845308a22cf45a2800f1681001e11c8053014e002c55d826b000e2ccc14a8b4316d616f43438b38800f014c053801f01ce102459e8b45088a173459c400580a6029c11c826b0cbe028c050800b1576002419683b505222cdc00e8b328003014c05180a100162aec0048001019e2cbc001832d06660a441458b33165a08e4033801d166d000e0178b2700a602fc053800b157609a41378cb9165a0a1c1478b331686039c07185c1167a2cac59c81430ed900060178b2700a602fc0058abb00aa2cd40f580051666038c595816f00022cbc194828304ea2d0c0018b2c800300145998001166a002c55d8cb7165a00cc029802f164e038c595816f01ce2cf40f580bf00aa3f6c5988fef0d3a0912002c00100162aec143827b000a2cb411c8b2e800b014c053800b157609ec1348b2e80032cd402f8b2f000a001c000831f005e2c9c0f58053017e002c55d80631666038c595816f1c523462002c31f005e2c9c0f58053017e002c55d80550e2e338c3668cd5000a00bc59381eb00a602fc0058abb00aa002400f8b3d1c06039c5958b330f3234e45948b950df900160058abb000a3e22033c23907690016029800b157600bc593831f01c60014595400380ce1c5c668869b00063462033c053005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aae22c845d1cbd1aa670c8c8908fd172e2d185ca890f141c7a3415d890e13fc0ae46a789e613a4518426b82b6095a004c58b04d6002234dc50f19f105561ca81548c2b0e5430a4691942a13b450b468f925e24920f3c10b03cd1a1e2c6858904891a16025803f08411a0e2a0891a8cff117c20e467b8a7614f45144671870204540c7466d8906152429d8d030fe219cc085813d1a5d013e02784a88caf031c19b46198276396c23086128357085c0d587ee8c2f145c6e04615842e0e7a309c4890c1f0cd407c85368ab302942ac460b891a16f2304c45f0835125e7db87a6828b14ec2a4863b0f021e5c6788dc318961cdc39981e106261f3c24184991f7e12ec25e814518d62d520aac155066d125624a8497085e3f3c29a45db85f6058407b8318842b04bc2ed411f842a047c0cd460585a2129a278c60510f213c44da460589d213dc43d45f18b460ce22f3c159091e064a15ac57d056a02f22efc54f0fd5176e08e802c819f120c06745538afe15e42a9857c8bb30e4c133822f0735175e31985d2845f197c16c82db045d17461d584528b9f148416645cd8a9218ec3ac8fd087ab197c2e983d507d218322e5c265089517267ae88388b8f0e0c60b45c38bf605da2dcc3b70b7109de2438276822713fc0894277972613fc13b43f98a9e0fe2251c12d0b86128a1b4c1b906d110e63c086f306d10b361118d97059a403a218c6370941077e7fb804e83b7076c0ba81df158610c421c8ac08b8b2c7c0ba8bc88b8704b475c449f81b2024202ec05d093d112e02e844a888b017422242d180ba0b421d2c05d0749041602e81048547017415142cd80ba0b320bec05d02f9069e02e81a6813b017404e40fd80ba03f22e0c05d1cb116fe02e8f248023017400845bd80ba3dca2ddc05d1b3116e602e8f328b6f01746e645af80ba21ba2d6c05d1c1d085602e82148b5701747b4424580ba09121dbc05d076d169602e879c879b01741e645a380ba3d8a2d0c05d0fc9165602e8cd28b1f01746ae458d80ba315a2c2c05d18b102f602e80bc8afb0174627402d80ba00b2246c05d091915d602e8a5e8ae3151c1fc456f890613a43984567834a14d22b0c5471cf915363bd817688571c6c215452f8c4e17ca295c05d02563d9a294c0f702c1148e7b7816083bf077c55f451f95ba06045d1440988122e945d344d782ea05c4573441998ce37821b1c483031d02ce31b83628147166c20c4061851609fc5f8405d8166028c178806100ba2bd42cc84d704fe2eea28ac51f1935144617e8f1889f704b475c84a689af01745dd827304f22baa269c32306422eb2200c4011821132e2fc86188587160c16144c991c20e044a544c786f60df447144c5980a09fc58344c38c6a18c431b85d712322d7a093c51b025232746478f310026323431b84c3024d113e4a7838311ed049e093886f0792113a261c2ff191912e60838f3a896f17b428c866c882317e42088618896718bc28c8d9e893f3d6424f82d0894b3c2c4bf84e912ed12465ad8af9038206e45a84467810a0002231cb73187210dc61a407380e6336a22fc45f032a3a241d143c78d721c241e3445f8472117c23143a786a200ca04cc3a708a5025e04c809688bf17a411c804300ba3f7418c82fb04d202b4172845e88c739a464e8fdc88bf2d7c1f2879c88a7016c2298ce0889f12343a2444b8c72125c22544458326124475d41db901e076c2228b4a88971254016444588722f12195c6ed0655089e4e68261143d03a611380e88883291c53a8a6909ce2972214ceb714e10dbe1b7891f0a7e28e2213c5e91cbd0db60fd836d0fad104621885f088130c943dc4401864a2ee21ffc37911ad0fe624784dc87eb151445343ef9da2150c2a0892087c30e0c4b143df87be0f8444b84e911190f8627584f713fd0f7e44589ed09e227da1eec489092e04ca1edc5510a690f0605b83bf814a0bc2184c3091a623f121dcc6310c6a174a1dac46f0c3d0ec62878159033a0ec4013849301f6064c7bc415d8aae05721d4c66107510ec60ac819d1e1a010409c43a989be017c17182c0874b02b47b1866119822de2089c4870941043e1d281130222043c4df43a59172218408a888486df14f42a2893286cb054c70243638c62137a1aec34b13e90cfe74c83790702244a199c90d066623b219acfe50a6d0cce486837d13410ca61c38c94850b192c14241938cba064a189c64d1dd102d601380b48613112c6be41278a36049a04ac1f30129062e0c58c6e8163062c05842e189623f2216fc4871ff50b7629f8e82816b005c05a41cf8a7a362a06bc0d7039d0b460268c98809f04c409a804f1b390b3e10c839a83d7015c0f586ae858318bc732426f85c609ba13dc51b095107de13d836a828314f42b740338282272401989c305820b3c4eb8141139200cc4e1854903ed0b3e01989c3028227242a489d5135e14f423785690e9e312c40a89cf059e0ac44cc42cf8066270c4ea8141139215244d7853d08de15a43a78c4b102a273c3a9873b059622046418483195226ea165c5ed1bb10b162f68c008587161434240338586322c4eb80331b463aa2161cc8b1d590ae62a4838719e100ce2a38643006605044e482b9058313942768cc913ad0ae64ea8033028227240fb89d7135e14f423785691f5e1d543a783850d2a312c40a89cf00de) (q (ReplayFast.packedGroup 6 0x6aa19ec6ad1e923b1a08ec10d079e1f7c6d58605023a122c2c641e7805e0d2c37f802f06961c343728575067a10640f34575824217743fe821f063a130c1f683eb0086012479044878242087c1cf83a303b20b6479144198e1a049c37b433d8dee15d4386833d02522e4a19ec70d0a4208a437882cd0746121c16c82e9005e18ec38986fd067a0bc414180a5049a10622bac02f0e1a148411486f107460b64657856e8947144c2514107820e16341ddc02b077615d2389c5e314791c36017870b86960d5444a467f8a2636742448ecd0cfe0f242174487805e079c0abc521021a177411486f11c960b6438581a10ade055c2be84868e171bc472582d900d60bc22b7ce6303fe06820f3c5e503cd0fb608685dd0e11079e37b85dd06ba00bc0f38ec70d5a0fb4172826904a20c5a1aec2530285079e0178a470dee245c31d86b30e160d742ee802f021a079c2b782530e111c2e1a589fc8e13130c1f285a48dfb179437e46d78a42370236ac54110b11ae635c88d306f6239a27cc6d509e613e444546cd8d9a1b5c4f746cd89e613b44f64683940613cc4fa46118d9a184434147058e0a23ac2a088e88e0b150c2a289aa8dbf1b7c494854112391b7e2a18545145519ee33d86de8e073b1c35682e50db51c0627984e913811bfe1a8899a8def179437b46fd8bc624da372c02f0dc91bde01786ed86a23ca2372c5e3140d1b7e516854512551b6e22e860c8daf13a44fc46ab970a2d4c5ae8bd08c9319244cb46458c8a1aaa36ac88f09ee27ba096c12d1e091b3630889268d8f1b1c46e837d12cd1b1e1c1837b121d1b1677289b886db0bf46f441fb86da07ec09d83188d8704b427d83190d830f441e485a4869b0d344db854113591afe35f89e50a8227ba35fc53d0a7627822ebc5d51d86175a26cc63706021362095c317063a04ac2d246bd840607fc26d45d78a6218bc2eb46b987060df449f46b58a363672357c6af13c2151447d46af8a86150447c46ad8cba0352342ce610d091aae323864913f509de2a782768d3315144554687865e0d1a33fc6130951155e2ab82768ce325741bd89dc83cf3d141e281e7063913262a18670892b132424a838311e519ee2a18541123d0e4605b83911b1917d61c1837f11cd0fb608685dd09860fb42d245f19aea0c722e6c67f177d095e31a82568b1f14fc2e64495861a0dfc264422d854208b441085f488f716842cf44799af23b0c2ef434792920dec1c189a305de23ba198c67b146a1504525432f86fe0de41c0896705de2372125c24b149e14f4516424b8a760d1a0cbd009149e13e445b411f86fe0de426482ef12d500be0178479023d00be19882fb005e04342ee865f032e37cc23d832f04ca069c2c3810d0286112a0cbc65f06620bec017810d0bba35bc12882531be60c642d783bb1cbe2efc12582e50c1a1aac2bd81970aed0cc623c833088f7197c2ee83eb0d72397c5df847b1e0511e6017810d0a420fc61148e4b073e0f562bc858f0afd0cbe2c3865f177e174c1f4832e82b73d140ad84051e8a15fc35a857a82b73d142bf857907e2092a08fc5e50bc617c2017c11f079e11e43028253021a09442468745005e05163cd901a823f125423c811f0bca178c4c38a5514da00bc22f83d502b6298c0a285f186aa232a0a2c643063e05a464f8937070605121dec5e5067b178c4c3402f823e04342ee833d09ca0f541e7802f0842107422c86990be20bec34383bc8be317741e78699109e17c234cc59f0c6612821eac5e50bc629b42798a54867b0f5419e811f079e18143a1824d0c7617942f18293126e261c1418a3c8c17182c19b46879e0a04743434605821a17742cf814b0b12162c10a43d587aa047c19e8331079e04342ee851b020a17c634c87a487ab177408f833d079e167c31984a1094e213c28d80098c5a18d4319825701ee058405b81ff00110cf608f83d50be2181423c85e50bc629b452a86430bc6179417d815b14c63274241856f0a92042c24d87a90d021cb41c287371d4a0cda0adc2fb021a198419e815b0d0d182e0c4839e8c0b17740c185f1823e12542e5c2391eee38941ce44959ade11e608f85e50bc60d444e843d58bca178c52a853b14d90cc62f2832d86aa019a151c0a7017611fa08fc5dd0cbe161c356811f079e167c151832d0d5a047c15185dd0b0e0f3c2cf86b90cbe106c1f483e50662174c1978637060e1812198c5dd0b0e047c1e7859f021a1ab420d83e504ca014430542a3879e1774151851b08410cbe32f8fa31fe2148c802411f823e0f4c08683cb0b460cbc2ee865f177e161c2e983e91fe23af2197c65f0b0e047c1e9810d0796172a08fc6ad0d72161c32f86650bba167c08f852708420cb60218ccb08be37c42e9411f823e0a8e2ee85870b3e197c086806908be2efc2e983e907ca3fc42f8411f8bba161c356865f08360fa408f85d307aa3fc416d839c823f17742c3859f04ca0434356841b07ca0a8c6c484210d72047c04a8331073d047e35685dd0836161c2cf810d07ca099415186b9065a11e468882551902099c1f484210336047c70d8de509290cb62ee85870b3e0434356841b07ca09941518d1104ce0cb419786af03351ae62c3865f021a17741f58bbf04ca18242d0824b1b691826304859e8d6b0fcc1254605821a1812357c39d044a0bc2356c5dd0d52) (ReplayFast.packedGroup 6 0x6ac18b84e502560b3400d84cb012d06ae1c880631082052c32181d1020e0c5c180848b085e19a46c98785189606ac0af852b0a8e19c43ad837b1e2a0d2c4ad448b8c6e39043c387850eca312c1fd871a885f06ac31b83bf044617c42e243fb84460efa1c8cd6f066b21040318309879616aa156c48f0669018e6b78c671082199431d8063109e041c156842f06960c5c18e85850d5e18c431a82ff0602024c2d0859f0f023dec1df8c4b09ca1b3c0ca848b09be151c1f18ec307f636043f487170ed10ab6384831684e30f3c738423393fe225c502813b89de3292031cf43027607a418b830105fe18d403183ef04e20c7422787090b42042c2cf82af0b1608cc2ee85f307221602138c13b00c60fbc7a181e9062e0bfc3848729055a0abc303874d04e21df43b18309070e2f52184ca0d12be06a45044063862e18dc36084a70252018a09dc13b062e049c3848309089f08a41df413b862e18dc0318749063a006c09d406386020bfc2d08637094e1f541df80631aea396a217c34b089d031e308867b046e1b7a05cc523018e3c7405c842f0a691fbe0528e868fd71fac2f08a43010a26323f5ca3f010a26223f4c119024a00b23f3ca6f0bc229d23c8c53d0a7625ba3c5c34b0d7d0eb61d684528be71d943ac863d0c42296c39385f2809301246f34671869619c22dfc3491199113e227837b0b7d1dde1a488d08e130d742f487088edf18ec3bb47298f16282a138ca2113be245450e8a191446229413887290f9109b61368e691ffd1d6e1a58355110d1d1e2be857e8d2f35fc5ec46458c8a27fc3288a088c8b194c32a8a648c4b13943d24309863a042c184458194ce29cc2738a5a846708cc533836314b508ce3c882330bc229941b18a56846708cc2c0875b14ad0c26184834b0d990c2648b8645020e18ec33487870f1a1e2439787650ec21a543a383e10ede045c34b87cf0d8e0f3431283088bf3065480d41ed832a07b4665423392be26244c2823312e5160617685f90c361dcc3ba87650ebe06a413889de846717e42c082328a9b15340a0475b8c7a1e043ad836314ca28740d48a668c1f1ee4468413b8c1e10bc7a880b9027614ca3a6c63d0e4e2a9a26eca6514ae139c53740fd805a03f407b84dc8caf195c1b946918e9a1e02274c69109d213cc50d47e58a82285a069c3e301a5136631883eb09b11f6e46785fb11a11f5609781e68fa73d9473147b98bfa23323c8ca5d06c629a2214c79d0a7610a475b87908e4f296c3938a188f3b3ad452943af875e3a7238dc3310e361b0a3ccc3231795079e24681e68f2b29bc2a48a648f2729cc2a48a668f2317f4535441f817a15f41f4841e883b0f8c20e45c59eea14ca2c5c98d14f6288c53a8a0d0a062972295c6310c6e122a263c38306f6215a245d01109b911461a488b283d3131c0f4891486df0f040af411786de122c6c940a9817602a417840ef81de045a223c451088e2c4a0c4cb1f030217140c48bea8013161c004414b8b3e052c2c585890a551ac62e2818702f22b72215c42b0d61076e46781db148116de15482ad014e02dc05d85b68f170d24467478395fe05e4569477b964609fc613477984e62c02349c6930cdd030e0618cc28a3f135c28f476f8c8a364a3b6c3990add1da644981db13d11d9e65b8cb907391d2e014801b02651d266ac831c8e8f1e1c3978789093a0f861f086b28e830df44334733962a0bf422544c5898a1ccc1408740898b0a5c13f84c5185617bc60d474584fe30aa3a0caf315f51cce58c8b070bde2c9213ec5fb04f91cc605d80a918da0a7a394c74d0e591c9e150897c8e4b3e8c234855a8e4702ec67945978406002c05d839681cb039423f4479862e0c640268c60831f120c6eb818e886316642cb8431062d0efe1d1839f1bc20b641df4233846605da1fcc6610a1605641fc44118a0e11e2184c767082217e4184471b9d023bbc2118f5e8e33191c2768d928e2f17ec3018a068d871b0c2a0853b146d11561c38e9c858f11bc0bb81411cfe187c22a82c703c6331a19ec5e906791c562c0860319091c4e51384ed14491c362a089708e0314f450746fd8e0226d427689b68def21e4279887c8dcb169418b46d586f6395a361ca2b0a7a2932356c5f902ed132e31884d907c61692219c7e90866132a27dc5430da90c2618485b0845f0b5c11741d183a213ea2abc5e91d8d05760ae85568d1f17a435645f586f617d205ac029016906ce02d81b28c570bec5c545b7962a16da0e5c545039508de2f182368b5716ac09546138d1e13cc276892287c3184c1be83e08c27242c1bd88da82c73e547d48162879b0f341c1837b122116fe1be88d4879b25a41be88de83a307441e64575915a151442f442d8c2610bc05c861883cf079c6d543d19a1e123c2df43bd89ca15fc04b43918bf61dcc3d3862b0c3508560e886c283cf0f441e48215091a3faa083c1070ded055e1bd837f134d041e0f3802f020e0ef41c186fd090e15d2083c1e7005e04342ee858706ba0fb42f286e502ae121c18b848b0632094463b839102321684016810707ca0f0c21686a90b6e01ac20d46ff84463e7407c81d48c730a8c36d44b98c723d6425c411f85de047a372c02f0aeb1794385411f823e269c1bd894a8917122c489837b11c1122e1be838312d5079e2f281e6883317ec18941ab814a))) (q (ReplayFast.packedGroup 6 0x6402585870356050c32f83cf00ce0bbc04e8cbd02ca02e403d80791c7625d205cc3cb0b4612e42d0409d87960f3c32f85871c7225d42d184b90b420f4405c82650681019e32f85e90446056a025c04b079e00647098123085a006c083809d07260e54321811f013e19a4033878707320d4431d80331fa614d2033c019009610b41c98395023e0e341e78e1300ce0e8a08fc2231b2e03362898746813b012c04e8019079e0f0473782ef1c26019c1cf409f86a23caa04ec04b079e00647098d0105de0e8410b8067891236ec6ba85c48097012c00c842d0036041c066838507260e341ca809d07320bc408f80e700ce199473e83bd1f75027621680cd072a0e341c9804b0032006c083811f0256019e04e8067013d04ae6748018823f047c6cb857d1a59033602580190036041c33280cd1b4a027404b809e819b04ac174804b003210b400d81070cca1044177809d013e1b8406682a682570064680804b0036041c08fc09d0be2027a066c37b06fe0d5443a409f8c7639041978cd8813b092c36182370661012e21680190b9e006c08382ef013a0e4c04f864300ce012c174861080cf291c27484a506f60bb4033409f843e143c2d5806b053d027617782eb06060ba4321804b148e13a4252837b00cf17cc381404b8d82047c6c94019885a006c332806700320e3402581ab079e245c1c0848b09ca02740958096813b10b4033804b03560f3c48b8019071a006c1c0848b020e08bc0ac855707d63fe4736404b8036012c1e7842d00320e340668fb90097027c00c804b07320ba4216838d00ce006c083833f0c86027204fc42d0032012c1cc801b0762190c033838d020e02743338a46813b245c37b404b827210b400c804b00ce027c0cb85fd0c86245c1c68385003618ec7d284f306662f52025c04b085a0064033813907260e5448b838d070a006c083863b045e0d1c33083b102b21e9c11281510b3e3d740da809d10360f9c6d68e6c813b05643308ca3058214ac34d809d1a9d05463198256809710b400c80670272190c2728917071a0e1400d81070c7632f41178381009605440018bd506a23394019415182b210342c885c9033d04e6216801900ce245c1c6801b02a90066033842d003204e42728151060b0e741e0870f073d05461e7827b0942341c02f4139820e04e4720878700320f3c0d5842d02a2019c00d863b0ce20d1a09ccfb9003310b400c85e9073e1c141ce401980ce04e400c801b020e19940cb8917085e1b8417682a68033019c216813909ca245c00d8107073a0ba400c83030c26291c274837d0e050c0e7ad8cad1c9d08be48b8613148e12941c182ed0e0504e60338917085a006c09c85870d5a05561c0848a82a30c0c6f28e2b1cee198432b4139820e006c2168067027239043c38765122e1abc1828de5092a0cd414d8f2f0d0d04e6216813902a206ac2f483f3073a109c11780a90c19054609c8067122e10b400d81070d5e3794715833703220e7a09cc42d00ce245c00d81070272197c76c86ae8273019c21689170036041c31d839d05d2006432186690f0e1b7c3ac4019a04237947158155066e054416a80a91e363e0436880190272068a1a3c3810eb1019e2168523071a19fc33d84e5085a148c1c6810700ce17a432f83470d0a0e641148cbd000604ac436433f818e0cfc15340678a46019c1cc842d0cf613941c984f68ccf3f4c1d344f79c6a154a033c01b085a19ec2918e4b071a0e141c0863b018e199c7d2875909ee1e9c033876b074d148e33d84e51f6210b4291839d0bd2197c1a3870581c608bc17842a79f4a13dc15380668a47006c33d839d0de20ba40838704854f1dbc29182a68e0b10bc0638fa509ee019c381c523074d19ee164867a8def364c19fc9a51fa60cfa36fc9a51c120cfa33dc6df05d210b400d81070dee0e341c0867b1ef51bde36f842d0036041c37886f707020c1237bc3031bca3c6c6408027066e3bfc0f981ac8dbf10b400d8107073a0e341c08e4b060904ae2ab812b028637c466545238bf61dba08fc2ef023e3824321803306fe148a360c24b1c121b0a197c9bd065d19ee36f8e090cf51ae6181838d1db21ad431688068d6b0c0c1c68de51902195a357c3811ef517d61a9870487ff0d541a88862819b03346dd43818d7217d41c083fe860b3e947bd835509f5059618281648d5b197c181838d1bca3a1464087fb1e1e4012338c3511de5184631d82eb0c860e1433487870f1a1a54197875904963a8c361432f85de0cbc08f45f386a20d322f8cfa509ee0d4437b45ab843e3c3229ac11f13963f044d844cb8a7a37221a3c5e902b50cbe1a3837906fe259419789690d5a25821a3c033003a132c35683468a4725e44c1896906f2395a26fc3cf0355132e4a0837b133d007600e8946885b006c216834b09960d444c844cb8696006c376810706a20d54019887309960d441aa88730066263c2538eb10c8619a470385c2899713cc75884a784523f4a245c1071ef510b600d83cf06a20d2c1aa86b510e50336066842c83a30744476442f872213dc217838106fe236a217c943070623aa1c8c39107020dfc428439190c60e0c42941d18706074219ac03307023bf401941d18702251a031c7d70b89006e0318b0918ce35bc00d8335035717a47a2412b8bd21c0c7a3401b9ade018c0e886651082) (q (ReplayFast.packedGroup 6 0x26e7dc809180720cb404f802f06660e9a01cc039019502064578135021e0244233886080730b1401c8081097100e601c82c50a76026c0a4884f137d05264279014819700e416280cb139a261453a84b90c7e0dfc2a885e70fcd032e1628039019625344ec82ed136611bc0a4824106f204542828e9e829327644d9846f129a0bb44278e9f022a125c1bc41159b921df42f0869513a6052430e40cb858a00e431f811502a205a40ac82410a1e14d43cb86790efa1b2437586950196062c10f85ab00d601a41a0829e8317093c31f83b1040a062c0ce81cb12760bb423780b90c3a17842fd85e714ed0676490842f1425062e52e8a2f01d224b2065c2c5007204540a8863f02d214d412087970cf21bac3ab850f02b22634065896d0316087c2d5819d00d2042c1da826113120a34208418b8a1e056433083b1040a15c42b64151858a18fc01c854506fe131c1a782ed202e1df46e486950bc2187446681498bee155a08ac84f0071024e1bf863f0cf2314c375829b04c23794452405199ce06f404940398072014404dc2c501033ee47c8403980a20b1401c89cd130a29d431f837f049e0bb4629867905361ba43758de5057a28ec1138081010a042c7788934807300e4162805101363a7c32f811513b2271420689b30a9205443d84115858a014404d8e9f0cbe052408a81519dbe0de208ac1690f2e19e43c0877d0e7a1ba46258695022a212c4268a5d14d21104521848319fe0c4c762879f099211b423884b6822b04544c08a3305da11bc30e85fb14cd04562f485870cbe19342a48cff06260e142fb85fb084e174c1eb83e904ce02f4112839b05d2045412782b70536379439385811f7904564b9897d09ce1ec204dc5e90cbe0f3c091851b09be12840a8863707d209ec3548d110842062c7704039858a01440b4831f1f723a7c01c894d13b227141ab89d3137e103417685490dde17842fe8ddb1bba120c12386b7106a3d2a01ccf5506221e5c3c0873d189600e453c8a5d14d211041878549062616a47de40398efa1a5401c898114ca178422640398eb23d542a48ddb1312295c26e824f09060d8c08a8fd10071014616284b903a214ec0288445069e26fa028c051058a12e40e8853d0136131c2a283c9069e26ca1e4c7b9119a0c4c2f0851683a315540e880971d3e026c2a484c70f620f2204dc09b11810f264d98a2f115e3b7451941d18aaa0f2435c805103a2131c2f089d28aab1ad41bc43c98792014632f805109bd0f26263854505da0f244e289d30bfa32cc40a43c98c7e0d3c4608ddb119908b615787590efa1e9c3b18f5512f60c4c3ca879314d226040d48a1c83a318fc3c086f30efa1d8c3ac87a7055e3d54189867d1302299c50e85470459055e0ab8351129500760e88f7b1df200721c8c3c91df20e422a8c7590ee631542fd8a728a8b25341a7887080a312240288f068a6b0de41bf824110e10c461bf831112f9148e2f085fd09fd145e63e8c5489ff38cc62a44fb8a9215a44218a588967093400340398eb219e471886e90071124624882730d5511361768dd080c312cc030877880c718dc03143d59c961bc429083d48753197c1d440938126068a14cc4f71c9505261e0844c80731dcc36e82ed1e72187c15e80391ad61a8c0a4829889e32b1c77d44e98152156a124c53b090619342a4824888e711cc41f44c793b20d3c46844b9939a0d3c463405380a6327225bc2d3107d014e17d865b1802322c2f58052849312dc0bd81710492373a25bc4830ad6325c3a9816d1da90cee5db84bc82c315243268ec51a1633c205bceb3196a388419d80b702c10ce60eb805380a63ddc7578eb280a70cec19c80530a5112ce0308aec875f0ebc14244ad958e0de41c68da51df623d224bcedf0cc21ad2067c88511ea033c4e24307860e3e7a245cf550d0103f627f82cd01f91116463853b11710f6e2a88b9907b50c461bf8311131226144c0898d0bfa37721bcc379129a0dec4d4437986fe0de44b6442f822a0982216c497062510462fe8b86861f120c1878362881b273474689be87f31e44386897687eb0d543d943ed870a0e4c2be83ec87e700bc6748da5070a0e4c74583ed8ac21e8a1e8c4c70e8221421e4c86310ea0dec7bd41d183a23dea1c8c3911ef50ef6353871283270d440c986c4876b05640c9844504ca0b021d4cee101ee3aca1d2c35506a221fa1d0c02f1ef50d1e1f585de86830e941f183a8844308846a2433f8db20e7a19bc3510df90cd63c787570f1a1a543c3871d103e0b1a185c30b06e50cce72087851896190c3b584ad1c1108de1148236865f0c5c18e82ff0fd10c0e181896107062422181c37b06fa2362175c3550696222216fc2e9050504ae27f83f90a9e04aa15cc3511d550ad61a88f4c854f0d444e3427789f60fd442d415d90a21514434413186a213c2089c355072103f628986610226057416f8daf079204c4013802101ee03f41d285550569095e7968668808301040c142378c2e3e9c28b82771b3a101c3e9422f8d32217210bc35106aa3a5a00ec9650039079617d83ec827307fc09c41df89563d0a0cbc4b3096d0596326866c82b719342c741558c9a0ae20a8c5e90b99033e27580ce8273176c7a7407383ca01ca095c1df095103a6176828281730bb41da409d88fa01ac074404b8a163b4a00cc42d0036) (ReplayFast.packedGroup 6 0xdaa027c4891b2a14dc02781a50f4e1bd43b2852f06d5014e6d3876300f60b244fb400788de257c00389070706021402986e70e3e1a5416e82ed057617bc30e405f953206f454540538eaa257c0038907070601ec03f89f6800f257c2ae82ef00a6001c4ce40538a7a157431f809c800f277c1bd85fb016a0bb402985dd1032017c003858d029502764af82ef06fe093c1768f8513bd025e1c184fe8103120c325853b0a92139c189842d1e961e9c3d487ad0e5e1cec3ab8dcf097615ac01d816b07b20f1a03fc3cf09123ee44278dab046501ee31e8ee6800f257c02f821513ee1504505863d00561624506807f0b3e09340038a0907760f941e184c30846097403d400785da17840038c5513be1dcc3b882fd140101fe2ee85e918aa13fc50487730ee20dec3b28c4b06da277a03dc9df06f63e2a02fc8190611014e10a89f70c7a15046e4846f07f62812027c5470a9e3d0c33e404990e20a84452402f86862812012c4f9112d00762a78578802b1354268823c8013005402781bf0011005600480250b0e0ac400e82fb0ff6002401282b1003a0bec6f98c9d002a00bc6cb83dc805f002405780ab0ab61fe2012c009014200940108015005e332c0248d970c56144c1e7884f08621e92024c02f001202bc01080ab014202b440d82fb035a348c1c2802300a635bc03d8e85021a012402f807f07ea190c1aa87cb0f7e1b543e1407f908a209c42487f5107a20cc325837b0c0618f429d8bd480bf00240508015199601fc03e88070b26017c1aa84c50f99017e03f807d098a2122024c009015e02ac05080ad103601ec03f881d0ab60b0429c402f80120b1400ec01d06aa0d443da401d8fa20d3c4024009805e002400e8587048a35ba017c01d001235bc09f825101020912004c01d027e00bc64e8009023217046b7865f04a217a42d0858d07ca2efc21382670db61822004c02f003a0bec64e83a904ca04fc32f8009089500be00e805f193e35bc17d8c9d023602dc024802f0cb619040858743012e19a43c6869504a2027411d80cb018e0fe4125842918a9031e334878d0d2a1e1c39780c71b25032e0178da50c2a0fb2063c527018e1f3c1aa88bf117a22ec2e188a8818f181c3ce8cb1185e0d6c1aa889a8093017c00e8c9f0e8635bc17d8c9d023602dc32d8049012f139416680968093007402f8c9f0e8632746b782fb023602dc32d8251013a168406385dd0c0e0abc11d85cb0bf218540d685290726033467482230afa012473e81d50a5a032a066c527184a09fc59040c79ade327c17d8c9d023602dc32d85990b9617e430382af0e8a2c9202fc01d019e190c017863b019a03f4128824d0216017c2cc859d0b6e031c6f28105009e043a082c6430e9617e43128104821f043c52383bd094a03a4309410f9ef619a43c686950f0e1d9439787890c760f8408b86c706060f342af849c80bf033c01780cd003a03f412982510252079c1e7809d0c86017c2728d9c80bf19a408b81050f0e1e343b2869506aa017a067c0cf0226007407e8ed7019a094417d81150b32172c30586070b6e0e4c1ca838d03f6047c2be86d708f217e4087841a823f069c2e241158b3a03f2089c01d01fa094c06680cf04a2079c1e781291dae16642e585f90e6216dc354860b0c0e106c09c810f9fb2032a04ec2fb071a027432b410586aa0f446c940fd9ade0072067c01d019a196c0cb82fb1f6a0ce2066cc9d0039032e26281da813f405c468409d9c563ddc1b840818c661624040409b8216024e6a4819a810319842d1826b0059019e330830680a311bc27d40398bfa153200ec039003a013e2e78050807300e400e804f059a13941f9404f8072044c321802f003a0cb4027812b0a9e123c0338d930102139476d83a4809f00646c4802f0d6a0e040278f7b0592019a027c4e5009e04c2040c6431b26139431d87590f4e104452c846b0a8e15da033c5f504ed017e0ae822f0aea06a421988988073007401c822319d236941c98e8b0af6153c110801d007218546d28393010233a4745811f044615ec2a3838505d20bc406c81d90dfe380400481370b3e019c2ee82af03f2131a01cc01d0072017c11485210bd2176414c4091931a24ec1418a4280bf00e400e805f0a0e0d1a01cc01d00720146114852100a2024472582f107260e7a048c521014e13dc04e4039803a017c07e8081095a024428383ef1d3e15142bf846b08fa00e4263834f05da0452048c081003a151402f80fd021e08ac01c8135043602441c9839d092e181c15782ab17360d3c7b54091905602f202fc081003a12b402f810f0a8a024444288d11172218412782ed0a86024a048c34f019e26fa02fc05f003a0e7c1c983950199017e00e822b04361ad402f8393017a18643ef405f84360f3c3ef8dab0a52017a040c515003900e60408870803b007404f80390a76024201cc84f0072026c7d2409f8072026c15c4091803a213c01c80910137143c0828018812300bc1ff85f11ef60dfc1aa8390803b024401c801d1f7217ca00ec039013e026c19b802f06a2007204fc09f0a7a14ec048803906a23ee44d5409f8072026c19b809102d200bc04f83510196052424a8ef902ad052601782ed1c1200ca065ce410f0a312c4a289430fc21f8c4a586471e12152467f886b0a96180463d8c79038611ca04fc3370741)))) (q (q (ReplayFast.packedGroup 6 0x85c56c404180561424283804b00120d541a48819009a014c18b86370c620bfc26c8fcd0faa0102029c02b0a0e0024026804b028a1d9c6388053014e1ac2029c00901ee1b3c23c8d671f5501360048319063a0c0426c81451cd200141b78af480570024015807d009a0c6418e86310c6a130c0a287670ba60fa457a82db0c1901360258c5f00f20d54004834913fe01744fb87c90e5a1cdc02984e500fa00ac0eb80a102ea05c405e8041028a013457a813301ae0e6426b828115c9035e1cf85731fed01060208d58817b00246848c3b0739028600489f70906012c0ef84bd097e151c1eb84c3062e3fdc26640538096317c03c835500120d244ff805d13ee1f2439a86cb0222150c1ef807d02c601e4004895f07061a144f58053010a05c45a7405d80fa00240b1802b0a26017409781ed014206240f283170ece029e14082970f05028602e8513030a05e40c38ad115ba086c115810d083e0a043ea826315a501f61a4835518be0024566402b8692317c004802b042e2b32015c02b02f201f428984a9023a04bc0f6818880fb00ac0b8816d18be012c1a4807900120d544ff89f70a861f2439a86cb12be0e0c029402b86aa317c1a480090096198c0b1884100560f7c1368079003e19144ff89f7090604443e4872d0e6e12fc25e807d0a8e3fdc099804d008100ae015805d9d723faa015c513025e1f540f6802b0f4a1b9411f805c80fb2e042d38b7a80f30d240048355120d012e02580091b4a33a41118d9705b201e473e8203017a03640ea820303e101d6004821700ea221203ccda519d2365c111804b0012039c1db83be80eb0d0c44b404b815233a2022c44900e900fe00486ec807b002410b8884805b0f642c185b0805324142fe8900804f00244f7834b14a217b46ec8450802b0a8417a80a08027000c11c801300120cf2009c5cb0007349400c8003002619742ab81ab0286161c34782e50796123c2de8836802700640008d25091e0abc3038173002639ac16b86610079004e0098015164a0a1c5ff4015852a0a24578401398662c2c1478bfa8003349400980190002000e086807900fa38d400187f48003004c00c8d25001200042cf81ab0c6618d431685891f9a0c5c00a80290c5a18cc0048ccb005e005c5cb80271d863d442714027807e181c00f8009004d005669280130002167c31a8317001218b40d586331f9a00fc00c801f0a1e01a40be81531c0a3b0c30380268003002400980191a4a101c1fb83d3081600fc016806b005e370466684db076600041ce8ff90aae007c13782af0029000620583f707a63494016806b079600bc66684db0766087c0ca83cf05e20b540548e890b721a3c00082ac805f0e8c1cf82d905e100b6022802981be03741d14023805e2732009c59d002500565c8804b014d004e0a280150086117c0118255162a03c40094015828a00a400a83fd00d6143c004802d07e211fa016c45b0152136c5cb83a2802b010c0a280290a1e105c1f18ec3005a005406b862f0a61009e157802681af010c016848f0479029e0828c4080cf1ddc506404b8fce029c025846f086a2da450640018c0e054c1fb8e6d0926102c1af8631021214b432085471ffa101c74a80211c9a081410f80d700ce2e4407e82af020a1f9c0538001009730842d38c3e800311bc21a804b000104166158bcd188a2ddc192843513d503f608386ed056a3754758406780be007c1538107032631e2014c067008600846c44027804e17847fa4027985630dc5bb8c4104be10dc4f540218052008401385ae814f1784521406788be019c0218ccb18e61e6c6c480a5014e00a401080270b4a0aa418c839b01f2394a069c5e109fd033e02a8cbb041d00d602a80c9197600d2060c135026601346334035806a083a044cd6101820222046c6fd0819017e02f80090f15017e7c8805f011a0fe41a68f01066217b412586c30d260bb4259405f80be245a046c917011a017e177805e811b0bcc1fc824b0d860a840468387019d02362fd867706ce023437c86230f5e1daa067c0090d7d017e02f87e51421017e29d870080973a844ec401f801228240698a79009629bc51f846f1312007c49c8085019e14fc09388cd05da08241e780fd00be0f0424f870f150903f6176838301d23724126860481a70d0c4e940cf803e24e40258a6f0a7e26241c18a570c7a29e43be8695147e0bb423782af0c39012e07e8009019e299428381050fda35e42a78ecb0aee06c4025815f01a63b22082c009020a2822067c0091412033c082c44f0b7d033e00484ab0cc6007c42282fd1b720c5c0268c7701f2033c09983dd1e261f52067c6f11c961484114838f09ed007e00f89d30012282424385be803f007c0048a090b9e033a00fc01f01fb274c0049006803f29bc4c48009141229dc1778a210a060e1c00f8a570df204b43d787950915033e1a288cc819b032410940b5896202d201bc031006e2b3a065c5491d7e0c4a063c351132502de1a19012816b0b84388873f09f902be27584e710f901d603a8d5e815b134c20040ab89e22b1c47a40a1870e023204ec9b3068627aa03fc281052e2bda029c90712be3bb44f54025804a13e44fb84f51409013e31e8210800f282c4f58007140a0dec2fd82a100a60a841bd84231af23d0c02789f70c7a1504677867912f6189c37c85470ace) (q (ReplayFast.packedGroup 6 0x19c29f882900a628bc7dc88af14820824002405386fa14fc2a48c170ea21e9c09d832900a5019e29f80790e3101761be85fd102a1e9c3d487ad0dea1cbc3c4875700ba04ec0408067115e3ee451740678bfa20543d386f50e5e1eb43ab80810276065c033408186fa14fc2a484e70906020424d83690ad5019e16588a680bb193427680790cd100ee00480c713fd00b60168f01011100b644f88a3014e02840338089005a1524286889c805b17f432580a709ca0284033805d01121ef43dd8a590f4e1ea43d587ad0e5e1cec3af86950eae05dc028850d1136017c44e863d1b9e15ac2418499005a3efc01d8f4b05861dfc2d98235064e1a2a053ccc90111028604485ed0055017604481970112226c45080a11146029c2f0889f194e2264033846f09ce0172053c5dd0056017a050c08919162272044c8a500120d2c443402d8ca200b203fc031011101f600482ea807f00fc4ec407180e2030a03cc4ed02b501d603f8b0d04fe3042037c46f099501b6036806f139a0d24165887c80df0024758406d80122652033c00900da019c50f406d8bda004e6ec801280cf0d2c4ed405d8bf6032a012c0250a36146428088c10a2615244634051804a1464289851b118e234428088c100a21d3c6258419119d014601285190a26146c46388d10a02230427285491cfe22ba012c51b004a0136004870a804b144c28c851b004a146c2728643009a179433487851896014420c88ac80a3140428d88a8809b140428d84e50bca11bc29e86430cd23dec63d87870f1a1e3c2a385490e3a1a543ab8d950f8e1f140a08423087a0714163403d8072065c01e8051009a17b462f4051991600f2026c88310f221ec057805f10fa21dc23780cb0bf600ca020c53d066900e60268074805322bc7f38860800f001c004899d0052225c64789f705fa1ff4483854312be0e0c31e8c6704a620646dc81190b760944126835914161ccc32083570dde283437d82ed0bf6314c5ea897b053a07bc1c540078012257c4ef8007141900a60b4804d0012019c1a48028802b0bd41bd80151c7900a6004800312be001c2cc8c6713bd005631080148027000c0158013069200960048f11118d004e0018343001e000c015834910f9003e001802b0012003c037866f0cea322c0b1826d118618c4272851911760c6402f88b30216120c24d872d189623142f084d31d39003e1a48003805600240018013001e2812009c0091e21003e0158675001e146402f400f80560024001866f0cb218c4317801312ae0e0c1bd88ff001e276a009c02b0012000c0208013069e2652009c0090cde19644fc867509ca18c418c851902160d8c013400589de1524601400380a200a40048841008200ac05080050b0a000400980030d1e09c4012806d00ba0c54607803880bb00a402880a1000a002401588410b0a09c401280130d1e010402e8205007300241aa801f141a178401c405d800a0024009800115ea0f0419f802b05de00a4002800910821614138805c80db002403683190d4a1e8436783c1073501b6004830102be02940f9802e8097000c12880010b4210742c6400580a200a4004804b008200ac7a1816300da152400284ef042a01e41048673070a0c12002c06d00120094293807d021605b40bd831d000a2e841298d348143002417589ea80fb0d5400489f704920d8a036c00906aa27fa028c0290012012c020802b00de19bc33a81971a4a1a4c136862f0c6213940b1824d028a0c64004810b00a2063c4fe810b0012014431e818f13c627ec4aa80e915ea178447e83c10a3e07342e2402980960104004806d08d601f4037866f0cea065c692862d0c821394202859f014208141048dc707460e7c70082e9070a241401482be80fb0134020406d8082013433a84e51a4a065c037804b0082002403e80a1030205c40bd80a70012014405e846f13fa01b44cd40bd8012263c03689e2814f2b2c7ca8ad681430024050805104920d3c4c9405193c227d44f8805113d9028600480a1069e263c401899a814318f431f899080fb19d4337862d081605142cf406d89ea15243268d4d00da1cbc0b88e2280db205c6a6404b8056017c29e853f009601b428c867480db14f400489ea80970104332835300f2002410a898e8083012c0048041109e2232020c00900da225c015888f020e010438c853d111101b60cb804b80121edc015888f00be222c020804b112e349444680538c9a152424184e70c7a3b141b1879f0f2e25ec67881e101a21cf422482d301da12f2025c66500ea0024321801b0082222c015888f0ece012c34788910bc6395a025c0090056223c44584f3008218f402f816111190106004802b10ca0e0c1bd885505de221a015c009005601040258c5f112d012e020802b0096014c62f886080a7317c029405d98ce36e463b80f90181014e0298041005622ba029c0410056014c62f887080a7014c126834318be010401588850fa20c5c31a82ff060211ea029c08500a6012c004805d00da127c5488a8705020a5c65b8c7314f901b65458ed7153d017614982911522339c5404053810a012c14182e905260a4413c805300ba339c76b8aee80bb2d9422f8ac480a72bd40368b6680830d2c00480410096006c3b38145049a0bac31d802b10aa219416f8af48083199403a802b80561424020804d8012) (ReplayFast.packedGroup 6 0x7c2f087eb1275003e165866f0cb22bd41cc8ae500060d24011803d0056003c0548e19001605ba00ccfcb2001001e0c18bed000600241cc86bb015a0a3420440038032000c243802300ba001c00c80090006041c093801b120a235447d82ed1206129c7678e088037000c011805d000e00640048127009a017c00d8251049a041c033895312ba25444ab846f09e6203463d89590a920cf44aa40678c86017c31d83831b261a0c36680e90a460cf44f3404d8006010629080468007008c02e800706aa18ec00c8009009a000c2f2801b0bd20934432889105da17f430d87750f123904020885501d201f2020c4e50012085416684f88033008c0048067007a0064165899c80330024011804111ca18ec332803f00320ad412680e91279021e7dc803c8083008c043806d001201cc4ce8067007a048c4c884f3036e1fdc01f85e5011e17a415a80890082143c12b408f80460024039899d0bca021c0368067007a048c4c884f3036e1fdc324866900820ad2044c5e5004601b4033800900320ad42378041188619a415186411e5a3f2c06a40738046019c039402386a2008a043c0670b9e00f2011c02306860172011c0090686008c4af40398bc217ec3d487ab0ebe1a547ea8284804700241a18a0d00120d0c1a78897010e008c7dc805e80470c34004808700460bb4127837f068618fc3be86e7057a02244f58085120e282c1778038811318fc1bf87590ee602e44f54087868600241a78897045220641ea40838a3a3322040c65500da3ebc2b483230675008600b802080f719cc04787f1040a04f404d405d85960172001c00306960092028c00913be0d0c4d440499f723a7a01dc009013900e60048343051a277c7c9895e805b0d2c1a18f52805302dc01d4025807222bc014802d10e20dec4688049003e183c2f08c550ee21a54625807b14b222e40128fb080932344457802900a2137c45c88cf0fb60122028c87111a20bb401488af0fa209341288051117218f42a08083119d01461ae8051091a367a014c0090fb6233c46888970c9e021c43882ed01021dcc3d3861d0ed61094235809f070a151c08e8d911cfa22e414d886100520fbc31e83831cf10206468808710e20bb444b87db115e02243d586950c3a027c08e88b90c7a15043ac838310c227cc04040898eca193c46788d10ed610941c285471b220a6c6d384230a2236540444087912e193c3ed88cf11a20bf4043801f0bd221c462a877118961dac1c28d9106e632047c180ac811321842e388b8810f1c543ae87610eca1eac6f440498a8218f4016887100920bb41bd8e7900f636dc34a8f40810322bc25188b90a8218f43ed88cf11a221c41768081010721c4016804906f6314a040c2fd044606bc6df8c7707b605fc7478bfa80f302ac6c881e880ef26cc47a8085129901ce66485250079019e1a48169007201762f6800280b7193c13e40578b123e6a029c94d01a600fa023c2291c961bc416c84f6806b00d413c827f15a900d65698291175100365d7827f15bd00161be853f0a921934255855d000a11bc029805d0bfa17fc300805b0f6233c412c87810f2e055464984ef07121ce437986c90e42082c40f8047001a06941b081bb00e601e40e78481084614e2006c5490a7e0014237855d095619341be805300ba17fc300805b0f6233c40aa8c9309de0e243c086f30f2e1c84105881f0bfa1b24023805704b21ce40db8359001a073c21f81c9084600d404c80ed098202042408d7f0a7100362a4853f000a11bc2ae84ab0c9a0df4029805d0bfe180402d87b119e2055464984ef07121e0437987970e42082c40f85fd0d92011c02b82590e721acc0db83590106021404380cf001a019c03b8079095e02046bf8ae107fa2f7a040cbc307fa2b6a03cc4c1075a1a3203bc5490c0217f4326862905ee130404c81b30875019e24282f901e9015e1be81b706b2015c04281bb17c635fc5e3800d83d63344371800d01e60a941b54057887e2dd401a8ce71635011e0db83590956387c2ac80470ab611842328057037610fc1e280350132118c6738b1280af015c0338d7f17c217445ee4067978a17445e04057896a33445ee80eb0369011e1be81fd0402011c5cf805701da33440e4800d01e602140fb4047836e06e40dd807316fa011c5a6405b86fa0014237805d0c0217fc2ae84ab0c9a152429f805300ce387c03c82090416081c02d800b0ab62aac0fe8201070e2a5c0398a9480b711842328ab1155a01dc02d83ab085501e6255855d00ce001470f837d08de01742ff85fd0c9a152429f8053153608742308465156201e4556406786fa0014237805d0c0217fc2fe855d095619342a4853f00a62ad40338a9d01ca116422b8aaf156601e61d58e1d1fd9019e2ae82090416081c033845908ae2abc55983ab00ee114a033c47f1c32038406d8aa914fe2a3c02a8d610d3a031202ec53f0a921934255855d062625ec63f87ab0f5a1a543ab861d0ada017455c8ab508ba11fc070829514fd01760db8e1f0ab22adc234855b03fa2a5c0dc81bb1526011c54640538bf625ec0298e1f0e4a2ada029cab90c722ad2002c0050a9201740298197145217b46ec82c51156321c4f34053800a0df40338053182e1d4409d82b30f81019e0cb806719fe1eb43ab813b0566229a033c197070e0b144f0400586fa))) (q (ReplayFast.packedGroup 6 0xfc40284031c0a136c2a385ad1d82007c00b8a5880230c6420180b2801f000c1a58349000e0094002800100261bc4016800f059e0e6c00881951b72018c18c4011800a000c01a832506460042016c121043e024a007c003000a0d2c00080070692009400986f1001e1f64093805f0bba17a400f8027005715245348a49126200ac4c0402780be24d453a8027130a00ae2fe863d012d003e378800e8027001c0018005004600a4009806d0a921f64001834b069200941ce800f801e13a2009c00700060d2c1a486f10049001e2f68000800b0014003839f19160254664401195ee0a446034007800e0004001834b0692009468385990639002e1518e8a800f001409e80010bba000c1a58349004600f4008862f0c621904005803f0026197400f825f0bfa001c4d483730de2012442781af00be23d404b894c802f008c01f80390065004e0048ded02ce0804299401180060d24011803d000217741a58011002e2e24009803f05d21bc4024806d005602ac037803a8057008c001834b034a0d2401e81af192201441bc805f0871005e0118003069600041a4803d00222e244a680130152005c00dc5e90001005e5c4864f007e177400f84e104be17f42878c1318aa0e1c3ba877113521d7c62585b514b20dcc1eb85471e7d004e001834b00460d2401e8b89007e2534004839b0d9e08a410f81911b5e02ac77b8e9f0a461a3c00f401180060d24011803d000a00240b3800f87820b3a002c01701fe03dc00781010636000c1a48023007a054c0088005029e040c0098229043e064403683810952332402f8e9f011a058401440138b8a0e6c0018349004600f41a58f371b4a014447a838706ee2d5a002c0030692008c01e80010696002c002806d1b4a08a447a839b06ee1242008c0ff061500160018349004600f41a5800b005200fc028800511ea087c0e9400f81ee040c080800100060d240118319007a054c6948009001617a4331400b8cd63322003c45505ea0e1c195400180060d2c0048007050209e4139825f0642003c00080ad00ea30c402180b101be31cc1e08e3505e20b2c16d801f077200ac18c80128003001c140827300060c84007832504f200240058af5176a02c468a8007050209e4001832500162ed457a80090002333a005c0070502000c192825f04fe0d2c00482d9078202a471a839905e23e0405f80d901ce2b7456280110d4a06346a98cc900150046003827f05022b9c001834900462b3c01b81c100222b8c0ee80ee8023001c140827f163a2b9c001832515ba096c02c8349001237b407f8f831aee068c3bd814d099e078c2238070801f2fb40c18d5b17f9002e008801e800f001c14b806515ea003c5f280e3028e3014001800b015a0d2c1a4802305e20b6c3a2801b007a064433a8f7d055e0ee41b8401b800e0a5c0328af5001e2f9407182f105b61d14001800b015a0024367834b063218c41dc866f055d003e0038065001601d40018297015a2bd43ee834903c2006c06c8b6700621c1c0078d91041a06dc0dd8696801f000c1a4800700ca1f74005801b014a0a5c0568023001200f46c4816704ea003c01f401b840a00ba009cd8902cd002e003806515ea0a5c16c801b0cde004c0058e8b183d002e32c839917ca02a42ae85650016309a00dc007052e019457a839917ca032416c838500060d2c1a48009004a006c09383bf05e2328406c80e716ce307c6b0869f0d421b4c3958689184e00b4022893b037602145ec84770a5a110c60d404580060d241a58007070a0a5c0328af507322f94012801b024e00241df8ca105b20bc406c8b6701ce307c6b0869f0da61a2401686a10e561a740648aa305160a4402a804500620334237807e808b071c0e28085012e314c2248045040e11d2016c8e312fa022c32781c5009d006e011803f000e019457a82d9052e008c178800f806637c42fd8744800f00b4003800f1606000c1a583490036009403480090432065466683191b7202b43188635072e0b9c2e982af185500b6003800f1606000c1a5834900360094035802e800f000c1a48023007a003c581834b059601ac003801f004600fc001834b129a0bb460582f105b617f4615402b8a1e3cf41f583650b81001e0078b0300060d24011803d00d600ac1268007005d00ae0078b0300060d24011803d06960b2c01f804d05da2532007c003051a0a4c007802b009600b4026c0030696161c01d8f3d004600fc1a48025009a01b429e846f1f7200a4001834b004601b42a489bf011a120c040404d8a420b3447a8ce7129a01dc5448282809700ac001834b06920094149828d024e012c52e863d090e0242025c00306960d24015802500d201ac2f0801f03ca0c640ca802e805701cc00dc69305960512007c0030012003c03a832315a6006c337865900e60b2c0b1401b80060d2c1a48025001e01d41918ad315ea1f74086801b004200ac287804a80233eb41f580110ba900ae001832315a600241e081668037000c1a58023001200b42c383871e7a26a46f6870706e9003e57a810d00060d2c1a480230012003c012801b007e00b42c38f3d0eda00ec290806d08de2bf43f78011081d006e57a800907320efc004800306961f7457a800f0692009401082d9021a36e4650812519da2af400d85c11e7a1db429080a905e2002c6f885d68037) (q (ReplayFast.packedGroup 5 0xd24011803d00020d2c1658805000a08a4290800b0aa500160008005000e002e17182d70735001e0118003069200f4165803f069600cc2fd805f001200047ed82690486001c1b88051002a2532003c0050046000c1a4803d059600fc1a580330bf601b4327838507460ba415f846f007500160118003069200f4165803f069600cc2fd805f0c9e3a7c10f88f5200626a4002838501562f52002c0030696008c1a4803d059601b400289bf001200047ed83710c6e18c441b80bb05ca001c0058557016d002e25584e70a920874623400780020b9405d80030696008c1a4803d059626fc27281990322143c0148e1b0a921e640b2400580120004735826f0739000600180070696008c1a4803d0016020c01f8005070a00042ee8009046e003c036400b8046001c006806d0006002c645803f000a0e1400085dd0696003e01d846f00b600ca006c0070046000c1a4800b007a08a4285801c8017000c1a48023000e00f400280010012002c11485210ade104c36b400b80be008c003806d00060d2401e8005070a00041a58009059600a40468f43137e152403d40078002000c1a58349000e17b40124007800e002400d800500021774001834b05960084093801f199e00b4020805f004e00ac001834b000200141c2800700360b2c00f80090042333c016800b04be198c420855d001a10540078c670b2e0182007c003001200140038021199e000400d82cb0696007c12f802d0aba049c02f82510b26094c2ae86630e6607a42cb8aa1045900360048c230b2e319c17e81a71a51002e09382cb0bba13940238441004e08c41768246800f002400d8841000a0004001834b0692322c012801f0042143c2c2825f000e319c6dc82fd0b3616341f1805720320abc63b8c25182a30642968c291ce602d42b18be6800f0004002800306960d246458025000e006c00f825f024e0e142ee80090e46348c1578de11c9630342c582ed075e262a003c50f03fe07d435e840303410016001834b0692001c0128e39073e0e74007800306960d240038025000a00040118009043208a41128011001618dc318850f1dea14ac716869b033e02cc6ef801f1e3e165407d83e304be01e416882af065e2a94029400b80060d2c0038349004a08a41128219073a003c00085dd1dea002c1eb83eb07ce007c2ca84e104be194c03c82af154a1a442da400b80060d2c1a48007004a003c2878011073a00140008e0509b6003418b800306960d2401282290016028a006c00f000e0014001834b004600fc40285ad1d82007c12f85fd001a0c8c60940118046000c1a58007069200941ce800f000a00040cc81950022) (ReplayFast.packedGroup 1 0x2000c00282e30739000e001800100120062002c0030002002465b8fff1a11000e0018023000a0d2404340058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23998 : (runProg 6 (evenMask 217) (s23998,get4 s23998 0) p23998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h84 h94 h96 h100 h109 h114 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4300 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z5490 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1853 100),Z7567,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u63 Z2834 63)⟩,⟨⟨Z247,(R Z4795 u117 117),Z247,Z247⟩,⟨(R u28 (R u20 Z979 20) 28),Z6021,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2083,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4961,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z6815,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2270 100),Z3611⟩,⟨⟨(R u28 Z563 28),(R Z5283 u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1519 62),Z7051,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2518 57),Z3839⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z797,Z5579,Z797,Z797⟩,⟨(R u100 Z1870 100),Z7626,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z318 71),(R Z4822 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,Z6437,Z1032,Z1032⟩,(R (R Z2183 u110 110) u122 122),Z3359⟩,⟨⟨Z478,(R Z5010 u102 102),Z478,Z478⟩,⟨(R u28 Z1346 28),Z6880,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u100 Z2286 100),Z3677⟩,⟨⟨(R Z597 u92 92),Z5333,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7198,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2613,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4696 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R (R Z5748 u102 102) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z7842,Z1977,Z1977⟩,Z3018⟩,⟨⟨(R u7 Z335 7),Z4874,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z6725,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2215,Z3430⟩,⟨⟨Z503,(R (R Z5197 u86 86) u102 102),Z503,Z503⟩,⟨Z1393,Z6898,Z1393,Z1393⟩,(R u62 Z2365 62),Z3732⟩,⟨⟨Z663,Z5383,Z663,Z663⟩,⟨(R u65 Z1704 65),Z7273,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2649,(R Z4007 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4749,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5800,Z943,Z943⟩,(R u71 Z2018 71),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4934 u86 86) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z6776,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2240,Z3522⟩,⟨⟨Z541,(R (R Z5224 u86 86) u102 102),Z541,Z541⟩,⟨Z1459,Z6937,Z1459,Z1459⟩,Z2459,Z3789⟩,⟨⟨(R u7 Z713 7),(R Z5454 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z7383,Z1791,Z1791⟩,(R u20 Z2673 20),(R Z4189 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4332,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z5501,Z771,Z771⟩,⟨(R u100 Z1858 100),Z7582,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨Z269,(R Z4802 u102 102),Z269,Z269⟩,⟨(R u20 Z983 20),Z6049,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 (R u109 Z2115 109) 121),Z3321⟩,⟨⟨Z436,(R Z4968 u102 102),Z436,Z436⟩,⟨(R u121 Z1279 121),Z6837,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2274,Z3633⟩,⟨⟨Z573,(R Z5305 u86 86),Z573,Z573⟩,⟨(R u63 Z1569 63),Z7059,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 (R u114 Z2541 114) 121),Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4547 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z803 96),(R Z5712 u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1894,Z7631,Z1894,Z1894⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),(R Z4850 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1072 u86 86) u117 117),Z6521,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R (R Z2188 u110 110) u122 122),Z3384⟩,⟨⟨Z482,(R Z5017 u117 117),Z482,Z482⟩,⟨Z1358,Z6885,Z1358,Z1358⟩,(R u109 Z2332 109),Z3692⟩,⟨⟨(R Z625 u45 45),Z5338,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1666 1),Z7216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2625,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4716 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z5759,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z7851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z339 7),(R Z4894 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z6733,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2220,Z3456⟩,⟨⟨Z517,(R Z5203 u86 86),Z517,Z517⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6909,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,(R u63 Z2407 63),Z3755⟩,⟨⟨Z677,(R Z5399 u117 117),Z677,Z677⟩,⟨(R u100 Z1740 100),Z7288,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2656,Z4016⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4773 u86 86) u102 102),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z964 u84 84),(R Z5814 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2023 71),(R Z3092 u64 64)⟩,⟨⟨Z386,(R Z4941 u102 102),Z386,Z386⟩,⟨Z1182,Z6793,Z1182,Z1182⟩,Z2245,Z3534⟩,⟨⟨Z546,(R (R Z5231 u86 86) u117 117),Z546,Z546⟩,⟨(R Z1470 u61 61),Z6970,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2475 u64 64),Z3806⟩,⟨⟨(R u7 Z720 7),(R (R Z5460 u102 102) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1797 100),Z7433,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u114 (R u100 Z2695 100) 114),(R Z4216 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4356 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u32 32),(R Z5535 u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1862 100),Z7603,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4808,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u28 (R u20 Z987 20) 28),Z6093,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u121 Z2123 121),Z3328⟩,⟨⟨Z453,(R Z4975 u117 117),Z453,Z453⟩,⟨(R u28 Z1300 28),Z6858,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2278,Z3647⟩,⟨⟨Z579,Z5317,Z579,Z579⟩,⟨(R u96 Z1582 96),Z7069,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u114 Z2589 114),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4580 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z5718 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z7703,Z1925,Z1925⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),Z4859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z6653,Z1079,Z1079⟩,Z2194,Z3390⟩,⟨⟨Z487,Z5027,Z487,Z487⟩,⟨Z1384,Z6889,Z1384,Z1384⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3710⟩,⟨⟨(R u109 Z641 109),(R (R Z5370 u102 102) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1689 65),Z7229,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2634,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4734 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 Z899 114),Z5772,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u7 Z1995 7),(R u57 Z3032 57)⟩,⟨⟨(R u7 Z343 7),(R Z4901 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z6749,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2226,Z3471⟩,⟨⟨Z522,(R (R Z5211 u86 86) u102 102),Z522,Z522⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6918,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,(R u109 Z2429 109),Z3759⟩,⟨⟨(R Z699 u94 94),(R Z5409 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1753 100),Z7294,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2660,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4782 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R Z5847 u117 117) u120 120),Z969,Z969⟩,Z2045,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4948 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z6805,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,Z2252,Z3586⟩,⟨⟨(R u28 Z552 28),(R (R Z5261 u86 86) u102 102),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6990,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2485,Z3826⟩,⟨⟨(R u71 Z733 71),Z5468,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1845 100),Z7498,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4240 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z790 96),Z5549,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1866 100),Z7617,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4815 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z993 20),Z6305,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2157,Z3341⟩,⟨⟨Z469,(R Z5005 u102 102),Z469,Z469⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6872,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u100 Z2282 100),Z3663⟩,⟨⟨Z590,(R Z5323 u117 117),Z590,Z590⟩,⟨(R u96 Z1640 96),Z7081,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u118 (R u114 Z2599 114) 118),Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4612 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R Z5735 u102 102) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z7818,Z1937,Z1937⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1099 u54 54),Z6705,(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2207,Z3424⟩,⟨⟨Z491,Z5049,Z491,Z491⟩,⟨(R Z1389 u92 92),Z6894,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R u109 Z2347 109) u125 125),Z3718⟩,⟨⟨Z653,Z5377,Z653,Z653⟩,⟨(R u65 Z1698 65),Z7263,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2643,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4740 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z921 20),(R (R Z5783 u117 117) u120 120),(R u20 Z921 20),(R u20 Z921 20)⟩,(R u71 Z2010 71),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4926 u86 86) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z6760,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2236,Z3503⟩,⟨⟨Z529,(R Z5217 u86 86),Z529,Z529⟩,⟨Z1447,Z6926,Z1447,Z1447⟩,(R u109 Z2438 109),Z3763⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5415 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1779,Z7330,Z1779,Z1779⟩,Z2664,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z5866 u120 120),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R Z2055 u36 36),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4955 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z6811,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2261,Z3596⟩,⟨⟨(R u28 Z556 28),(R (R Z5273 u86 86) u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1507 62),Z7038,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2503 u110 110) u128 128),Z3830⟩,⟨⟨(R u71 Z742 71),Z5474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1849 100),Z7520,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2826,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4304 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z5491 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1854 100),Z7569,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u63 Z2836 63)⟩,⟨⟨Z265,(R Z4796 u120 120),Z265,Z265⟩,⟨(R u20 Z980 20),Z6029,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u57 Z2086 57),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4962 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z6816,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2271,Z3613⟩,⟨⟨Z564,(R (R Z5294 u86 86) u117 117),Z564,Z564⟩,⟨(R u62 Z1520 62),Z7054,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2521 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4408 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z800 96),(R Z5584 u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1871,Z7627,Z1871,Z1871⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z319 71),(R Z4823 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z6441,Z1044,Z1044⟩,(R (R Z2185 u110 110) u122 122),Z3375⟩,⟨⟨Z479,Z5012,Z479,Z479⟩,⟨(R u28 Z1347 28),Z6881,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2287,Z3689⟩,⟨⟨(R Z598 u92 92),Z5335,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z7200,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,Z2619,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4699 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R (R Z5750 u102 102) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z7844,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z336 7),Z4884,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z6726,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2216,Z3443⟩,⟨⟨Z506,(R Z5198 u86 86),Z506,Z506⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6899,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R u62 Z2367 62),Z3752⟩,⟨⟨Z664,(R Z5386 u117 117),Z664,Z664⟩,⟨Z1706,Z7275,Z1706,Z1706⟩,Z2651,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4768 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R Z5808 u120 120),Z956,Z956⟩,(R u71 Z2019 71),(R Z3069 u127 127)⟩,⟨⟨(R u71 Z368 71),(R Z4935 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z6777,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2241,Z3524⟩,⟨⟨Z543,(R Z5225 u86 86),Z543,Z543⟩,⟨Z1461,Z6940,Z1461,Z1461⟩,Z2461,Z3801⟩,⟨⟨(R u7 Z714 7),(R Z5455 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1793 100),Z7389,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u20 Z2675 20),(R Z4191 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4336,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z773,(R Z5504 u117 117),Z773,Z773⟩,⟨(R u100 Z1859 100),Z7586,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨Z270,Z4803,Z270,Z270⟩,⟨(R u28 (R u20 Z984 20) 28),Z6057,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u121 Z2117 121),Z3323⟩,⟨⟨Z440,Z4969,Z440,Z440⟩,⟨(R u121 Z1280 121),Z6838,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2275,Z3642⟩,⟨⟨Z574,(R (R Z5308 u86 86) u117 117),Z574,Z574⟩,⟨(R Z1574 u32 32),Z7062,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 (R u114 Z2542 114) 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4548 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z804 96),(R (R Z5713 u102 102) u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1897 u45 45),Z7632,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z324 71),(R Z4854 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1073 u86 86) u117 117),Z6581,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,Z2189,Z3385⟩,⟨⟨Z483,(R Z5018 u120 120),Z483,Z483⟩,⟨Z1367,Z6886,Z1367,Z1367⟩,(R u109 Z2334 109),Z3696⟩,⟨⟨(R u109 Z629 109),(R Z5363 u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1672 1),Z7224,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4721 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,Z5769,Z859,Z859⟩,(R u7 Z1990 7),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z340 7),(R Z4895 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z6743,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2222,Z3458⟩,⟨⟨Z518,(R (R Z5205 u86 86) u120 120),Z518,Z518⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6911,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R u63 Z2409 63),Z3756⟩,⟨⟨Z678,(R Z5400 u120 120),Z678,Z678⟩,⟨(R u114 (R u100 Z1741 100) 114),Z7291,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,Z2657,Z4024⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4774 u86 86),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z966 u84 84),(R Z5843 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2030,Z3105⟩,⟨⟨Z387,Z4942,Z387,Z387⟩,⟨(R u20 Z1189 20),Z6795,(R u20 Z1189 20),(R u20 Z1189 20)⟩,Z2246,Z3570⟩,⟨⟨Z547,(R (R Z5232 u86 86) u120 120),Z547,Z547⟩,⟨(R Z1472 u61 61),Z6973,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2477 u64 64),Z3809⟩,⟨⟨(R u7 Z722 7),(R Z5462 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1799 100),Z7484,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u100 Z2700 100),(R Z4220 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4360 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z784 u32 32),(R Z5540 u102 102),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1863 100),Z7604,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2884⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4809 u117 117),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6149,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u121 Z2125 121),Z3333⟩,⟨⟨Z456,(R Z4976 u120 120),Z456,Z456⟩,⟨Z1313,Z6864,Z1313,Z1313⟩,(R u100 Z2279 100),Z3649⟩,⟨⟨Z581,Z5318,Z581,Z581⟩,⟨(R u96 Z1584 96),Z7070,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u114 Z2590 114),Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4584,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z5723 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1926,Z7732,Z1926,Z1926⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),Z4861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z6661,Z1082,Z1082⟩,Z2196,Z3405⟩,⟨⟨Z488,(R Z5039 u120 120),Z488,Z488⟩,⟨Z1385,Z6890,Z1385,Z1385⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3713⟩,⟨⟨(R u109 Z644 109),(R Z5371 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1692 65),Z7233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2635,(R Z3984 u86 86)⟩⟩,⟨⟨⟨Z87,Z4735,Z87,Z87⟩,⟨(R u114 Z910 114),(R Z5779 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,(R u7 Z1996 7),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z344 7),(R Z4921 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z6751,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2228,Z3472⟩,⟨⟨Z523,(R Z5212 u86 86),Z523,Z523⟩,⟨(R u28 Z1410 28),Z6919,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u109 Z2431 109),Z3760⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5410,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z7295,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2661,(R Z4056 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5848 u117 117),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2050,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u1 Z401 1),(R Z4949 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),Z6806,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2254,Z3589⟩,⟨⟨Z553,(R (R Z5266 u86 86) u102 102),Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),Z7017,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2487,Z3827⟩,⟨⟨(R u71 Z736 71),(R Z5469 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1846 100),Z7499,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2741 u54 54) u61 61),(R Z4246 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z794 96),Z5552,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1867 100),Z7621,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4816,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z6329,Z1023,Z1023⟩,Z2159,Z3351⟩,⟨⟨Z472,(R Z5007 u102 102),Z472,Z472⟩,⟨(R (R Z1339 u94 94) u122 122),Z6875,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u100 Z2283 100),Z3670⟩,⟨⟨(R Z593 u92 92),(R Z5324 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7117,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u114 Z2602 114),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4667,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R Z5736 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u54 54),Z7821,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z332 71),Z4869,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1100 u54 54),Z6713,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2210,Z3425⟩,⟨⟨Z492,(R Z5054 u120 120),Z492,Z492⟩,⟨(R Z1390 u92 92),Z6895,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u62 Z2360 62),Z3719⟩,⟨⟨Z654,(R Z5378 u117 117),Z654,Z654⟩,⟨(R u65 Z1700 65),Z7264,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2645,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z922 20),(R Z5784 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u71 Z2012 71),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z364 71),(R Z4927 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z6761,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2237,Z3505⟩,⟨⟨Z535,(R (R Z5218 u86 86) u117 117),Z535,Z535⟩,⟨Z1449,Z6932,Z1449,Z1449⟩,(R Z2452 u127 127),Z3784⟩,⟨⟨Z705,Z5424,Z705,Z705⟩,⟨(R Z1787 u36 36),Z7342,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2665,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4790,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z976 20),(R (R Z5869 u117 117) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u100 Z2061 100),(R u63 Z3231 63)⟩,⟨⟨(R u65 Z421 65),Z4956,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z6812,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2264 u36 36),Z3606⟩,⟨⟨(R u28 Z558 28),(R (R Z5274 u86 86) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1509 62),Z7040,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2504 u110 110) u128 128),Z3831⟩,⟨⟨(R u71 Z745 71),Z5476,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1850 100),Z7521,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u63 Z2827 63),Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5492,Z758,Z758⟩,⟨(R u100 Z1855 100),Z7576,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2848⟩,⟨⟨Z267,Z4797,Z267,Z267⟩,⟨(R u28 (R u20 Z981 20) 28),Z6041,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u57 Z2099 57),Z3317⟩,⟨⟨(R u65 Z430 65),(R Z4963 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z6817,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2272,Z3620⟩,⟨⟨(R u28 Z565 28),(R Z5296 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1553,Z7055,Z1553,Z1553⟩,(R u57 Z2522 57),Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4412 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z801 96),(R Z5708 u102 102),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1874,Z7629,Z1874,Z1874⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),Z4824,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z6445,Z1046,Z1046⟩,(R Z2186 u122 122),Z3376⟩,⟨⟨Z480,Z5014,Z480,Z480⟩,⟨(R u28 Z1349 28),Z6883,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2288 100),Z3690⟩,⟨⟨Z599,(R Z5336 u117 117),Z599,Z599⟩,⟨Z1659,Z7202,Z1659,Z1659⟩,Z2620,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z5754,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z7848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R Z4886 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z6729,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2217,Z3446⟩,⟨⟨Z514,(R Z5199 u86 86),Z514,Z514⟩,⟨(R u28 Z1397 28),Z6900,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 Z2368 62),Z3753⟩,⟨⟨Z666,Z5388,Z666,Z666⟩,⟨Z1712,Z7278,Z1712,Z1712⟩,Z2652,Z4013⟩⟩,⟨⟨⟨Z141,(R Z4769 u86 86),Z141,Z141⟩,⟨Z958,Z5809,Z958,Z958⟩,(R u71 Z2021 71),Z3071⟩,⟨⟨(R u71 Z369 71),Z4937,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z6780,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2242,Z3527⟩,⟨⟨Z544,(R Z5228 u86 86),Z544,Z544⟩,⟨Z1464,Z6957,Z1464,Z1464⟩,Z2463,Z3803⟩,⟨⟨(R u7 Z716 7),(R Z5457 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1794 100),Z7421,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u20 Z2684 20),(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4344,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u32 32),(R Z5506 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1860 100),Z7587,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R Z294 u86 86),Z4804,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u28 (R u20 Z985 20) 28),Z6081,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u121 Z2119 121),Z3325⟩,⟨⟨Z447,Z4972,Z447,Z447⟩,⟨Z1288,Z6854,Z1288,Z1288⟩,(R u100 Z2276 100),Z3644⟩,⟨⟨Z576,(R (R Z5310 u86 86) u120 120),Z576,Z576⟩,⟨(R u96 Z1580 96),Z7067,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u121 Z2547 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4556,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z806,(R (R Z5714 u102 102) u120 120),Z806,Z806⟩,⟨(R u109 Z1908 109),Z7641,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4855 u102 102) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1074 u86 86) u117 117),Z6633,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,Z2190,Z3386⟩,⟨⟨Z485,Z5019,Z485,Z485⟩,⟨Z1378,Z6887,Z1378,Z1378⟩,(R u109 Z2336 109),Z3707⟩,⟨⟨(R u109 Z632 109),(R Z5366 u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1675 1),Z7225,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2632,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4723 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R Z5770 u117 117),Z864,Z864⟩,(R u7 Z1992 7),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z341 7),Z4896,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z6744,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2223,Z3469⟩,⟨⟨Z519,(R Z5206 u86 86),Z519,Z519⟩,⟨(R u28 Z1404 28),Z6912,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2423 u45 45),Z3757⟩,⟨⟨Z679,Z5401,Z679,Z679⟩,⟨(R u114 Z1746 114),Z7292,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2658,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4775 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R Z5844 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2032,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4945,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1195 20),Z6803,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2248,Z3575⟩,⟨⟨(R u28 Z549 28),(R Z5233 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1485,Z6980,Z1485,Z1485⟩,(R Z2478 u64 64),Z3823⟩,⟨⟨(R u7 Z723 7),Z5464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z7490,Z1805,Z1805⟩,(R u114 (R u100 Z2706 100) 114),(R Z4235 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4361,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z785,Z5542,Z785,Z785⟩,⟨(R u100 Z1864 100),Z7611,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2888⟩,⟨⟨(R u7 Z304 7),(R Z4810 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z989 20),Z6213,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 (R u109 Z2126 109) 121),Z3335⟩,⟨⟨Z459,Z4977,Z459,Z459⟩,⟨Z1322,Z6868,Z1322,Z1322⟩,Z2280,Z3651⟩,⟨⟨Z583,Z5320,Z583,Z583⟩,⟨(R u96 Z1585 96),Z7073,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u118 (R u114 Z2593 114) 118),Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R Z5733 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,Z7798,Z1928,Z1928⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),Z4863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z6677,Z1088,Z1088⟩,Z2198,Z3413⟩,⟨⟨Z489,Z5040,Z489,Z489⟩,⟨Z1387,Z6892,Z1387,Z1387⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3715⟩,⟨⟨Z646,Z5373,Z646,Z646⟩,⟨(R u65 Z1694 65),Z7246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2638,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4736,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5780 u120 120),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,(R u7 Z1997 7),(R u57 Z3034 57)⟩,⟨⟨(R u71 Z361 71),(R Z4922 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z6753,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2232,Z3500⟩,⟨⟨Z525,(R Z5213 u86 86),Z525,Z525⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6920,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,Z2432,Z3761⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5412 u117 117) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u114 Z1758 114),Z7298,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2662,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4785,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z973 20),(R Z5850 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2052 u36 36),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z410,Z4950,Z410,Z410⟩,⟨(R u57 Z1248 57),Z6807,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2255,Z3591⟩,⟨⟨(R u28 Z554 28),(R Z5268 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7028,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2489,Z3828⟩,⟨⟨(R u71 Z739 71),(R Z5470 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1847 100),Z7500,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2743 u54 54) u61 61),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,Z5557,Z795,Z795⟩,⟨(R u100 Z1868 100),Z7622,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4817,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,Z6337,Z1027,Z1027⟩,Z2162,Z3353⟩,⟨⟨Z476,(R (R Z5008 u102 102) u117 117),Z476,Z476⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6876,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2284,Z3672⟩,⟨⟨(R Z595 u92 92),Z5325,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z7158,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,(R u118 (R u114 Z2605 114) 118),Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R (R Z5744 u102 102) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1948 u54 54),Z7822,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z4872 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1102 u54 54),Z6718,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2212,Z3427⟩,⟨⟨Z493,(R Z5193 u86 86),Z493,Z493⟩,⟨(R Z1391 u92 92),Z6896,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u62 Z2362 62),Z3722⟩,⟨⟨Z655,(R Z5379 u120 120),Z655,Z655⟩,⟨(R u65 Z1701 65),Z7266,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2646,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z924 20),(R Z5786 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,(R u71 Z2013 71),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z365 71),(R Z4932 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z6762,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2238,Z3509⟩,⟨⟨Z538,(R (R Z5219 u86 86) u120 120),Z538,Z538⟩,⟨Z1455,Z6933,Z1455,Z1455⟩,Z2454,Z3786⟩,⟨⟨(R u7 Z707 7),(R Z5428 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),Z7378,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2666,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4792,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z977 20),Z5977,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u100 Z2074 100),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4957,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z6813,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2267 u36 36),Z3609⟩,⟨⟨(R u28 Z560 28),(R Z5275 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1510 62),Z7048,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2505 u128 128),Z3833⟩,⟨⟨(R u71 Z746 71),(R Z5478 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1851 100),Z7537,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u63 Z2830 63),Z4295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4316,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z762,(R Z5500 u120 120),Z762,Z762⟩,⟨(R u100 Z1857 100),Z7579,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨Z268,Z4799,Z268,Z268⟩,⟨(R u20 Z982 20),Z6045,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u121 Z2112 121),Z3319⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z6827,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2273 100),Z3632⟩,⟨⟨(R u28 Z566 28),(R (R Z5304 u86 86) u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u63 Z1566 63),Z7056,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 (R u114 Z2535 114) 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4416,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R Z5710 u102 102),Z802,Z802⟩,⟨(R Z1893 u45 45),Z7630,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z321 71),(R Z4849 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u86 86),Z6489,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R Z2187 u110 110) u122 122),Z3382⟩,⟨⟨Z481,Z5016,Z481,Z481⟩,⟨Z1355,Z6884,Z1355,Z1355⟩,Z2291,Z3691⟩,⟨⟨(R Z621 u45 45),(R Z5337 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1663 1),Z7206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4712 u117 117) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z5758 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),Z7850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z338 7),Z4887,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z6731,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2219,Z3447⟩,⟨⟨Z515,(R Z5201 u86 86),Z515,Z515⟩,⟨(R u28 Z1398 28),Z6905,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2401,Z3754⟩,⟨⟨Z667,Z5398,Z667,Z667⟩,⟨(R (R Z1735 u36 36) u50 50),Z7284,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2655,Z4015⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4770 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,(R Z5812 u117 117),Z961,Z961⟩,(R u71 Z2022 71),(R u28 Z3081 28)⟩,⟨⟨(R u71 Z370 71),Z4938,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z6791,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2243,Z3531⟩,⟨⟨Z545,(R Z5230 u86 86),Z545,Z545⟩,⟨(R Z1469 u61 61),Z6969,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2472,Z3805⟩,⟨⟨(R u7 Z719 7),(R Z5459 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1796 100),Z7422,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u114 Z2694 114),(R Z4200 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,(R Z5532 u102 102),Z780,Z780⟩,⟨(R u100 Z1861 100),Z7602,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4806,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u20 Z986 20),Z6089,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 (R u109 Z2121 109) 121),Z3326⟩,⟨⟨Z452,Z4974,Z452,Z452⟩,⟨(R u28 Z1291 28),Z6857,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u100 Z2277 100),Z3645⟩,⟨⟨Z577,(R Z5316 u102 102),Z577,Z577⟩,⟨(R u96 Z1581 96),Z7068,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u121 Z2548 121),Z3863⟩⟩,⟨⟨⟨Z35,(R Z4576 u117 117),Z35,Z35⟩,⟨Z811,(R Z5715 u102 102),Z811,Z811⟩,⟨(R (R Z1920 u102 102) u117 117),Z7684,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),(R Z4857 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z6641,Z1077,Z1077⟩,Z2191,Z3388⟩,⟨⟨Z486,Z5022,Z486,Z486⟩,⟨Z1381,Z6888,Z1381,Z1381⟩,(R u109 Z2339 109),Z3708⟩,⟨⟨(R u109 Z635 109),(R (R Z5369 u102 102) u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1677 1),Z7226,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2633,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4724 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z875 20),(R Z5771 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u7 Z1993 7),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z342 7),(R Z4899 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z6746,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2224,Z3470⟩,⟨⟨Z520,(R Z5208 u86 86),Z520,Z520⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6913,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,(R u109 Z2428 109),Z3758⟩,⟨⟨Z680,(R Z5408 u117 117),Z680,Z680⟩,⟨(R u114 (R u100 Z1752 100) 114),Z7293,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,Z2659,(R Z4040 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4777 u86 86),Z194,Z194⟩,⟨(R Z968 u84 84),Z5845,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2044,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,Z6804,Z1198,Z1198⟩,Z2249,Z3581⟩,⟨⟨Z551,(R (R Z5258 u86 86) u102 102),Z551,Z551⟩,⟨Z1487,Z6981,Z1487,Z1487⟩,(R Z2480 u64 64),Z3825⟩,⟨⟨(R u7 Z725 7),Z5466,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1817,Z7492,Z1817,Z1817⟩,Z2735,(R Z4236 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4363,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z787 96),Z5544,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1865 100),Z7612,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2897⟩,⟨⟨(R u7 Z306 7),Z4811,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6273,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R u121 (R u109 Z2128 109) 121),Z3337⟩,⟨⟨Z461,(R Z5002 u102 102),Z461,Z461⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6869,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2281,Z3661⟩,⟨⟨Z585,Z5322,Z585,Z585⟩,⟨(R Z1605 u127 127),Z7076,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u118 (R u114 Z2598 114) 118),Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4608 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),(R (R Z5734 u102 102) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1931,Z7817,Z1931,Z1931⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z330 71),(R Z4865 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1098 u54 54),Z6685,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2200,Z3422⟩,⟨⟨Z490,(R Z5048 u120 120),Z490,Z490⟩,⟨(R Z1388 u92 92),Z6893,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3716⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,⟨(R u65 Z1695 65),Z7262,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2640,Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5781,Z917,Z917⟩,(R u71 Z2007 71),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),(R Z4923 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z6759,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2233,Z3501⟩,⟨⟨Z526,(R Z5215 u86 86),Z526,Z526⟩,⟨(R (R u28 Z1417 28) u32 32),Z6923,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,Z2434,Z3762⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5413 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,Z7301,Z1765,Z1765⟩,Z2663,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4788 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z974 20),(R Z5864 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2053 u36 36),(R u62 Z3193 62)⟩,⟨⟨(R u65 Z415 65),Z4952,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),Z6809,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2258,Z3594⟩,⟨⟨Z555,(R Z5270 u86 86),Z555,Z555⟩,⟨(R (R Z1498 u94 94) u125 125),Z7036,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2501 u110 110) u128 128),Z3829⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1848 100),Z7510,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2825,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4403,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z796 96),Z5570,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1869 100),Z7625,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4821,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1028,Z6357,Z1028,Z1028⟩,Z2171,Z3355⟩,⟨⟨Z477,(R (R Z5009 u102 102) u120 120),Z477,Z477⟩,⟨Z1341,Z6879,Z1341,Z1341⟩,(R u100 Z2285 100),Z3675⟩,⟨⟨(R Z596 u92 92),(R Z5329 u102 102),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z7183,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,(R (R u114 Z2610 114) u122 122),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4695 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z5745 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1950 u54 54),Z7826,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z334,(R Z4873 u120 120),Z334,Z334⟩,⟨Z1129,Z6723,Z1129,Z1129⟩,Z2213,Z3428⟩,⟨⟨Z500,(R Z5194 u86 86),Z500,Z500⟩,⟨(R Z1392 u92 92),Z6897,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u62 Z2364 62),Z3729⟩,⟨⟨Z657,Z5380,Z657,Z657⟩,⟨(R u65 Z1703 65),Z7267,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2648,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4747 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),(R Z5799 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u71 Z2016 71),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4933 u86 86) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z6763,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2239,Z3519⟩,⟨⟨Z540,(R Z5220 u86 86),Z540,Z540⟩,⟨Z1458,Z6934,Z1458,Z1458⟩,Z2455,Z3787⟩,⟨⟨(R u7 Z710 7),Z5429,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u36 36),Z7380,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2671,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4794,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6017,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R (R Z2080 u102 102) u120 120),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4959,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z6814,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2269,Z3610⟩,⟨⟨(R u28 Z562 28),(R Z5278 u86 86),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1518 62),Z7049,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2506 u110 110) u128 128),Z3835⟩,⟨⟨(R u71 Z748 71),Z5479,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1852 100),Z7566,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u63 Z2833 63),(R Z4298 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23998 ok23998)
