import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s29163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959404) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 9150503894947532996662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 7231817308207136849932) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 221195) (lf 1080989264223535204) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1080989262411497530) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 7969714100451206758426) (lf 118761551708308) (lf 118761551708308)) (lf 3211535)) (node (node (lf 1812127763) (lf 1080989262411497500) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150639015030982262860) (lf 34638576050203) (lf 34638576050203)) (lf 12913153249393756454942) (lf 3547567)) (node (node (lf 1302559) (lf 1144014369366392876) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 936825696562053132) (lf 56630151028807) (lf 56630151028807)) (lf 16644964580) (lf 3408241))) (node (node (node (lf 1597573) (lf 1080963975456096310) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 9371927874227233570870) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434569) (lf 7453250294686092181516) (lf 62127843434569) (lf 62127843434569)) (lf 17114800375)) (node (node (lf 112159850864778) (lf 1144050654123114616) (lf 112159850864778) (lf 112159850864778)) (node (lf 11215841098488869093392) (lf 1144026463994478664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966907031) (lf 7674701306558673305632) (lf 14966907031) (lf 14966907031)) (lf 3473693)) (node (node (lf 14295408787) (lf 7822239234749645635624) (lf 14295408787) (lf 14295408787)) (node (lf 17114325151) (lf 8855491114249139077204) (lf 17114325151) (lf 17114325151)) (lf 140202699612319) (lf 3490125)) (node (node (lf 12819095707) (lf 139646433034284) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 7305577260705321746440) (lf 48933703852041) (lf 48933703852041)) (lf 130857656139946) (lf 3187075))) (node (node (node (lf 1409392645) (lf 119856096297032) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 9150639002936354357302) (lf 11342749833) (lf 11342749833)) (node (lf 132506252353681) (lf 6051252713483388846100) (lf 132506252353681) (lf 132506252353681)) (lf 69826438225983)) (node (node (lf 1433739) (lf 954863182198259740) (lf 1433739) (lf 1433739)) (node (lf 3959840803) (lf 1053965465221333064) (lf 3959840803) (lf 3959840803)) (node (lf 1549304248486494280) (lf 7969786166841337839658) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3162411)) (node (node (lf 14563860629) (lf 1144006672785145896) (lf 14563860629) (lf 14563860629)) (node (lf 13624729795) (lf 9150639022727563657306) (lf 13624729795) (lf 13624729795)) (lf 123709958062288) (lf 3440987)) (node (node (lf 15100813457) (lf 1144039658134208556) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 8781388844198808289288) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090831) (lf 9060286475))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1053954470104891450) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 6272631657866327261206) (lf 1794259) (lf 1794259)) (lf 3195139)) (node (node (lf 3288604689) (lf 128649974579228) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 1144046255204073544) (lf 105015642841239) (lf 105015642841239)) (lf 12765696389844703002650) (lf 3473717)) (node (node (lf 50031738740763) (lf 9150611973642008690728) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 9372063005305799114848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 195719848542276) (lf 3457381)) (node (node (lf 3020234789) (lf 918834384642572342) (lf 3020234789) (lf 3020234789)) (node (lf 1495239061920055308) (lf 7453151215494289850380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1657386792661942320) (lf 92368305455144)))) (node (node (node (node (lf 548869) (lf 100064618414134) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 8412670160794827784246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 8781343810401557757964) (lf 14027448523) (lf 14027448523)) (lf 2023603)) (node (node (lf 1269899) (lf 136347495743495) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 139646433280058) (lf 12819243183) (lf 12819243183)) (node (lf 14967054547) (lf 7969732114849716273178) (lf 14967054547) (lf 14967054547)) (lf 3326223)) (node (node (lf 14161191059) (lf 1117021358502264860) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 9150566961834990714964) (lf 1564735) (lf 1564735)) (lf 123710025195727) (lf 3211591)) (node (node (lf 6375612447) (lf 123151745237036) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 5460866824533992112136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1925227) (lf 3506545))) (node (node (node (lf 1597575) (lf 9328721978) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 8855446061760190873654) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 7231979437793722482700) (lf 62128917192781) (lf 62128917192781)) (lf 17114783927)) (node (node (lf 647185) (lf 92363808899100) (lf 647185) (lf 647185)) (node (lf 11879702697) (lf 1053958868151468104) (lf 11879702697) (lf 11879702697)) (node (lf 999917878626533526) (lf 7305658340891777351716) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211553)) (node (node (lf 10256632915856606773254) (lf 8633895973994342301736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (lf 1843297) (lf 3342673)) (node (node (lf 14966841503) (lf 1117004865827602476) (lf 14966841503) (lf 14966841503)) (node (lf 50032947060803) (lf 6125012661583527231496) (lf 50032947060803) (lf 50032947060803)) (lf 1957999) (lf 3416479))) (node (node (node (lf 10000343173) (lf 9060532296) (lf 10000343173) (lf 10000343173)) (node (lf 32438613270563) (lf 9372062982216054931510) (lf 32438613270563) (lf 32438613270563)) (node (lf 8855446076609906966672) (lf 7674566191972782178324) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 14093884496544365527102)) (node (node (lf 1695879) (lf 1053942375476805660) (lf 1695879) (lf 1695879)) (node (lf 100067571941522) (lf 125351171489864) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885013) (lf 7674728333653995716650) (lf 16711885013) (lf 16711885013)) (lf 3375405)) (node (node (lf 10805747849) (lf 8634031081983163662376) (lf 10805747849) (lf 10805747849)) (node (lf 15235375299) (lf 1026943867188707424) (lf 15235375299) (lf 15235375299)) (lf 123709555343520) (lf 3162463)) (node (node (lf 11208532131) (lf 1117024657037197356) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 8191147077034557440008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485263) (lf 9328721948))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 1117009263874179130) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 7453250300183650320406) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 10805715085) (lf 1117004865827602460) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 9150539935839179931724) (lf 135802505322647) (lf 135802505322647)) (lf 122610245066907) (lf 3178809)) (node (node (lf 981871590588432522) (lf 9150638995239772962856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 9150639028225121796196) (lf 125908377182403) (lf 125908377182403)) (lf 195719848296484) (lf 3408231)) (node (node (lf 88255274378863047984037892) (lf 1026920777310076982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362968260804) (lf 8781316788803793485836) (lf 114362968260804) (lf 114362968260804)) (lf 132507191877809) (lf 1080956277062172683)))) (node (node (node (node (lf 286739) (lf 954863185889493046) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 9150539923744552026166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893198023) (lf 7305631306099873546252) (lf 13893198023) (lf 13893198023)) (lf 135255098540210)) (node (node (lf 24740957921293) (lf 1117021358502264843) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 1144046255204073530) (lf 16040452267) (lf 16040452267)) (node (lf 14967054487) (lf 7305676349792728727578) (lf 14967054487) (lf 14967054487)) (lf 3277079)) (node (node (lf 12013756563) (lf 92363808931880) (lf 12013756563) (lf 12013756563)) (node (lf 11732412989545260630046) (lf 8634085149367948017748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 17114603743) (lf 3342663)) (node (node (lf 4228112407) (lf 116553870278700) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 6272523563778688778248) (lf 48933166964805) (lf 48933166964805)) (lf 13355992209000575549482) (lf 3473779))) (node (node (node (lf 1335443) (lf 128652189450298) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 8634103147273783115830) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901283135817486237712) (lf 6124994653782087483412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 206716307161176)) (node (node (lf 647215) (lf 4832198684) (lf 647215) (lf 647215)) (node (lf 16174686377) (lf 1008926169741606984) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568218308758) (lf 7674638258362913259556) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195173)) (node (node (lf 1237139) (lf 1116985074618155048) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 9150593986731289870426) (lf 1597507) (lf 1597507)) (lf 53332287299617) (lf 3473749)) (node (node (lf 1297054836638056464) (lf 1144030862041055276) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99740291179273090748661770) (lf 7453178234893030866952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856929839) (lf 3539325))) (node (node (node (lf 11074117765) (lf 139647037456456) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 123151745351738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 7674593213570546450452) (lf 6107603027) (lf 6107603027)) (lf 140204310257855)) (node (node (lf 7600842271574581133446) (lf 4832313372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228309031) (lf 1144039658134208584) (lf 4228309031) (lf 4228309031)) (node (lf 2040025) (lf 7969930293024530235454) (lf 2040025) (lf 2040025)) (lf 3178801)) (node (node (lf 118757994446996) (lf 981877084589342760) (lf 118757994446996) (lf 118757994446996)) (node (lf 55530505150531) (lf 1080987063388258400) (lf 55530505150531) (lf 55530505150531)) (lf 7181492323) (lf 3342687)) (node (node (lf 11476983971) (lf 954863182198292534) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 5903624713299868942348) (lf 1679437) (lf 1679437)) (lf 1080995317913600174) (lf 123154631229468))) (node (node (node (lf 79791760605864921497911300) (lf 1117015860944044039) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1117012562409111610) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 7969786155846221561878) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3514795)) (node (node (lf 11879456905) (lf 1008926169741606940) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220161174) (lf 1008918473562914892) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122060489179290) (lf 3440955)) (node (node (lf 18143888236565) (lf 918834384642424876) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1144042956669141094) (lf 125908377182341) (lf 125908377182341)) (lf 125909249589412) (lf 3391851)) (node (node (lf 125355601207458) (lf 1116992771199664182) (lf 125355601207458) (lf 125355601207458)) (node (lf 114362968211596) (lf 6272568601973985820684) (lf 114362968211596) (lf 114362968211596)) (lf 974947) (lf 100064886702124)))) (node (node (node (node (lf 1106053) (lf 1008906381418037302) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 981884781170737206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 7674584201973245181964) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 81000833945388945089052676) (lf 1117024657037197323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1026932871938015304) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 7305766421785276301338) (lf 14967005383) (lf 14967005383)) (lf 3277083)) (node (node (lf 46731190509587) (lf 1144006672784916520) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819292335) (lf 9150611997831264501844) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 3244363)) (node (node (lf 10805829783) (lf 6845693996) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964745) (lf 6051198663690790535176) (lf 48933166964745) (lf 48933166964745)) (lf 131407411962027) (lf 3424633))) (node (node (node (lf 1089541) (lf 116553870278663) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 1080963973644075062) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 7231817312605183361044) (lf 132506252353743) (lf 132506252353743)) (lf 1007707)) (node (node (lf 1302673) (lf 139646432804892) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1080983764853276744) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 6494019617145101828134) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 12282159251) (lf 1026913080728682536) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 9371972930014716657754) (lf 13356277955) (lf 13356277955)) (lf 1585320401054597152) (lf 3277145)) (node (node (lf 15100813471) (lf 1080987063388209196) (lf 15100813471) (lf 15100813471)) (node (lf 120410416455883) (lf 6493992579054663139336) (lf 120410416455883) (lf 120410416455883)) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 136347495497786) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1745107) (lf 7674755343157132083220) (lf 1745107) (lf 1745107)) (lf 140204243140798)) (node (node (lf 3288473613) (lf 116553870278684) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 139646433280072) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8781587036667273412678) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 1269787) (lf 8412724196293774934056) (lf 1269787) (lf 1269787)) (node (lf 42336097181701) (lf 9150639026026098540640) (lf 42336097181701) (lf 42336097181701)) (lf 15772442819) (lf 3514795)) (node (node (lf 15235113123) (lf 1053942375476838454) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 6493920523659648335884) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 136348770959388))) (node (node (node (lf 11342585993) (lf 1144037459715145824) (lf 11342585993) (lf 11342585993)) (node (lf 3154468903) (lf 1080987063388209210) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 7010483408616565243930) (lf 119311307530389) (lf 119311307530389)) (lf 3293449)) (node (node (lf 14027202705) (lf 1053965465221333020) (lf 14027202705) (lf 14027202705)) (node (lf 991287) (lf 9150611993433217990732) (lf 991287) (lf 991287)) (lf 69825498701915) (lf 3244351)) (node (node (lf 1279039888305635348) (lf 1026920777309929516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276495052932) (lf 9150666053121420951658) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712081637) (lf 3285391)) (node (node (lf 1368103) (lf 8265060179407863906358) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 6125012663782550487052) (lf 6376005711) (lf 6376005711)) (lf 1007699) (lf 123154631229484))))) (node (node (node (node (node (lf 90117) (lf 100059450884107) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 9371864823832450269238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (lf 13651140118577370775602)) (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1117018059967332410) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 6272631660065350516762) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244303)) (node (node (lf 10134659219) (lf 1117018059967332380) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 9150666036628746534988) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12913288357932668928030) (lf 3178821)) (node (node (lf 2214846491) (lf 4832313388) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 693636814241742870) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16107995304) (lf 3441009))) (node (node (node (lf 1138823) (lf 1116992772206690358) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 8412724203990356328502) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 7969759128750899150860) (lf 62128917192783) (lf 62128917192783)) (lf 2040055)) (node (node (lf 112159649513604) (lf 92361929850908) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124826914795126824) (lf 981901273039798344) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577716375) (lf 7969849211738563002400) (lf 16577716375) (lf 16577716375)) (lf 3490077)) (node (node (lf 14295408773) (lf 8043600163634562908200) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833775) (lf 9150639019429028773972) (lf 140200551833775) (lf 140200551833775)) (lf 17114587343) (lf 3178833)) (node (node (lf 14966579355) (lf 954875276826345516) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039078920) (lf 7674512142180183867400) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 130857655943338) (lf 3219847))) (node (node (node (lf 2483134469) (lf 123151745351691) (lf 2483134469) (lf 2483134469)) (node (lf 11879653513) (lf 9371999931821271629878) (lf 11879653513) (lf 11879653513)) (node (lf 1080987069898670284) (lf 7010483405318030360596) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 14093884496544902529118)) (node (node (lf 1695883) (lf 981884780365135900) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 1080987063388209224) (lf 3959840787) (lf 3959840787)) (node (lf 1549304248956297288) (lf 8781442906086034505770) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195179)) (node (node (lf 10805764233) (lf 9150503887250951602216) (lf 10805764233) (lf 10805764233)) (node (lf 14161600707) (lf 9371999951612480929882) (lf 14161600707) (lf 14161600707)) (lf 123709958062240) (lf 3473755)) (node (node (lf 2617548835) (lf 136347495743532) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 6272640657369000624136) (lf 129207314800843) (lf 129207314800843)) (lf 132507192090799) (lf 92368036757532))) (node (node (node (lf 1122439) (lf 1117009263874179083) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1117004865827602490) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 6493992586751244533782) (lf 1728707) (lf 1728707)) (lf 3227907)) (node (node (lf 5436088337) (lf 131948912115740) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1144050653250650184) (lf 100617327796375) (lf 100617327796375)) (lf 12765696389844702937114) (lf 3506485)) (node (node (lf 85231410240267290920763402) (lf 9371972902526925963304) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 1080989262411513956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 195719848542244) (lf 3506533)) (node (node (lf 6778331173) (lf 954863182198407222) (lf 6778331173) (lf 6778331173)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (lf 202317723467824) (lf 954855489039663144)))) (node (node (node (node (lf 155659) (lf 100064886849590) (lf 155659) (lf 155659)) (node (lf 96218610196643) (lf 954863183406465078) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027448519) (lf 6051252709085342334988) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 1400971) (lf 136348502524006) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1117021358502264890) (lf 16040468655) (lf 16040468655)) (node (lf 14564352199) (lf 7453232287984164061210) (lf 14564352199) (lf 14564352199)) (lf 3162391)) (node (node (lf 10403111059) (lf 1117024657037197340) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 9371927890719907987540) (lf 69823216705591) (lf 69823216705591)) (lf 140202833862875) (lf 3227975)) (node (node (lf 2080595991) (lf 136347495383084) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 5682227753418909384712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 61030076604459) (lf 3359091))) (node (node (node (lf 1204363) (lf 123154631229498) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 9150593966940080570422) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 7674728317161321299980) (lf 62128917192777) (lf 62128917192777)) (lf 2023607)) (node (node (lf 385035) (lf 1008898681950502940) (lf 385035) (lf 385035)) (node (lf 132503030849705) (lf 1080980466318344264) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568621060246) (lf 7674611236765148987428) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3244321)) (node (node (lf 1252017190627065862) (lf 8855256902879259574312) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819243169) (lf 9372062998708729348180) (lf 12819243169) (lf 12819243169)) (lf 53332690018385) (lf 3375445)) (node (node (lf 1318945) (lf 1144026463994478636) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 6272586614173472079880) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929895) (lf 3441021))) (node (node (node (lf 11074084997) (lf 128652189450312) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 112155286896698) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670224) (lf 6272631656766815633428) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 115457101795695841518534718)) (node (node (lf 1433759) (lf 1080963973643681820) (lf 1433759) (lf 1433759)) (node (lf 303125) (lf 1053967664244621384) (lf 303125) (lf 303125)) (node (lf 1777877) (lf 8781532978078582079530) (lf 1777877) (lf 1777877)) (lf 3440941)) (node (node (lf 14563942537) (lf 9150539916047970631720) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 3211615)) (node (node (lf 11476967587) (lf 1144050653250650156) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 8781587002582412951560) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140203773485231) (lf 119856096296988))) (node (node (node (lf 1122313) (lf 1117012562409111563) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1144030862041055290) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 7674611229068567592982) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 11879456909) (lf 1008922871206674460) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 9371900864724097204300) (lf 135801968320663) (lf 135801968320663)) (lf 122610245001371) (lf 3309881)) (node (node (lf 119857371897994) (lf 9150666016837537234984) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377247941) (lf 9150666049822886068324) (lf 125908377247941) (lf 125908377247941)) (lf 15369789637) (lf 3424615)) (node (node (lf 125905424130211) (lf 100062403821622) (lf 125905424130211) (lf 125905424130211)) (node (lf 936861435992506508) (lf 5682272791614206427148) (lf 936861435992506508) (lf 936861435992506508)) (lf 16174948529) (lf 1116985075625295912)))) (node (node (node (node (lf 548883) (lf 981884783385329718) (lf 548883) (lf 548883)) (node (lf 783718705347707014) (lf 9371900852629469298742) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14966972619) (lf 7674566187574735667212) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 24740957888517) (lf 1117021359777448042) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819226791) (lf 1144050653250650170) (lf 12819226791) (lf 12819226791)) (node (lf 16577667271) (lf 7969759136447480545306) (lf 16577667271) (lf 16577667271)) (lf 3293463)) (node (node (lf 14161240211) (lf 954855485616783400) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719070832541726) (lf 8855446078252865290324) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 15101321375) (lf 3408201)) (node (node (lf 6375596055) (lf 119852807815212) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 6493884492663606050824) (lf 40136939708425) (lf 40136939708425)) (lf 13355992209000575352874) (lf 3252619))) (node (node (node (lf 1597587) (lf 136347495383051) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 8855464076158700388406) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298454544) (lf 7674521155976508391444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712122584)) (node (node (lf 81605370723245044590002182) (lf 123151745122332) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030800529) (lf 1026940568519524424) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777753) (lf 7969786163542802956324) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 12282224791) (lf 918826688061177896) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 9371954915616207143002) (lf 4765294659) (lf 4765294659)) (lf 1585320401457315920) (lf 3490133)) (node (node (lf 1297089471455674384) (lf 1117012562409111596) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 99740291233317385855918090) (lf 7969687068957837836296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 69826572574823) (lf 3359103))) (node (node (node (lf 13221601413) (lf 1008918476045942860) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 125351037042746) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 7305793440084505690132) (lf 5704933395) (lf 5704933395)) (lf 140203773386943)) (node (node (lf 1187857) (lf 123151745237020) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 128649974825032) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930389) (lf 8191291221909447508030) (lf 136904298930389) (lf 136904298930389)) (lf 3211569)) (node (node (lf 118757323341960) (lf 8634058103580927934504) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042021443) (lf 1117015860944093280) (lf 55531042021443) (lf 55531042021443)) (lf 15772459235) (lf 3408225)) (node (node (lf 12013854883) (lf 981884780365168694) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 6051198665889813790732) (lf 44535388921925) (lf 44535388921925)) (lf 9372026984762365821102) (lf 131950724382748))) (node (node (node (lf 9740205152083120300038) (lf 1117015861950873696) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1144034160575987770) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 7305766419586253045782) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178761)) (node (node (lf 14026940553) (lf 1117012562409111580) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 9150593979034708475980) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 120410617757850) (lf 3473723)) (node (node (lf 18143888236557) (lf 954863182198259756) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839618) (lf 1117024657037197414) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 61029808136231) (lf 3441003)) (node (node (lf 1026913085091496068) (lf 1144014369366540342) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 6493929530858903093260) (lf 1695823) (lf 1695823)) (lf 974931) (lf 4832198663)))) (node (node (node (node (lf 1138821) (lf 1026920779927552054) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 8634058111277509328950) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 7969732107153134878732) (lf 16040845519) (lf 16040845519)) (lf 8523800679)) (node (node (lf 81000834017453136398098442) (lf 1117024658312331376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62125695688749) (lf 112157031759944) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967005335) (lf 7969849208440028119066) (lf 14967005335) (lf 14967005335)) (lf 3293467)) (node (node (lf 46731190509573) (lf 819747495050919976) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819292319) (lf 9371972926716181774420) (lf 12819292319) (lf 12819292319)) (lf 17114587355) (lf 3342667)) (node (node (lf 12819112095) (lf 128649974579244) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 6272559592575707807752) (lf 48933703852101) (lf 48933703852101)) (lf 131407411765419) (lf 3449251))) (node (node (node (lf 872488965) (lf 116557292929096) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 1116992771199909942) (lf 11342766217) (lf 11342766217)) (node (lf 132506252353741) (lf 7305604288900155785236) (lf 132506252353741) (lf 132506252353741)) (lf 1007675)) (node (node (lf 1433745) (lf 100059450884124) (lf 1433745) (lf 1433745)) (node (lf 450611) (lf 1117012562409111624) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 7231889380094826070054) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 12282224791) (lf 92365822427176) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 1117012562409209946) (lf 13624713411) (lf 13624713411)) (lf 123710025179345) (lf 3293529)) (node (node (lf 15100813471) (lf 1117015860944044076) (lf 15100813471) (lf 15100813471)) (node (lf 129206509478091) (lf 7305649318299359805448) (lf 129206509478091) (lf 129206509478091)) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 73735) (lf 1026937272601968724) (lf 73735) (lf 73735)) (node (lf 128654538793098) (lf 139646433034298) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698586323) (lf 6272586621870053474326) (lf 14698586323) (lf 14698586323)) (lf 140203706269886)) (node (node (lf 2214731785) (lf 119852807815196) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 1117021358502264904) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 8781587038866296668234) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 32437673631771) (lf 8855446054063609479208) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 9371999954911015813216) (lf 55531042054213) (lf 55531042054213)) (lf 15772442787) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 1080963973643714614) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 7010429357724455305228) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856716849) (lf 139647037456412))) (node (node (node (lf 756683911430455428) (lf 125353386098788) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243499) (lf 1117015860944044090) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 7231844337501482516506) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 1080987063388209180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120623145) (lf 9371972922318135263308) (lf 8120623145) (lf 8120623145)) (lf 69825498701903) (lf 3277119)) (node (node (lf 1279039888305635340) (lf 1053942375476805676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 9372063010803357253738) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175112361) (lf 3309935)) (node (node (lf 56628003282983) (lf 918834386387435574) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449747535) (lf 6272586616372495335436) (lf 7449747535) (lf 7449747535)) (lf 1007667) (lf 125353654517804))))) (node (node (node (node (node (lf 155653) (lf 100064886734902) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 8043735279319965663286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 7674539165976971395084) (lf 7449731143) (lf 7449731143)) (lf 2023651)) (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1144039658134208570) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 6493992588950267789338) (lf 117112082825364) (lf 117112082825364)) (lf 3260687)) (node (node (lf 10403094675) (lf 1144039658134208540) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 9372026965513663807564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 12913288357382577569822) (lf 3227973)) (node (node (lf 2214846487) (lf 112155286781996) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 936838890701586468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16644866216) (lf 3457393))) (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1008906378935009334) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 7674638245168773726220) (lf 53331750395977) (lf 53331750395977)) (lf 16712130743)) (node (node (lf 253969) (lf 819747494782369820) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 1026937269984591944) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577519767) (lf 8191210140623480274976) (lf 16577519767) (lf 16577519767)) (lf 3522845)) (node (node (lf 116558232961156) (lf 8264961092519480180776) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019320927797406) (lf 9371999948313946046548) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 17114587295) (lf 3211601)) (node (node (lf 12819095703) (lf 1008918473160097836) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 5903651732698609958920) (lf 1663051) (lf 1663051)) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 4630814725) (lf 123154631229512) (lf 4630814725) (lf 4630814725)) (node (lf 792726454291169416) (lf 9150666024534118629430) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1008921229322190992) (lf 7231844334202947633172) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884496544902529086)) (node (node (lf 1302663) (lf 1008906378532012060) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 1117015860944044104) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481672) (lf 8781505956480817807402) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244331)) (node (node (lf 14563942551) (lf 8043735271623384268840) (lf 14563942551) (lf 14563942551)) (node (lf 15235342531) (lf 9150666044325327929434) (lf 15235342531) (lf 15235342531)) (lf 123709957996704) (lf 3490139)) (node (node (lf 2885984291) (lf 139646433280044) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 6494001586253917896712) (lf 129207314768067) (lf 129207314768067)) (lf 140203907735759) (lf 100064618266652))) (node (node (node (lf 1237127) (lf 1117009265149542484) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1008922871206674490) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 7453223278585886048278) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 5436219409) (lf 136347495497756) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 954875278034370636) (lf 105015642742935) (lf 105015642742935)) (lf 12765696388194831515674) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 1116985074618515496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 1117018059967348836) (lf 117111747289283) (lf 117111747289283)) (lf 1603336999258325028) (lf 3539301)) (node (node (lf 3020201989) (lf 981884780365283382) (lf 3020201989) (lf 3020201989)) (node (lf 112713566560397) (lf 7969660049559096819724) (lf 112713566560397) (lf 112713566560397)) (lf 16175194321) (lf 92368305700904)))) (node (node (node (node (lf 286731) (lf 918834388870463542) (lf 286731) (lf 286731)) (node (lf 100616656707747) (lf 8634031089679745056822) (lf 100616656707747) (lf 100616656707747)) (node (lf 14966989007) (lf 7010483400919983849484) (lf 14966989007) (lf 14966989007)) (lf 1859763)) (node (node (lf 1663115) (lf 136348770959462) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1144042956669141050) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 8781397861293667696666) (lf 14564352151) (lf 14564352151)) (lf 3211543)) (node (node (lf 12013723795) (lf 1144050653250650140) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705583) (lf 8412724220483030745172) (lf 69823216705583) (lf 69823216705583)) (lf 123710025195679) (lf 3260743)) (node (node (lf 4228112411) (lf 139646432919596) (lf 4228112411) (lf 4228112411)) (node (lf 113263053914246) (lf 5903588682303826657288) (lf 113263053914246) (lf 113263053914246)) (lf 58830516477995) (lf 3391859))) (node (node (node (lf 1335435) (lf 125353654517818) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 9371954895824997842998) (lf 2751766537) (lf 2751766537)) (node (lf 62127843385361) (lf 7969930265536739541004) (lf 62127843385361) (lf 62127843385361)) (lf 2039929)) (node (node (lf 385055) (lf 1026913080728420380) (lf 385055) (lf 385055)) (node (lf 16174686383) (lf 1117009263874179144) (lf 16174686383) (lf 16174686383)) (node (lf 1108004269683425430) (lf 7969759141945038684196) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3277089)) (node (node (lf 1252030384766599174) (lf 9150404808059149271080) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1450145) (lf 1008926170144309338) (lf 1450145) (lf 1450145)) (lf 53332690018337) (lf 3391829)) (node (node (lf 53328528793629) (lf 1008922871206674476) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 6493947543058389352456) (lf 58829979607107) (lf 58829979607107)) (lf 69826572574827) (lf 3473789))) (node (node (node (lf 13221568645) (lf 136348502523976) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 116553870278714) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898653840) (lf 6493992585651732906004) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 140204310388959)) (node (node (lf 1695903) (lf 1116992771199516700) (lf 1695903) (lf 1695903)) (node (lf 169328146415636) (lf 1080989262411497544) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711950553) (lf 8781587021274110623786) (lf 16711950553) (lf 16711950553)) (lf 3457325)) (node (node (lf 87970997764232) (lf 9371900844932887904296) (lf 87970997764232) (lf 87970997764232)) (node (lf 42336097181763) (lf 9150612004428334268512) (lf 42336097181763) (lf 42336097181763)) (lf 6913040483) (lf 3277151)) (node (node (lf 12013838499) (lf 100060390441014) (lf 12013838499) (lf 12013838499)) (node (lf 8634058123378647646346) (lf 5534689831825006821388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1144046262788374734) (lf 123151744991239))) (node (node (node (lf 9740061023700435124228) (lf 1117012563684425818) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351106279510409228) (lf 1026940568519524410) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 46734814781461) (lf 7969759134248457289750) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 14026940557) (lf 1117009263874179100) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 8855419052257054507084) (lf 855784546461073558) (lf 855784546461073558)) (lf 122060489244874) (lf 3359035)) (node (node (lf 119857170497674) (lf 9372062974519473537064) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289221) (lf 9372063007504822370404) (lf 117111747289221) (lf 117111747289221)) (lf 15369789605) (lf 3457383)) (node (node (lf 125905424130181) (lf 1053942375476953142) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362968260748) (lf 6051207673089068548108) (lf 114362968260748) (lf 114362968260748)) (lf 132507124760752) (lf 1116985075893731368)))) (node (node (node (node (lf 548899) (lf 981884783653765174) (lf 548899) (lf 548899)) (node (lf 819747502366670982) (lf 8265123229802647207990) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16040714443) (lf 7231862344203410636812) (lf 16040714443) (lf 16040714443)) (lf 8523817079)) (node (node (lf 42334217805837) (lf 1117024657037197319) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 954875276826345544) (lf 16040452263) (lf 16040452263)) (node (lf 14564253847) (lf 7305703371390492999706) (lf 14564253847) (lf 14564253847)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 1008898681950535720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070832476190) (lf 9150593983432754987092) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 140202833862863) (lf 3162443)) (node (node (lf 6375858207) (lf 123151745351724) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 5682263782215928414216) (lf 48933703852103) (lf 48933703852103)) (lf 13355992207350703931434) (lf 3375481))) (node (node (node (lf 1597603) (lf 136348770959418) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 9150611981338590085174) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573325) (lf 6051225691885624573972) (lf 123709085573325) (lf 123709085573325)) (lf 1040507)) (node (node (lf 1187979) (lf 125351036813340) (lf 1187979) (lf 1187979)) (node (lf 16174686353) (lf 119853613269064) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 8191147092427720228900) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)) (node (node (lf 1302679) (lf 954855485617012776) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 8855464095949909688410) (lf 5033730115) (lf 5033730115)) (lf 1585320401457315872) (lf 3539285)) (node (node (lf 1297089471455658000) (lf 1026943867054456876) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 99740291233317385788735498) (lf 6125057697579801018376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826572574767) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1117004865827602443) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 128649974579258) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 7674728321559367811092) (lf 6107586627) (lf 6107586627)) (lf 140204243271902)) (node (node (lf 1140957193) (lf 136347495383068) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 131948912361544) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 8191327250706466537534) (lf 15101272277) (lf 15101272277)) (lf 3244337)) (node (node (lf 118757994446984) (lf 9150566937645734903848) (lf 118757994446984) (lf 118757994446984)) (node (lf 46734412161093) (lf 1144037459110969440) (lf 46734412161093) (lf 46734412161093)) (lf 15369789635) (lf 3440993)) (node (node (lf 15235080355) (lf 1008906378532044854) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 6124985642184786214924) (lf 44535388921869) (lf 44535388921869)) (lf 1144046262788145326) (lf 136348502523932))) (node (node (node (lf 9731907717) (lf 1117015860944044043) (lf 9731907717) (lf 9731907717)) (node (lf 4228259887) (lf 1026943867054456890) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 7674728322658879438870) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227913)) (node (node (lf 11879587985) (lf 1026943867054456860) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220062870) (lf 9371954907919625748556) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 999919527894007962) (lf 3506491)) (node (node (lf 15944730714125) (lf 981884780365135916) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1144046255204073574) (lf 954875284410613892) (lf 954875284410613892)) (lf 13208400242012121219142) (lf 3457387)) (node (node (lf 125355399856260) (lf 7822338321638029361206) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 7674521151578461880332) (lf 5436465227) (lf 5436465227)) (lf 974899) (lf 9060286508)))) (node (node (node (node (lf 1204357) (lf 100064618659894) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 8855419040162426601526) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 6272640659568023879692) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 79174300680324) (lf 1144050653854679160) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695672361) (lf 1053954470104891464) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161600663) (lf 8781587012478017601562) (lf 14161600663) (lf 14161600663)) (lf 3375389)) (node (node (lf 5704491029) (lf 819747495990444072) (lf 5704491029) (lf 5704491029)) (node (lf 17114325175) (lf 1117009263874326612) (lf 17114325175) (lf 17114325175)) (lf 14967070879) (lf 3391821)) (node (node (lf 14966595743) (lf 131948912115756) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 6493920521460625080328) (lf 44535120437257) (lf 44535120437257)) (lf 129207851638955) (lf 3473785))) (node (node (node (lf 2483101701) (lf 116553870278667) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 1144014369366786102) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556881) (lf 7674539170375017906196) (lf 123709085556881) (lf 123709085556881)) (lf 3113082)) (node (node (lf 1695889) (lf 100060390408220) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 1026943867054456904) (lf 483379) (lf 483379)) (node (lf 1549291054346960968) (lf 7305703377987562766374) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3309863)) (node (node (lf 10805764245) (lf 1053934678895558696) (lf 10805764245) (lf 10805764245)) (node (lf 14161584323) (lf 1144034160576086106) (lf 14161584323) (lf 14161584323)) (lf 123710025113761) (lf 3359067)) (node (node (lf 1319057) (lf 1144037459110920236) (lf 1319057) (lf 1319057)) (node (lf 120410282221763) (lf 7453223270889304653832) (lf 120410282221763) (lf 120410282221763)) (lf 110621361574202983892762670) (lf 3506559))) (node (node (node (lf 188423) (lf 116557293076564) (lf 188423) (lf 188423)) (node (lf 128654337392778) (lf 1008918473160097850) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916739) (lf 6493947550754970746902) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 3288473609) (lf 123151745351708) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730988573316399126) (lf 1144042956669141064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 8781623070961850581072) (lf 50033349713947) (lf 50033349713947)) (lf 3391797)) (node (node (lf 32437539397651) (lf 9150593959243499175976) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042086981) (lf 9150666047623862812768) (lf 55531042086981) (lf 55531042086981)) (lf 1053967672365564066) (lf 3391845)) (node (node (lf 1351717) (lf 1116992771199549494) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 7231790286609372577804) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 202317723713616) (lf 819747500218302504))) (node (node (node (lf 1138699) (lf 125353654534244) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 1144037459110920250) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 7305631313796454940698) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 1204243) (lf 1117015860944044060) (lf 1204243) (lf 1204243)) (node (lf 991273) (lf 1117004865827815500) (lf 991273) (lf 991273)) (lf 69825498701855) (lf 3309887)) (node (node (lf 1279038238836817932) (lf 1080963973643681836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839556) (lf 9372063014101892137072) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16711983273) (lf 3342703)) (node (node (lf 56628540153895) (lf 8633995060882726027318) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 6493947545257412608012) (lf 5302214727) (lf 5302214727)) (lf 811091) (lf 136347495268359))))) (node (node (node (node (node (lf 286725) (lf 100060390408199) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 8265096208204882935862) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 7969687071156861091852) (lf 7449862223) (lf 7449862223)) (lf 2023635)) (node (node (lf 1155211) (lf 1117018061242564708) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 136347495743546) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 7305649328194964455450) (lf 118761551593620) (lf 118761551593620)) (lf 3293455)) (node (node (lf 12013707411) (lf 136347495743516) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 9372062994310682837068) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15101321435) (lf 3162439)) (node (node (lf 4228128799) (lf 119852807700524) (lf 4228128799) (lf 4228128799)) (node (lf 12027736542807803314182) (lf 972891876976427088) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16644964520) (lf 3482023))) (node (node (node (lf 1335431) (lf 1144014369970962486) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 8634085132875273601078) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418185) (lf 7969786150348663422988) (lf 62127843418185) (lf 62127843418185)) (lf 2089207)) (node (node (lf 385041) (lf 92362869375004) (lf 385041) (lf 385041)) (node (lf 11216124826914795094032) (lf 116555078336584) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568621060294) (lf 6494001601647080685604) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3178785)) (node (node (lf 1237015) (lf 819747498003709992) (lf 1237015) (lf 1237015)) (node (lf 1564849) (lf 9150666041026793046100) (lf 1564849) (lf 1564849)) (lf 9371954918371161129118) (lf 3244369)) (node (node (lf 14966579351) (lf 112157031759916) (lf 14966579351) (lf 14966579351)) (node (lf 58829174317131) (lf 6051225685288554807304) (lf 58829174317131) (lf 58829174317131)) (lf 1071985919098699946) (lf 3391869))) (node (node (node (lf 9463472261) (lf 125353654517832) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9372026953419035902006) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 7305631310497920057364) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 14093884496544902398014)) (node (node (lf 1433735) (lf 1026920777309929500) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1144037459110920264) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 7305793452179133595690) (lf 15101272277) (lf 15101272277)) (lf 3309867)) (node (node (lf 14563860617) (lf 8265096200508301541416) (lf 14563860617) (lf 14563860617)) (node (lf 14161633475) (lf 9372063002007264231514) (lf 14161633475) (lf 14161633475)) (lf 1013431976446263456) (lf 3539291)) (node (node (lf 2886000675) (lf 1117021358502264876) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 6494019600652427411464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203907735727) (lf 100064886702108))) (node (node (node (lf 1368199) (lf 1144030862645379156) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 1053958868151468090) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 6494019608349008805910) (lf 14698569923) (lf 14698569923)) (lf 3260675)) (node (node (lf 9731940489) (lf 1008918473160097820) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 8855392030659290234956) (lf 135802505322663) (lf 135802505322663)) (lf 122610245066955) (lf 3424567)) (node (node (lf 86871821664394) (lf 1144006672785391656) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 1144039658134224996) (lf 125907840311491) (lf 125907840311491)) (lf 1603336999258325028) (lf 3359079)) (node (node (lf 6778363941) (lf 1008906378532159542) (lf 6778363941) (lf 6778363941)) (node (lf 114912724033677) (lf 8191020978444014092300) (lf 114912724033677) (lf 114912724033677)) (lf 16175194289) (lf 1053934681110429736)))) (node (node (node (node (lf 548875) (lf 954863185621057590) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 8855392018564662329398) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040730831) (lf 7231844329804901122060) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 1155085) (lf 139647305891942) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1117024657037197370) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 7010528444612839030810) (lf 14967054535) (lf 14967054535)) (lf 3227927)) (node (node (lf 14161207443) (lf 819747494782402600) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705567) (lf 1008922871609426004) (lf 69823216705567) (lf 69823216705567)) (lf 15101321423) (lf 3293511)) (node (node (lf 6375596059) (lf 112155286896684) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 6051162634893771505672) (lf 44535120453701) (lf 44535120453701)) (lf 13355992209000575549514) (lf 3424627))) (node (node (node (lf 1597579) (lf 6845579275) (lf 1597579) (lf 1597579)) (node (lf 3288670217) (lf 1026920777444524086) (lf 3288670217) (lf 3288670217)) (node (lf 101553310987325458780586000) (lf 8191291194421656813580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147481)) (node (node (lf 647199) (lf 1116985074618007580) (lf 647199) (lf 647199)) (node (lf 11879653521) (lf 1144030862041055304) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568620961942) (lf 7305703376888051138596) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3293473)) (node (node (lf 1252030385236402182) (lf 9371765736944066543656) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12752126112) (lf 8855446081551400173658) (lf 12752126112) (lf 12752126112)) (lf 53332689952801) (lf 3424597)) (node (node (lf 53328528777233) (lf 1117009263874179116) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 7010456377123196321800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856929871) (lf 3506557))) (node (node (node (lf 10000375941) (lf 136348770959432) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 119852807815226) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 7010510426915794632724) (lf 1728595) (lf 1728595)) (lf 140204310388927)) (node (node (lf 1695919) (lf 1144014369366392860) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 1117018059967332424) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 7674728336952530599984) (lf 1843417) (lf 1843417)) (lf 3522861)) (node (node (lf 972865490509791368) (lf 8265123222106065813544) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 46734143692867) (lf 9371972933313251541088) (lf 46734143692867) (lf 46734143692867)) (lf 7181475939) (lf 3318163)) (node (node (lf 15235063971) (lf 918834384642457654) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 5682263784414951669772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144046262788374702) (lf 123151744991243))) (node (node (node (lf 9740205138888510980100) (lf 1026943869671735392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1053962166686400570) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 8781415873493153955862) (lf 48933972254741) (lf 48933972254741)) (lf 3482023)) (node (node (lf 10805715081) (lf 1144030862041055260) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220161190) (lf 9150566957436944203852) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122060489244826) (lf 3391803)) (node (node (lf 981871590588432522) (lf 100060390408236) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 1117021358502264934) (lf 125907840311429) (lf 125907840311429)) (lf 15369543845) (lf 3359083)) (node (node (lf 92370051022980) (lf 1080963973643829302) (lf 92370051022980) (lf 92370051022980)) (node (lf 112713499443340) (lf 6124994649384040972300) (lf 112713499443340) (lf 112713499443340)) (lf 1007735) (lf 1144006673389568040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800968704134) (lf 8412697182392592056374) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14966972615) (lf 7453223273088327909388) (lf 14966972615) (lf 14966972615)) (lf 8121147495)) (node (node (lf 80999653353768227677749252) (lf 1117024658043895920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 981896874993221704) (lf 16040583343) (lf 16040583343)) (node (lf 16577667223) (lf 7969786158045244817434) (lf 16577667223) (lf 16577667223)) (lf 3195163)) (node (node (lf 1220629) (lf 1116985074618040360) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 9371954912317672259668) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862815) (lf 3195211)) (node (node (lf 10805829787) (lf 125351037042732) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 5903624711100845686792) (lf 44535120453641) (lf 44535120453641)) (lf 131407411962059) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 112155286896647) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 9371972910223507357750) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595533) (lf 7010456383720266088468) (lf 132505178595533) (lf 132505178595533)) (lf 1007723)) (node (node (lf 1187975) (lf 136347495268380) (lf 1187975) (lf 1187975)) (node (lf 1080961229026295952) (lf 1053962166686400584) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 7674728330355460833316) (lf 66526963769429) (lf 66526963769429)) (lf 3211559)) (node (node (lf 1499287) (lf 1008898681950765096) (lf 1499287) (lf 1499287)) (node (lf 5033746499) (lf 9150612001129799385178) (lf 5033746499) (lf 5033746499)) (lf 1585320401457250336) (lf 3227993)) (node (node (lf 1319071) (lf 123152148201516) (lf 1319071) (lf 1319071)) (node (lf 113813212455107) (lf 6272631650169745866760) (lf 113813212455107) (lf 113813212455107)) (lf 69826438324327) (lf 3408255))) (node (node (node (lf 13221666949) (lf 1117004867103031372) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 131948912115770) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107586579) (lf 7674737328758622568468) (lf 6107586579) (lf 6107586579)) (lf 140204243271870)) (node (node (lf 2214731789) (lf 112155286896668) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 136347495743560) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 8781587035567761784900) (lf 16711950553) (lf 16711950553)) (lf 3260721)) (node (node (lf 118757994430600) (lf 9371927866530652176424) (lf 118757994430600) (lf 118757994430600)) (node (lf 55530505183301) (lf 8855491120846208843872) (lf 55530505183301) (lf 55530505183301)) (lf 15369789603) (lf 3490145)) (node (node (lf 12013887651) (lf 1026920777309962294) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (lf 1144045712696787118) (lf 136347495137291))) (node (node (node (lf 11342520453) (lf 1117015862219309152) (lf 11342520453) (lf 11342520453)) (node (lf 7449485359) (lf 123152148201530) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 6051252716781923729434) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260681)) (node (node (lf 14027071633) (lf 123152148201500) (lf 14027071633) (lf 14027071633)) (node (lf 450601) (lf 1026932872072429644) (lf 450601) (lf 450601)) (lf 1826911) (lf 3522875)) (node (node (lf 18143888187405) (lf 1008906378532012076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1144050653250650214) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13208400242012121219110) (lf 3506539)) (node (node (lf 125355601207428) (lf 8043699250522946633782) (lf 125355601207428) (lf 125355601207428)) (node (lf 5436465223) (lf 6051225687487578062860) (lf 5436465223) (lf 5436465223)) (lf 1007715) (lf 9328721964)))) (node (node (node (node (lf 1335429) (lf 1053942377691824182) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 9150566945342316298294) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412361) (lf 7010528436916257636364) (lf 53331750412361) (lf 53331750412361)) (lf 7986798647)) (node (node (lf 918813498284261508) (lf 1144050653250650123) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695672337) (lf 1117004865827602504) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577716423) (lf 8191327230915257237530) (lf 16577716423) (lf 16577716423)) (lf 3440925)) (node (node (lf 5704425477) (lf 7527091329569755938856) (lf 5704425477) (lf 5704425477)) (node (lf 17114325167) (lf 1144030862041202772) (lf 17114325167) (lf 17114325167)) (lf 140202699612367) (lf 3457357)) (node (node (lf 10671579287) (lf 136347495497772) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 7231790284410349322248) (lf 48933166948361) (lf 48933166948361)) (lf 130857656139978) (lf 3506553))) (node (node (node (lf 4630585349) (lf 116557561364552) (lf 4630585349) (lf 4630585349)) (node (lf 11879653541) (lf 8855491097756464660534) (lf 11879653541) (lf 11879653541)) (node (lf 132505178579089) (lf 7969687075554907602964) (lf 132505178579089) (lf 132505178579089)) (lf 2089087)) (node (node (lf 1302667) (lf 918834384642424860) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 123152148201544) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297300) (lf 7674728331454972461094) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326247)) (node (node (lf 10134659209) (lf 1116985074618269736) (lf 10134659209) (lf 10134659209)) (node (lf 15235326147) (lf 8855491117547673960538) (lf 15235326147) (lf 15235326147)) (lf 123709622460577) (lf 3391835)) (node (node (lf 1843361) (lf 1117018059967332396) (lf 1843361) (lf 1843361)) (node (lf 129206375243971) (lf 8191093033839028895752) (lf 129206375243971) (lf 129206375243971)) (lf 140203907735787) (lf 100064886702087))) (node (node (node (lf 319495) (lf 1053958870366240852) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1026932871938015290) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7969687076654419230742) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 5435957257) (lf 125351037042716) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 1117024657037197384) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844703002698) (lf 8781650092559614853200) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3424565)) (node (node (lf 50031738724379) (lf 9371954888128416448552) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150469) (lf 9372026976508780085344) (lf 55530505150469) (lf 55530505150469)) (lf 1876069) (lf 3424613)) (node (node (lf 3020202019) (lf 1144014369366425654) (lf 3020202019) (lf 3020202019)) (node (lf 1495237412451287052) (lf 7305577262904345001996) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 202317723713584) (lf 819747500486737960))) (node (node (node (lf 106507) (lf 1053967666459263076) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1053967664244621370) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 7674566195271317061658) (lf 118761551708356) (lf 118761551708356)) (lf 3162383)) (node (node (lf 1543675923) (lf 1144037459110920220) (lf 1543675923) (lf 1543675923)) (node (lf 171531867439144) (lf 1144026463994691660) (lf 171531867439144) (lf 171531867439144)) (lf 69825364451359) (lf 3350935)) (node (node (lf 1279039888305586188) (lf 1116992771199516716) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630279) (lf 666609718919331852) (lf 1630279) (lf 1630279)) (lf 16712081577) (lf 3375473)) (node (node (lf 56628540203047) (lf 8855355989767643299894) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 7010456379322219577356) (lf 6375989323) (lf 6375989323)) (lf 811059) (lf 136347495268363))))))
set_option maxRecDepth 524288 in
private def p29163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x338a712c2971b8d36de29883a11b6d388e2ac80368d9b1e1c3664e2181d20276043809c9c3f050c1974e1d84ea1b4e07082a08d831b0412946b985a21ae2361c6d30d8537760c6805f05b237721c6c02500660e3270dc53f08951af611286bc9c33149c6f1c46109e535b62df865a8dfb1d3c37e46bd81ba1af235cc27f00be06346f186b91ad91be616a86bc8d731ae43c986f88e371bfc38d4d899ada092c6c440d980fe03641328043012d385e07f81289c2b02240d18e0e80f7018c03d4d0580963412709c1c903e522e613188b89b87370c12a4cf1811633c226ec4dd19e5364e13280d91ad51a1602f8d9281671a140594e1181f2102c0684e0f81f2383620680d09c17090c03d4e098bb610c2703c0831b1d381638386729bb337640d94e03866e37aa6c8cd910165380613c8d6c8e131c2438bc7a30e2d37fe045828501a10f2e04683ca9b270b44104470b8c821412341c0b31b2604aa33fc0b30cfe1a0c3d087930ce61c2c037800907050f3e04683ce9bfb019c14380d09b6f01cc6db81b29bf306340408df89bf70b6435e4df9820237de16c8d8e9beb16ac56e4df187ea016c19b8df09be7016c6f8c397070937be05986830cea01c2344c689016537b602d812a9bd7162c1da4de98cfe02ca6f3cd6f04051e363d4878d0c05379602d8221007a01b26f1c3010621366e33a86d49af7036c11282730d7b016c6cd874f0d7a080400880071af5366e02d86790d26366a6c8cd91040d1bee3bc86fa9bc317ac15b4ddf8a5e35f60598d7d0365360600b80b31b021982363c74f0d8d1c163c987048e231bfc38846818d0202ca6eec1010251358e0338d6284a3020c1284ddb8f6e1bbe3d486ee9bb336543554dd780c60124078807a9bab185427c8d289ba706fc2a446698cd21ca26e8c2870421373e31e87970f521e9a338c6710e65358e1438d629a3f113429a473f8f521cfa3ccc79b0f311a1e34380b28e5b1ea439646c18d82347c1504dcd887617b26e5c1a10649372615f830b06091ece3da87b31a91371e20780d09b8b106c293466d81ce19b26e1c0b31b021b0a6e0c7a10d8136fe29d84ac9b7b06a40684dbb838e15cc1044db98f261ae26dbc6ab0ceb1e4c33a4d8f80ba363a376c7b50dd936d606683249b671b0c36982a48cfb1e8c33e4db19ad20a92679c6030c7a33cc3c546479b5a191a6d7cd491b5b18f467987b29b57339c3ad4da98ac635d63018d750eb5367e3d186c29b23364435c4d8d80be367a35ac3571a2519b60438047013919a6059866d0d11197e35a86bd0cbe19a4339870f1b19369e34180b29b1b36340384da5866602cc1c286831b471e4c3854da18d7a1d3c3874d9f838e080a6cec33707151a3e0808d8e8ccb017406e822f016619fc341865f0cca19cc3478d9b80da00140944d038096340a369c7a30da53666046840901a1365e6c980b29b1f363c0594d958f261a3a6c9c68f1b231e4c3414d8f8d0a346409446d98cd21b626c6c00907091a2e3d0868a9b17017401e80db1acf01b40598d670ce51a663bc86989b1334841504d779aee1ad26c3c18b025136163d086b48d2f1e8c34b47078f421c1a6c1c0b30d2e36063d186809aff02cc6becd670d4d05ae044816a8d231a443bc86ba9af704a40368d798d1635de3d086729aeb1ed43c541f7811607da686c08d1a1935ce33486bc9ae30a4c17947718f521dc26b7c6bd016619a434341f7851e096a0f8c1f1003e07da0b7c08902dd35b60e3820082df042c0b74d6b854235a605986d11acf1e8433f4d65817202ec1924d63839208426b0c0670526072410947858bbe19be33787849abf18543228ce999d218c26aec021006a07ba6adc04d19f1356620e83e89aaf02240b74d558c5604dc16282f09a5312ec2158d289a1f343c37644c9899218ca6a9c1d303aa1842338c6710f3d354603c81549a9f04dc1794d4d8c2e18c26a5c15f02f1352630a8d408dbb1ea436e4d438c7a14dc6a187a69a8f073c01b4d458c3a191a6a1c7a90ea5350631a86469a7f1ecc687c7b50db51b7e31e8d0f0dbd1e3e3c786029a7b10fc2f6472f8f361cba69dc6210cad1cf63da873c9a73138469bc6030e821e6c3c74d359a5e1842699c79b0dbd34c615a82ad01a134be01880330ab934b614782568e070a3412c465d86d60fa21b0c45108ae0d8400b87030f421972695c3c107d11dfe31a86430bba1ecc3da877e9a5318c4299844d8f321e6c3aa4443888602f42264d27803a00cc1ba4d258396095a691c4a10932045267fc34119fd348635a8d1f8f421b4268bcd1709593476034838c9a371c3468cc7790d21345e0ce86270a4d345606180c9006d344e2b48d118c7a1d7c687c79b0f55073e0e681cf0c2112a6254806908220e32686c413079d342e20d80d09a13181430584aa8e931e843a44d078c4218ca682c06301e208f403d4d0380c6090403d4d018516175267fc08d08220f1a257c4af0c0e12a224dc08d0676126a67ec40b19f701a419c838c99f3018c079807a99ef067429e840d0a4d126e1f18409078d122624d848902a133d626f863d0e7a33ce3da87a499e30a4412d4cef83a2095a3aec7a90eb933b631e86cd0f0e1eb2675c63907561392674c79519cf1ed43d944d789ae18ca0b4c11302d1339622e845f006d338e0e8828d04313386213842b15e5) (ReplayFast.packedGroup 6 0x15841bec75f0ee50dce1b9802106f93c9e3c8866f0bc53c9631186329e4712cc7834f2189f214d278fc45b09013c76396875d1e3715842fe84709e33116c2424f0b8c2a154c1e084ed1e16167a78bc5a90c853c5622d836b09093c4e09b8f118c5612c2787c62b05e13c3622c84829e1716a427b86429e1333b41354f0788b21202782c6150c613c0e3b786c89e030f042794eff89ee352277ec36b0ae13bee21d85489df318ac77bc13705e13bd62398ef38e661eaa778c5530b3d3bbe1e084ec9ddb1a8c3d54eeb869611fa774c62b026e132c2554ee789f2138a772c6a502f93b8e2288ee18e821cbc2394edf8aae155401b4edd88b613b276dc1a102cd3b6622085449daf171c0684ed586521512769c6cd0de53b4614b85d09d9f04740be4ecd86960fa2765c7750f213b2608881669d8f1bb434e4ec5851e3492417c081010620bc761c63b0f4a0af437683069d83373c3184ebf857a0c1a75ec08501063ad275dc7990ee53ae621483dc9d6f103422080d09d6b153c2ca4eb388a213926e5c28f1b951a8638f86a09d63017c3878da31ae6369c00682029d5f021420087149d5b021c07480d09d5700740f74ea98aee1db4301409f80a6027a18bc301062d3a9e1e583cf06760fc2612c0df01aa03746124ea5870a381670280709d47067407b8e0c8f5f01743d78d1b02513a86702806e808f011c04f4e9f851617a420785d09d3b146474dc46109d913a60cf810b02cd05a627481689d33189c32b4e97847e378274ac2d3025139f6078804d1cf93a4e30881cf006e15540fa4e9188c2141c2764e8f8922055a746c1051d17065c0b34db384be07146d94e89819e111a711c55b1c453a1e16c8e289d0b14442a04e838e220e0a6e1c08304f60c046e14e818816347273fc45908fd39f6121807a9cf7171432a4d77838637946bb82009cf3106468e4e779c7e0c1273ac6df059939ce03281a501a139c631385110cb139be33d8729086539b62e486549cd70b540944e698bb216e2733c01b00f539962df85a29cc71aec730cd19025d397e14585e7056d39761688e009cb7033c2224e59851206a47074d0b8352342a72bc5c101a138960d280651c493956025807a9ca711f4728c33d06f1393e71f83029c93106c7244e4d8bca3922685c2971a15392e2a985a49c93194c71b4e4785aa361a722c2bd0605390e2ec85828ccf34643334e418816111271fc6ed0f4938f601a83769c731c5434486730e2238e271ace350cf138ee1d080729c7301c400483829c6f0a5c2ea4e358db20a9a719c67500d938c60e781f49c5f19d40384e2d883233ea715c6270ca936ce1388db304a5385e68885669c233804705c6911b0d380e2b783789bf31cf426f46c18106097c0e286c0867b0cfc19e86109be701b46bc8d869bdb189c28886549bd736b43214de98f561d5c2994de781ee11126e4c7210f5536ee6dc8e009b6f03b404e42f580a23882176c2ed0c120bd26d7cda10709362602f8d889b3b016c6db46c184e21b026c9c07f1b25364602f8de68c8f017c6c844558c6a191a1b0c45506c1197e030865e9b1706146c54d7b84ea0a9a6afc0851bd535160428e028e17101c38547b584fe37e23d8c0611b751ebe1ff8d9c8f5b18d46d747a9830a385a3d3c0691c151e8e0348e108f4306146f6479b830a35ea3c9c3f71be51e3e31d8dc88f0f18d46af477d8c6a3512038c05b00e101b602d806c80df016c037407380b601ca2c9c6370b25165631b85948b2318dc2c8458f8c6e163a271c63909c5137e31c84de82c702040b1420180be0802129c08304a505960408164870f01841c3438580c20e1204bc07f012d0ec604283b0870701841c1438b80c20e2a1c4c0610711081602f82048413017c104420380be080a103c05f040d04ae02e812a825b0174096412f80ba04ba094c05d02510ebe04283ae876702141d9409980fe026204dc07f01351dee21483da84ab020c12a43b5810a0ed2321c6350c850c0e31d830289cb18e427244e18c721382183c63b060d0c1631d83048c8b18d4322464b8c6a192a324c6350c911de63cd878e8ed71e6c3b546e78f361b9a3afc79b0ebd1d663d487a68e3b1ea438e46638f26198a39bc7930e6d1ace3c986b28e2b1e846f447018f421c5237bc7010ded1b9638086e48d9f1c0436746a58e021a923abc7590ead1d163ac87448e671d6439947218eb21c82351c7590d451dd63c387748edb1e1c3b6471f8f0e1c7a3b0c7870ec119ae3da866a8edf1ed43b747678f6a1d9a37fc6ff0ef91d4637f87508e531bfc394474f8e9e1dea375c74f0dd51d363bc874c8e731de439c46ad8ef21ab2330c7a30cc11ac63d186b08c7b1ec431e47ab8f5e18f23d3c7a70c791e963d2863c8f231eb431e478b8f5618f2301c7910c0519ae3c58602802f19ac00b46678cce005a331c663002d198633080169c530c040c6827b0621380602f8e009b0f040402e8d869ba3019c6e844c98c461322381c08b0e0534b60458d2c9a4b022c69243c7811a0f1a051c087014508460338210879302341e443cd811a0f3210cc0670431085603382148427019c109421780ce085a12bc08b04ad0966045825884b7022c12d4cef811633ba12ec08b04b9027e043809e8143021c0504169811205a20b3c08902cd05b6044816c9c4f03cc6814ce380ce)) (q (ReplayFast.packedGroup 6 0x16c6400824b0e6a21b47d4815f0fb107f603e8f7d1002046415f863b008221943df81fd0b62224c44d8877018602d4225808b0cc210ac42747c78c3e154467945b1811a022c2d2854b19e6187c44641fd80fa3df42d88119011a021c0fe83ec8f7f0234044844f08a213cc43647a9857e1a061858c3e83fb2004060808d011600b42f585e50b46224c1258219109e2194061802f0036022c0fe857b111a3474443837906b6332c6638573197507f605a801b01161fb403d888d03fa32e41178bc28b6301f47be8801023201042d846678ebe1bc2330c2bf049630fc1698c6a8b63215c43288770186030405a8087005e006c045802d109e0dd4222842506aa16c46648c2b042209841318ccf046232da2d8c42506aa32fc16a8c74875b0c2461f43a9884e1772161c54d19e50b06046808909e109262158c04823710a46f4411980fa3df441240939e8e14d2048c4cd1e4901f6020808d0fe23e7417c87c71032206c03e8e91102901f640887bf0c76021c03e808b0112057c228863d0f4a1a9439e876f1d661384048880d012a0ea45fd8beb02fa05ec124811b0232199c3d4409187fe057c3df808700fa022c0448c8f10423e6c40f824b075a2fec62d8fa90122024c0c985ff05860b042c886610b621a0240dc735102a057c40d4fb184c605f240dc63b0c7a1b94046808b057a3ea412584d5037e207c0a88e4b022e206c0f382cc9f3702340458e4b010e00bc00d8f9a998b0c2c6624bf997d60b545fc4fad85a630fa7cfc73308e13e767cf87f100823eb417c88110e6a20540af8f9d010e022c04484cb180e324c1308263192e32241968d0502a93ebe2d486449f5b12dc7d08733011a022408e8473089e114417c84f310293e9e2d483090cad3e8631d87aa8fe30be43f84f9b86f20fba7ccc7610dc1305e04a83ab182d3b962638f069cef31040b98bd29b9f3b9431e4c9984963ea2647c08d010e10ec1f64c858a9e158a641c08d0112142c2784bfd810e022c044815f012a13045fe825f17f530de1258590981b11442394735811a022416e46e78be611ca350c6e50e691306043808b01122fdc641826119090b7622d84f28083030405f88050d423e6402083251b9e18ec7be87d9104a21b415f815f1ced035622c84cb09010106043808b01123df43ec8825057e3e6c6478bff060a1bc437a8d330dce1d1402081171002098c1664041811220940938c0d186e05140a18c9b175e010416e85f30c2618744508dcf0cb221b427b84e08083021c0448bff01aa0104061802f044e01b433b8739023a13041cc8d1d19313e6e0af8f9310d93e6618486a1100a3e6424884d1092e19647cd4f99900a1a847c98f991f42057c184863b011a021c7928825061622843138e710cae16a47d3889b100211241f68fab883a30163c8866f0bb9112644d8877018602d4043808910ae11246024fa98c7638fc1834fa78b52209415f85bf111a224c2a888011f4b092c18385911f471dd437947858f0a1e427d0cf7d0fb13e6e412830b11413e667be886c980b10a404a8c049f231e443b085609f031dd42c84ecb9d9616426d6cdad0c893dfe3c8866f0bc1393e2678f889b9f02340448c8188c2146c27a4c79811a022c7324c3f8c76393a606c0870112303463c46a19f3e201461f82bd1902051426584cf0c76057c35083091ced1f7e6e78d4c8d43030c05a832f0d42112c15882f905fa1f7a350c15f011a021c1f682f910222064405880d0fe210941aa811d0d4132067c98f9a987f3e4c61f8f9a988706fc7c44c0d9efe310c0ba8c0c987f3e647838805187e06fc17c8c8098f33e0463c4c818f8e20440af8c810972202a61fcf991e0e20140448f9f02be0be44088f91023a30fa7cfc2f90f8d32060438089187e32040bb8c069f3b12ec4054f999f263e647cdc2f910293e6608b88050c760be43e3815f0fe20af43d5863d0d461b9437b817d059a098c1834f9788960fb27cac4f909c13e4e04680891bc53e4640884b7103119c633884729f1f05dc0b88c049f1b023404383ec9f173bcc2384f898a22150a7c3c5bf0bd93e1631887971f071d743ac85f70ac520164028f7d05f220d27c0cc3702ee2ffa7bfc17102e62f6a7bec62309a218ca7bdc28d03a2084a7bcc287039208c41094f77826e116423f84ab095a105c67d4e4f8496393a7bac1d703b218427b9c1c9046a084a384c3fd066e0e2c38483b49ee3100419b857307153dbe2b983889edb04043414f6b9e620f3a7b4c08507fe1c527b3c27f032a369a7b2c52b0a053d8e30d86449ec303d47afc19b01a13d7607a8f5b833a03427acc5eb0816111a7abc5b315bd1ece3d987949ea301947a84f558a9e159a1eac3d507a62f727a9c66f0f393a8675083829ea301a42574f4f883219527a6c0f701d22f8a702c3f7072e38141c44f4b868a34727a4c39707113d1e3ab87aa9e8b162c2dd4f4381160a3c06840ff81fe04045e7468380ba1a0a361c0bd0176194c2e9425184e20a84361825084a709c40e2825f04a53d0606780bd1e7f084c00f807a9e7b176c1534f2b88223caa6cbc1851b2e04ba79dc287046e0ada350c09507c21a840be4cc5849616b46624f39809201ea79bc54d0ac53cd62bb87670eb536a62a68da89e6714d43ab87bc9e6311842774f2f820a059a796c45b08fd3cae1a08d1c9e53) (ReplayFast.packedGroup 6 0x189c30850758812150275dc4c11d763532839c2f905fa24aa29ac3cf08120fc2226c535089a18c2746ce8d0a8541c617c8a1aa0df11d43998762a0db0be4507506b896e12e45635069896e12e45605067896e12e456150658b661e1a0b7c19f02dd418e0ee8570a0c307741a585709f2315347c8505f88a23bcc23a505d88563d1a82dc7810bb9416630d85b30c85415e13f86f8a0ab16b42db8b50a0a71194308505188ca04e4788504f9a661d02826c437209710542f65049896e11da823c1cb0ae141163ba87bb0c89410e485811d164d3d8e2d98f62a0830be45114d9780ba365a81fc6350eb21e5c782503d8bde1d6281dc4b5096e239281cc4b5096e2b3a81bc4b5096e2b6a81ac7970c6140ce0d5832ea063032c0b3502f823a40b643082f9101d373e08e8dce9b8706346e14d9d81be36727eec61b1fb93f1606f8fc48df3089c37c502b81ca3cf27b3c05f1ecd3d961fc8f649c0b037c7024f7789963dda3d7c1930f5d0c5e13d83168d7b09cc35e4fad831e3eb27b7c4051edd3d6607c8f589ec30a247b04c43899e310a74bc0f91d2d3a560c88e949af703846bd4d5f8802357a6a2c3fd1a891c2e0ca870a8f6309f43d841f380b207ca1d7c3f5075d22d60d188b49fdf068c7f74cbb8c4e32ea79dc0f11e751e9e07887a682d3068c0b44cef851a33ba814c5731f81409e04080831d7d40962148532a04718d43c850218c761e42676c1e704d509a66768268a03f0c747da501d8f02177a80dc287042d19fe33f8003001e3a8280cc217052a0a1c2f650178392085280ac2d5201d358e30782f2846308c46b1501381da028270ec25f1c39404620a82910b3617427e0c0071f81403e0e1821f0401403620d81a90ca6149a69cc1c71a71402e28d8f30a01301540924df5a01237d456c50098b6616b45695007954a047446f500595b20d5c57f5003963a0d7457e5001816202bc731ce630401039e0e1827f0401011e073804683e708fc2b781cb03e53ffe22d84ee9ffb068c7974ce98c2a33a432143af866a0f4c1d7470383a21c0a7f4c27f05a2191a654cca9044a3fa27fdc0db00d922d620984eb0a4d22b62ac83bf0b3d173e2e781e103c622d22e7c8a303ce22b22e6c5cd019e173a79ac54d1e6e16cc79a4ff98c0a182c11c8d531fef0a1c1094ff580a602727f9c6d905413eee2b98fba9fe311442384fc383863f0a7a3cf470a713fbe2758d569fdb061407086828f871f8c08e87c2980f05dc0b88c069fd7064c0954fe9844232ba7f3c0c5004a059a7f2c60b09093f8e22c84849fc3009400c84d502493f7e16c879a9fbb16cc2ba4fdb8c1e18242584fd981ba089413987150d0619cc002806c9faf071c6c84d8d84f236326bbc2211aed3dde3158f769fab004c1c54fc3843a3f0a7e9c263178d3db63868da31a32369c005812a9d4b182c30284ac9c0715342b04cbd84fe37ea63ecbd1030a2f32014c0290032380a608c4ed1aad300e6018c7d02ea3042601c17702e2300a629c6150c852e961e0859e972f0b6413f8d96972b062c7b64b8d824a05325c5cb8b172e2e240b98b9497172e2c5c6817517492e2e0bb817117152e860f38568800f00540038ea4973f01a45cf8397073a314a5cfc06900c62e841c78b9e995332a41158cbc9fa301a4032845909593f3e104869102513f36192832e9f97019c7e5822f045a329a7e5c06700c62f141148bb49f93019c032831d05d93f1e00f82109f8b19dc3868397070600240374fc384e636427e0c65f04053efe199839107053ef60e18fbb8502080a717ce2f0e4d1c1638287189f73345468e4fb786760f1a7dac6290cad3ece6a982109f5b136c0b24fa980ba064c3434f9d88c60d243084f2989d633fa69cc279041133ce02b8376999f06440944ccb87723a72664c37100aa15c263ac1c118e9331e18e8e70998b10542cb8349079132fe27484aa99771444263854108b2129c67e847e99731e443ba858e996f1bd43a284e08e871dd43a14c999d4e0fb2641c15f1f4931d621e854498d7019c109802d01a131a63cb875d0ac130ae31c82bf02be34e2614c45917ff18ac3084bfb86b62fe62a78560978704dc315882090ef18a418e8658904311842768f2b0961207e1ab85609037066c7a1481986b63c7240ac5fd08da159a408c3c107dd20363908762900b02543f8c7910e3e0f823dfc5ad0cc3153c794858e8ba713e426f45b19b921dea260c5ab0aa2163a1bdc053014507f63af878282331d642fc847280fb20140fe809103fa046403e80c3018202fc04588010fb20dec647889b098221b439a8c831f360c9445085d3198a224a260c8010fb20afc0af84c11932224a260cc8f089302340458e4b0b010dee02080c1011a021c045802d0112215c04a84490496224c725837b10da057c10c8bf886f7221c42b80c1017e021c017801b0e6a320c432837b064a22841ae830b1851112602080c1017e021c045808917f62fc40af82d310da307c641832483fb046415f807d008202340458f7d100207f439a886d0982215c224889304960eac7d68c68889301f47be8119057e07f4260873510da20043ec88570082030405f8087011202540af8beb08920b4c63c832517fd130639a886d1002030c05a808d010e006c045802d0b62224c72585a3110e0fb422585e90fb207d40af81e70981))) (q (q (ReplayFast.packedGroup 6 0x3b5e2e28ed69ebb0a2c7ae51e386420c7c068506989aa4282588d069155212ec58847b38f663c128f0c4f90ef9477e043808d07dd477609c91db895a469c25542c18112023405f8e190581476609b90b323af183c78741158c0e182408a51d58c1a181417851d388a211d288ac13502a944468889114a3a33c4c30791aca133155c84c51378c5644da8e7c42515ad46e62a88c369b9307bc0e48d4e9983092c7614cb38b8647142f64cad8a0e3cc2546c63b0c6e2a32539c6390c7629ca398c36908ba12121edc4250e620f6c2fc8dc8984f10947a34c23811a46e260dcc1b1982309c1318cb29837306c12f82651845306e60d8261195947368c18bfea3970a1412d4bff88c22ffa8e4d09b079d471e84d83c8a38b0a1414585a0a3870a1412b51c184960c0a8dfc155026e069419251bd888a17b28ddc1a11aad3aae0188eaaa3730cec01b51b78676412c1e35195a32a294425c8a64a32b12dc8ca51b5879a155419d8570a3670bf449a5125965644945b05099803e00d484c51b18256002c38a512596f62b8c5839125168d467e1a383c6a223444425d919ea35f019401b51ad826e353c78791ab8526084a8d4c2970bad469e20b8d1ca32346444e551a5896612ba8d1c5531de216940e5918ea34344ac279519f93c6279c25b89f0a33b24fc4ae84251285466e19c8fb8a33309748c78ef0a32f0af461f5195897629328c9c2f3021e18424abc94d1fe2255a8c8cb7b04962a4a829c62b20a5463e2d285c304ad46364ca84b71321460e1629182a31746142f65189933e26ec25a89aea30f18ac09b913b095a033468e4131826205328c2c0bb017a175a8c1c2c7006d46062068444a2ff0a541094fd980be3f628bcc62b08ca0b1c308506ba2f22c5e8358b16a2fb04dc176517b8c56183c1775115a22a28428bccae3165612d45b05177947a18c28bac2c90c2119fe030867ea2e704ec7885171820e0424308516f857a0aec4ea516d838e370a8b5c42b21fe2a5a1dbc3ed1d4e0edc686516988a2456a8b3c2f913c1459630a8619148d458e0f389c2a2c3079c0f18916a2bf153c2c74b258c6a18dc592515986ba45628aec1e71391416e3ae905aa2b744d43d2515986b62a7a8abc35d06b62a5a21ec43d086a03428aac5510b21454e17c8a168e87163c3a184e299d718dc67551518c0213828a7c27501ca35aa893c4f7224d453617c892ea2970aec30e87789a9f18ac6a7514986b627c28a3c5230ca944be07285db04ee36c248cc1e7123137e66fc875aa0ab41548978b5e9e673ccc6a0514588523d1a822d0452287153c2c850e38c6e438a59fc6390c6e2cfa7c0c7910a9e3e028a0c7430b1d44fe1d583daa27b0cf41bb513b895612b420b8526a2730a4474c4d59874a35621e5c413079544de2318610a26b1cf427051338eae1e22898c3551f1544be2d58b54a25b18d431b8b7a823314cc3a9872d023144ae20983c8a25343e47a98d4ca24f16a432a512588a20eac398c4b506aa109423883db0e3e1cc2830c54b20c1448e22884e0a24316b42ee511f803e00d41ba511d8be63e2a5a1c63716853e562288f949417186430b8a0aa2371874322511985f2278a14ec29d1e4d445e17e8936962f2c5c25d8aaea22b28ac25a89f0a2270be44925111940e12e44f3510f881a0ee41f44f97810e023405a80c31f2d4436032806302a528f630a86190c2e28f2885c5510b56164266ac309065d334e0d58cd185320cba652c45920ed32866508cd30a623292650c52d0a563282651cca319a214bc66a51098aae076a29ac53507dd33ae3d2873d19d5209e17c8826a20f0dac882c33b0791440e2d68c52a20310941ed468f80ba1a3a87fc429084a2ae287ec2f9143943ee207844aa1f316cc2ee50f785f2281287ac2f9144143ce0e781ee968718d431c8b42a1e312ec81f50c58c724312877c429012a0f72876cb81100943ae0f38d12a1d30cec1e650e78966120a872c5fb05990aae1558244a1b3079c86c50e39a222fe248ac1e703c62452870cd3321bf17fc16650dd81d617b26dac0cf1b69436e2128532a1b31e2c869cd330ebe0b348698566a1af1dac2ba4cf388b633ca86ac2f913f12bfe30a861715fd33ce23f8f1f067633ca869c34b022e1212868c117219f12cc24050cd88b6016402a8484a1970bdc4a45047a08e09627cfcf9f0ec5432617c8a36a08f155c82350c7896a0d6c23850bf881242fa321c5b70c36190a862c4511f15430e17c8976a1830be44c050bf88760f2a85ec2f912dd42ee0f390809eab04748498f54a12342443b1491983c6246285cc01f1ba142de15d861f0cd542d617c88c4a16718ac09b84aaa1630d6c23b47778d461dda857c2b10bd942b621d8544a15712e481f50a98c421952853c2f91425429602880a2a1470be450450a1837e150a84dc0350042426a1efc09507bd427e15d82cca13b02543d5872107bd426e1a4833b0ae215ec0f7509986ea15c284bcf990599424e3b187650dca1ccc84982cca12b10242a250938c0211d2848c73308ed423e20e8540a11b0f24825c4092095422e17c89fca1131b8c37287330c7a17e423a4ef39de611da843c11d1de942161a084110791420e30a861b16c9420631b854f20ff34442b14cb98c6e153c65c507d8bca195283dc3e3081211fc22e845b079d41e609e84aea0ef) (ReplayFast.packedGroup 6 0xa9c36a8737097e18bc3d284550dda203c4c64d89835613542a48f7d087632361b58580808f0f9c0234c8b82e6010c04c41018356061429481b30d561a9c6ca812f024e13542a48d5b1946150c2068063059e3624197807d1ffa3834685826f052604041f1849b088e15ec679410180ba04ac0808c8b1d5e0b546464c8b85aa322a6c4c2cf1ab6103403182a900fa144c0684ca389aa0542650cca1194535660e8828d042123ee758838511f3003c00a8d9091eb3fe47bc857091e30cec89548eb8a1241d427648d3826e0552455c3f508611f3602c81f48f773e142f885ef20fd1ee620983c68f1b183c30484aa8acb16b482d8c848abb362416891f488db157445588d30f7623ec236857f11f911b60ee82f9118a11b411a917c88db0af430a857b11ea18d418488dd11ee15343dc8d4109ee11b43cb8631096612e44758459216511b615e875d0dba1e342b282cd089e11b41a58117090a23aa3dcc7b70f721d7436e878d0f321594166844f08da18c41a5811721ce23aa3ddc8d311561eec47e82f90f9a2312473c6351b591f3647b824111a60af40ee87cd0f6e1ee436e8799059a353408b84b30f9f04dc0a947cd846a3d8c184917c8f77077445588f70afa23d43b6cf370ec240822aec8f11156157447a876d23f616023b6c2b123f623f430a87d100460be446288f71fe21db412280790f0e0c2418c88d301a21e0c47c85b7208a092c45947879c3e0bb23b6c2b11fe223dc2a687d1004607e4107820d0476394447c876d06120b943c180d1037a055469684b30b4216a43c34783a09617042cf476d865e06f40688cef0b8216822aec8ab23f623f430682f9118a353c45591fb11e223f417c88c51ab2152c47a86150f9e1f340fc88f70aba23ec6c485b303ce15dc3b6876b0f761e0c82c8f6321f2177c1fc8195229d157647a88f7041a083c0fc860d0a96182c30a87d1004618fc15888dd0aba394447c85591e16347478287970f3a1d743b6881f0aee239c2d485ed026e3c4c787843f1b79394630a85b70aee1da43ae8c8503ce22ca2aec8dd11ea23dc2a58615209615742ac88f90b6e15dc3b4875d103e239c21b83e88abb237447a854b0c1618fc785855d1e0a17043cb85ed0eba10dc40f88e69ab31814306860b11ea23f43e8802306960cfc6ac88fb1ca208342ae8ef704760ac418c831b05ca394c0de80d12096170467785a29ca705340aa80571ca5394615882f3048a051c09f804d090239426acc6050c1a152c30a8d5911ed3fc60db8ebb86360cba6acc5b30ac21d6c67387671ec615dc18481f905dd335e3b687ba91e347f4455863f0af623ec8fc91fb11fa23dc478860b0a96154c2aa856b11f2173417c88c519ae3c2c8948d591d753c2e46e84b3097223ac796918699af237447d88fd0c2a110c4738427240244a466b87830722435a478c8f711ba23ec8fc85711e1623c4473842723fe44a2478c34b0c2a1f440118efd06ce0dbc47584b920ca18c43cb879d0e5a1db47f8857711e20b448e688c49e170d2c47b88dd0c2a154447c91ff0c621e5c3ce87950e5a19bc67392011e16239a900c42721f13c2e77e88eb1fe223c42308f0aa3ff1f4401184b911d611641b883690c22460c85a51fd915647ec47e82f90c5623128fdd1fb0afa23d28fdd1fb0afe23ea8fdc8f70c6a1e442d9854d0ec21db433785611fba17741c788dca3f316cc47b51f59ec636ac79b504981ca0fe46b54e9b8a363a6a704c0e51c1137be02d8dee9fdf0fdc7df4e0d81e6018c0d48e0c9ea3022c14680d09a3f0ff419b838283b3096c12b81d90b3d345e0858fee98e7064c0944c4f81e614ec8c04c318aa6168244ec5bf0b41222e06e80708d1f0fd43474879880a070c6d7481d874a167a40bc06700ca0bb2409c1e71e6d203e15e83048fb704743ed47bd85f2204a311cf2f09dd031630380c900d2019c03280630032009c311862b018a1ef441182f70fd6132c0aa8f511a2e3cb419682450ade07d23dec0c50c56008c032806305f2207426581551ea206ac27b88090976347c6a640c780c6009400c8816818b03148f9910c818b189c31586230c26008c01280190966203c411888b10c22134062812500ce0194031814d0faa047461882d30652313a062c823018e0314034806505aa0b443de832518e51ef6430889d00ca018c01280190ae619143db87bd0e5a1d5c5c681ab0a721f541c78873823a11da407c023096618ac17c881d101235343cb879f0e5a1d5c407806500c6009400c81250f8a053408e81ab209214e41a58b9e902f04940a94023a3ea205c01184b30c563df4439806900ce019417682f31f920c2430788791e26464e27b87b2804718ac034806700ca006401180271d4a12b43079192a3ef18ec15e866aa3eb3df417c8872a3e7009400c81248ce319c431850bf8b7e3bc2753d0bf1d4d40ae1488f359eea09626c4c61b1e692a3613b902a862f063418b46bd85aa1af2539c63514e5189631a8a8c89af189426b47c78c6e1f1a26ec63909b92e5e02f8b96849b09346c44f6d80ba3db28d7c2d101cd464e315919305e644dc8d74da18ae63dc46d082069b5f15cc6d78fba9f8b0e7401f806e9d433f141cb8d190f42004c0028ea0a3e302045ca51ef8a2215128f6cd310bd947ae28b8544a3d303dc6e351e78382478a8f2c4d50901)) (q (ReplayFast.packedGroup 6 0x1a0c7b680130705394e4bb81e7144539462288ee109bd0b0629382c101a1296e31a863b14b53606196854499070af42a88c8298ef06fc19748318c7618dc4184c41812a04740bf4c3586d6477a605c4f710ed300e1d5914109bd0b0606182c0978f02541f04b939cee30d20aecc0b18ee05d4620415b82b605746c04b8f803600b40f744c598061312132c265178e2e3c12f8b92978f09841318bb8976f02d47334b91817e02340448e1884cb2e445db8265178d38f67958e8107d9387e01a8033059137e61b58fe51df9376631b87589b7b00cc2338d9b89e62fb42764d91811602347254d898966341a6b5c51b1c5535a67bd8ff90b4133a616a809a995314bc0c481b2936b13dc67449158776167a406c915136a07844ac456987c220342b4492185fa2482651cd750ac1326e7388ded1d0a3e2418f832123d123fe23688fe837306e42898542992f04744724c958a4639ea648c8fd023a2c52646cb1920722d32644c4b91911322e55e90391549322625d8b0c990f10fc1b948b981ca22e23a1c3ab0e8531ee15e8c7184960c1a636c61d0c6a0c2c6d64c67884e3c9a632c4f509d212c2631c2931f650d1e1a384e7079d318628d865898bf116c2408c3b89e63ff42764c0f9e3a40d2600c01f1c792f0602780a2977b0dac23f4bbb88363d725d9c6270a4a19625d8c0d904561cda5d7cff1063a3ed419781bd1dad2eb622c84ad8c5604dc256470589f2314a1b1c33507621c141b14bab88b23ba25d4c4510a9e0d742b083ab1bf12e9e02b847e90970c2c15f830285670acc10947f78bce40423bfc5b30c361dfa3fac43b07d11f4e045829123d11f2e20290288d6717342e8841b0cb11aa614882588ccf478c32c45cf8b9e05d40b88c0e8b9f30040bb8c7a898b13145ef458d987205cc62244c5988e05cc61d44bd97ba2f545ef840503860ccc1c88dae8703012c879424d94920bdc4b641b5910e079c40041018b16212a06cc03d0979026603083810e29010e0188d2c8077154c021400183563b9423e80d7007600040aa403b83563b9423e85430a92093406b80010a5206d435586a91b4619d433e803b0a0e126a021d1c51c1d00ee23e8543034e11ec01d8f2f09e500ee23e85490a86069c0818065083a11ec02b8043065e0a64262803b0b520a2c70787cb0fa618e47bf403b865e131407c81a70942019420684a3026e01040808e0f1bfa00dc15481cf088e0f441b580990b9e00ec06c44c5834e019420684c51a61010e23e854302061284032847b00ae023c19384a3120213142c68319052e0a4c0808037039e010c01d806d1952317c04b83991835010e02180d98cce2ef2021c04301b23f4c04b4667976a2f047b88bba8b1b3e248df44c5826e01f219fcf7504ad0b862098fb6849b09347724251867e0dda126c2e101ae00040b984c5035611f42a1832708f6015c184834b0a523ff43fa80650942040c3fb8bad18ca128c3198901175609346118bb10b1a2e9c11482508b1b15bc3e6425184e20a8436a86b300861b040e2825103d2163440786670ac109365d68d53039e2ea41228ba704461b04128891705f20932480cf751a591fde0b980d700761fdc1cc8c95045e01b433b86790d5a1b640d980ad054209841328c911d8a321a3fbc03b02e6035c64b822f00da19dc33c86ad0db206cc0568c608feb06ac0aa47379b360a82262c90103560cbc772847d0a86103404880f90bd6323422344bd845601b2235c6ad03650b8606b800103563b9423e85431ffa14a423582e118be19dc39c84bd02e6318a170c4c501ae00040b981ab1dca11f42a18ffd08f6015c294846b17660b840c381b30d561cdc25e473b861240ca170cbaf064e2eb463287f50fee0be4090815505fa25bc48882e505c20ba47498244898b035c000817303563b9423e85431ffa14a42358c63098a1cec39b87390db21aac33b81b3015a061c62f8baf064e2eb4632899f0542135c17b896e98cb09841328bab1d8a2e9a631c0d7176600ec03786770cf21ab436c81b3015a061c64d8327192e08bc630c2a104c209946498ec51911317e01d806e98bb079c3dd4c5b8a9616925f9c0b9019a111a5f8c409220924060d5890082c7059c00e816297df0afc1824bed8346059a5f5c059006e0da43e6498d85ca0cba000c1ab000203cc480c4c70a9122e613b8d69151909460e2825f04a112fe5ec8bd30d822f5a0b1c03306ed040601a803305920cf204dc1851bb204a2023c08304e2097c6b54001835613542a1800109d23ff465140018356040426a85491ab6086c2a1840d00c614a47838513027e011c4c6818303661abc36c80010476340c1218bef17da0cbc5f982731e860a8412f8bf0800306ac294898d030606cc35786d90d5219f434b86ab0e6e1a9c26a85490a86141c24d8f07027e045c2898f890202356c20e834b08d605cc25f83d108760dac04d8c8b013200040028a7302c622e448087910cde178c2ee829b1d5d24061208c649173240415e9097174112fe10d840d09ee018c22385d905620cbc1848f43097e31c45c18c6c897f12fc31788b918ce03646818c6091732e0c68184551172318a5c1c271054d26360d584d50a92011c2a18f07027e144c7c481011ab6086c20684f700c614a42358c5f17062fac6c484470bb20ac41978c5d06123d0c62d827104c2) (ReplayFast.packedGroup 6 0x2f4c0f4824317b209e40e1821b03f2066c91f82010d6e367c129924117d2162c358cf2b17c107a603180ef10362f5c13c8d0317a6070c0a58e9300f6050c5ee801b00722f347b082d5043e2f64100825f0d6e244435881e91e1a0d6c4894fa99f522f5411d8f409f5310445f0840b17c6105c1f9806301de066c9208be91f522f643d38e7d0486489c9144fa9850203bc6818be1010a2f9c5f1822301ca2f4c0e181f9028648fc5e682011ae63ea2920c2971cf2106401780d0a47f2f5416a91faa47b416c223523b86020592104c19100ba0b647e78da71b1e36e400882089f9f002c0068fcea4730a4c91bcd2117a9382e137828705122f545ed81c705b2382c104523584be08ac48852338bb2176c2258be2a0a306140c38221979a0b945ed41c5838a09e41108202a00303c45c4803d01ea2f4407c8be301a602ec0c2905117aa40048299234a003034c0788b8901ea2f448288bd5030a00f405d923317be400491ac2130432086c167806d0ce61a2c097523381ea2f440788b8901f22f8c0698ea0a0a70fdc1fc8bdf09322f9a828c18504f21be25ffc27104be2ec25c1c19303122f345e8814323f22e22096c0fd006600c4044829300ce084c10c821b059e2ffc5eb812d0d261b6473c90511a16392406985d905662e0c5ec4bff83420b7c14981d104b216645ff90531aad48c63458ce3059e0b940978bcca45f1be45ea522d891e2f92915c58904b148a60a58bdd07d60f545f28933873624ca80ac2812452389c80a8bd2a4531aec68c82d5025d3e0610d80f31caa3e02913c04b1f0146c639387231b2a46c2912c21b1a0601ec5e980212446087c5ea52239e823472910c06301e2034290fc2cf05ca48766c38bcca4370e5c1cc8be30a762f9290cc715001a080290bc0591c2715bc7095215830e09d438a5213830e020c13d80b30df638a4908c167179d483e2cd8258a417179407d5105810609ec6d346c38b1212fa19ec06701b201b45e98039039200fc01b833d17b908ce03083f5010a038c361838f072a47f45ee8be517ce013473e8bd9240e3e2438a86a70da206cc21582a7044608a45ea8bd30ade08ca7c4c18522091b0e071833700c20fd4042806324162f6490392090e321c9c6d38187031206140c18bdb17ce2f345e786c31e8a3e22361c08907ea17642ed8be91a161b0c2c483b509b205ba906c2e517a9482e20e83a51cfa0fac1ea80f10486340c03d893317a6007c10f8ff717a948266d18d1ea3fb02141c78bdd1cfa2f64903914117a2038c1fb806103121c548fe520784de09c41398bd717aa0744902c23b042547f68a08bd10a5e062407192029bbf09cc1fb806101ca106c20a8be717c202148fe8bd10312377a901c6a7036547fe0a38be4a3fb02141fb80612282347c6d18da7032647ee0a18bcca3f345045ec80e5045600f403886730e0e47ec5ea90b323f147ee8a08bd901ca08ac01e80710cf21b64339870723ea47e65f484151a3e2f828facbd90456039413b8e350bb63dec152906584be2f5a800c0bd006a34727f7c40320ca2f9a7eace0917aa03bc0a58e9317ca2f74139822305aa3f545e98e2717c63fbc386870f1a3235cc096801104013f5616a81c3201e400435f87111f7d38261e98be901de018c1bf82950476084c10b814b005a0b140a184af1a163be21e9c143179a47d45ec8fd517aa08ec0a18bcd23ea2f647ea8bd502962f9420280ef1d262f741c88fbf0e1a368c68c872707a60b3c1698bdb05263f1a1e9c063025a04bc07f81810322064c0448bdb17ce0a4c70680d117c6104c1e98e089fab09dc202821d0ae60b5410386bb0d7e34643888fd5025947d62028e7d17ba052c5f28fbf0e1a1c3c68c8d7323ea2f54140857305aa0824008812ca3eb03bc8fa82cf217147d60978191229d46fe6fe8bd51f0a12f28c3c0df00e1453e1958bdaa2830e5c1ca8b8902962f927e3cfc700f542e611b90b900f544a619a8e9317b93f5e0418fd6a20b12445e650e7810602145eb8be108123d0a10ec21d044a2f4c5c490d79a42389c5f14d218446348486b86d51519435e2b984051b4636e41c280151f7534868598b89050215cc1ca8be5028e2f3416a8a8d1a42081a859c0e50502089483ac3970f952fc61f18bf09c9b1034726506587fa0fdc5f08be3011a383282dc3e317b941160ca818d17ce13ac5e75035979a12845f346bd8d7a2f326fdcdfb1799345e0c281831a2d40ce1948bdb031a064468bcbcf1a2e2f32814c2531fcb33bc5eb4fd384562f4a119c2331c2538d65ec827701ca086c1cb87cb17aa176c11a8bd3007a38d40384099810206940328fb31712051c0a18be517a20e541c8818317c62f740798e271ab6103473e8f4317a6086c11d8bd917ae097c5ea827301c21b4c6c680990da13ece1cc8f8989222f927c2cd051f03087c5e94f7f8ae60ccc202838a94df034476b8e7b081a17b224fc63714dd124e1258f808917124c24586108933126424f8d529c5f12943084c59a3063c3a537c6390c7629ba1ecc3d318b20f5c5f143d387b20f4c5f048ab81be38bc4554f399e7205427aec185025d3d161fb8531072a10ca78ec0211a393c2e28a8e7a9def101c38a404f809e0492774c3d31156162c392871707613b86113807280af015c09248ab87a622aa749c04d00f539de13e8f448027)))) (q (q (q (ReplayFast.packedGroup 6 0x3340fd8d1d1e560ce45f08bdd010a00fc1138dee83f704ec5ea827f03fe07ec5ed91fb103506c61138fc0832f065c09a8bcc832f039c5f1819717a2038c1fb81b117b606845e791f102762f541398bd903622f6c0738be3032e2f441fb80e31d422e2409d8bd51a0a2f4c10f82d5040906c60738be3032e2f441fb80e31d422e2405c8d0303622f4a0cbc0e717c60fdc09d8bd50286065c0cd8b89179e2f6c06f87b49af734145e9446b88d61aea073c0e71712050c5e8813b17aa37745ec827301c235ea6eec0b90196090c6f04d7b82762f546ee8be7243a3874040800b179e067c0d08bcd17b635ec16c8e6a9bbb37740d38bcc9bbb068c5e781a917b604ec5ea82d91bba39ae348813b17aa039c5c48e27248538760738b891c4e2f4c09d8bd500be060405986871a3235cc7358e1d179939ae09d8bd5034a2f6c168900e9c3b039c5c48e2717a604ec5ea805f030235ec07f81a11cc62f6a6bdc13b17aa060473540e782762f540738bdb034a06845e68bcf1af634647234d7b81ce2f6c0d48be70342066c5e880db1af62f7c70e8bcf010204ec5ea805f030219dc6f28bd31fd602ca77bcbe91dee2f827f5c13b17aa032c13992449af7039c5ed81a1179e02040cd8bd101b606a45f381a5179a03fc09d8bd50302032c2018feb1fb234645ec86771bca3a5c5e940e782762f540c080cd017209fc0738bcd033e069c0cc8bcf17ce2f4404080db1af62f642f592470d4e06cc294844aa48f04ec5ea805f0302491a77bc3411cf135ee0738bcd03322f4406d819f179e02040d38be702762f540c080cd0172089492481b30a52112c09d8bd504fe017c0c085d90bca35ec5f48ef70da149260738bcd03322f4406d819f179e02040d38be702762f5413f805f03021a9c923c715243b100c70e8bde81cf04ec5ea82d904fe0604073921d17a2036c37c40e782762f543498d73044e04ec5ea82d90302032c65e80e701ba2f4c922ce9717b148fe2f4844aa3f735e40394f3fa41e2f8270ec3ff0d6104ee09d8f3f1c393f1e07080dd1f532f440a18b889e7f3ea479f868b02763f1c5ed82351712229c5e94fc7830206940d091fb17993cfe3398f3f1f522e22369c27104be1b4a7d4c23b02753cfe09d8239046a2f645e980dd01b1387611c8bd898a72f7467e8bde903706940d0881a914f037413a8bb104be3f9209dc8a702762e240998fc682773cfc453819917a2036c02d81a717ce06945ed8c53030202e4065806d0cf219d436c813b042235640e48bd717a638748828bd9080e0fe415b8be90bd22f8a09dc13b114d3cfe065803d17a6072410948a79e7e3ea45e68c530302032c5c488a701b604bc68c867700da40a601e8b7f9ee62f4a453d02917a2066c5ed8197179e314c5bf81d117ae0c044538eed02fd47ee07f812a9f8f02e40658fc698a7314c10d8f3f8172032c79f4c5381962e247b98c52a053032c10950118e9a1c327eacbdf091e2f9a74ac6730d163a527d4c2cf0196085a7aecd9701063dec5eb4f3b835608c41974e618b420d1a708c07b171132a67bc8c53845a2f4a612c0df19512e5610d841d047608e411a8b8917b230945e9803d172a2f7c1cb91870ce619dc6e086ad18a647e420d8bd119522f9a629cbd9052a17442c49028972b00f420e841919f62e545ee8589073a461c3398dc10e02094c5eb901117c20f641fa833507612e5614a84190ba11bae11d922287a706c45ed83f7040a2f5414983d304763cfa1e9c20517aa050c5e880e3030a01840788bd9008e2f5c189c23b1ef508160a18bd101c6018c102857317d208cc5f083d301e22f641398313201d0f4e20a808d052e03440d08bcf010238445ca8bd704e61fdc5ec420583860814189ce610d7508de0d88bdb0436087c1148bd517b20a4c0788f3e8363050c5e8818500c20f4c5f183f701c6398c5ea81b1043608a45ec80f1050e3cfa0d8c06102862f440c283f701c6398c5ea82d31cc23cec3498d950dfa1bac355910505fe06cc0d88bd70a5e07441898081016609d41418bd917d208dc8bf431382fa1a7467386ed1d7e0c44189828318a53cee0a18f5d17a139860a18bd1030a3982731c2d30386087c13f82011c131aec6dc8d191b4e002c09443d385a6050c5e8818507a62f540e1821f04fe398a1e9c14306120cbc2f58f3a854708dc19741e985a62f320a1c0ef02862f7c1e981e917d22f6c1518bd90486397a0a1c0ef02862f5411d814ba446008403d414381de340c5e9814b04363ea45ed91af0d7634641688143179a377e5ed8191025d052e7d48bdb03f203bc0a58e9300f62f945ee81430042489c5e682ed1cf20b640c88be9123a0e6c80a8be2854738245ea82a31fa907a61e98be9247e2f548fd824317b207a42078ddf17c547ee1958bd91fab3f548fd5243a01e2f4a91fc0ef247e490611d807aa47f08ec00f91aa9f533ea40f452299a3a0ce45ee47d39cf22fa2151c0ef1a062f4c10d91af1b721b5435d8d1904862f64168827f07a62fa41518bd70fa648760cb8199103748745e747d38522022c07780630fa62f8c6ef80d085470f4c0778d0317a62dfc12f82a30542039460241e981de340c5e981c303f2018c0cd881b17ae09e40f4821b247e080435d8d1924522f7c1e98be9052e0344044807d179e04dc90e522980c603bc40d8bd71a06) (ReplayFast.packedGroup 6 0x2cc6d38d730e9a368c6d28bdf0ae60e2c00a86849b4b042c5e7818d0066128424a8be717ca19047b28e8117c535fe086810b080e10145f38d2317bd346e34386fd1c512b7611c8e34856704e4159488ba4560ed2159c0310431029e11a8bd2808709bc018804304320b1c167888b17d20acc02180a704de00c4109821b04722f64138827517ae2f6c2cc82e505ce18445e68113179e2b7411d8b8895bb40a46f9488b808609bc01882770cd32f64175c23904250ace02182b317d209f43818bd68567010c13780fd00620acc2078419083610545f18bdf17ce2f8410c82cf09fe0bac5e68c731a36347a175c031008609bc10c810f05d60b945ed902b111513fe1cb91fd17110ace021826f004a00ac01880ab01a209645eb827117b20acc2e8404397aa09fc5ed827900862f5a245c4150b2e3daa0eac49917ce074c0ea848b17ca074401a801f1a3a2fa45eb827d0106037c05e841117c2169c2c584ff24822e2227fc52b07f6016c1d08ac11bda3a446fa8add156e10cc27f86689adf017402f920d1799340e1fd840508022f8c5ef8be1011a1e8a674cbd101a62f640c282cf052a02ac5cb81291a3219dc627c0d916fd2e5e07e816701fd222e13d8bd6906f037c037839707422f7c5f28ff90915206e1fd82831b4d1d4602f808301be089c1688e011b723d9c8828be703222f342488e3b17c91c961428e968e4708944454695883202ac145922100361e9a280cbd503862f7c7dd86bf1b7235cc3888405050215cc02f814317a23dfc1c5838917ba003c026850117ce065c5f180df072a1a1c7c48be48a03050c5e881891b4e034c070807b04862f6225ec28b1b8d0ebe202806104fa020c1d7819508d70d0c5ed43af872e037c202806104fa020c38a8673075e15cc5ea8f7917a600f46548070875f020c13e840500c2037c34487111e910d1e06f8061028639f45e88bdd03120e3c6d2434381be0cac5e881891afe30920ffc1ff17aa0c4e1438239056d07fe0ff8b8907ee037c03080ab0ae62fa420d828b0ba239242c48bdb062637fc0688bd70112071c6e18bce862709fc0328bcd03221be20ffc0ab0286090c5e88bb704662f842098dfd24422f5414581fe808f050c5e8823317c2104c04680ab008e2f640788dfd0bce2f540ffc57317d1011e02381fb83f608a45e941fb9a0602ec7b9822317a9011e90385d902862f447c483f701be01840238bd31a0602ec0a38f73179a2f5415382d50daa1b446dc9218808f481c2ec814317a208cc5f083f701be0184031804703fe2f5c0fd8be90ae60c4c5ea41fb8176104c2cd9185068e193479a4047882602341fb80df00c202ac06881fb17aa15cc5f48291008e2f5a0fdc0ab1ea20a545eb8be90106097c897419782762f7c0a18bd1081a03cc0cb8be51f1214ec2258e270bd62f4c5ec822902862f442f58bd901c217945f48277080a389c5e985d901e6018403180ab03f62f547a88bd703ff020c12f8db083f717ac5ec85e517d209dc7138bd301e607ea0cbc0f3081a04ec5ef80630156389c5e9819717b2090c73e8bb717ba03446fe833307220a2c5ea8be91f0221e20cbce2717a603cc206813b17be050c5e880e1240e065c6ad821b04762f540fd8be91c9a17945ed844b030e46bc294846a83f7050c5e881c301c2018c0558fbb0d7636e435686d50da60a9c5eb92331e8614a45ed81870365065e14c8e2717a603cc206813b0286018c055819717c20234068822903f62fa425e8293065d07ee0a182991c9a0cba0cfcf6d0705065e09d8bdf17ba0e44903814317a203847138bd301e6103403180ab0452065c7a8823b17ae097c488419797be0ff4042806102862f445ea84bd17d239345ed81871ade46ba09dc143234e0ce41a08181027612840a8418180421e9c5ec920702862f44070834117c2021419c8bdd00662f8c1f583d907ea123c5f28531073610bc41b87250e461c5c38a9215075e060c5ed84d923762f3a09dc3ef189d039e6b98d3881c7050c5e88bcd030a4052055c18102762f540738be301be02ac0718b8902862f440cb8be7034e06a40d18bcd17b62f3c07f827f05b202046c7841f0135065e0738be301c62e240a18bd10a5e0fe406f813b17aa017c0c08197179a06940cf8bdb179e09fc0408d7c832f039c5f183f901c62e240a18bd101be065c5ef813b17aa07ec0d08bdb04fe0b647958be1010a365a0fdc13b17aa038c5c48bcf01ce2f8c0a18bd10a5e0fe40cb8bdf0302391c34a87511e562f8426d850081c702ac0738be3032e2f7c066839d245102ae0738be301560fe45f3819717be48b409d8bd501ce2f8c05583f917ce06a45ed81a7179a0b640ce8bd1034603fc06f8531013502ae0738be301be038c5e880ab17b606945e681a917ce14bc0d080ff027633a45ea40ab81ce2f8c06f81fb0156038c5e8813b17aa017c0c0827f01661ab40ff8bcd034e08165f3852f036507fe09d8bd501ce2f8c06f827f041102ae0738be301be04ec5ea808101562f3c0cf81a1179a08245ed4199892a2f32071c0e717c6037c09d8bd50302050c0cc819b17122f3482b8bda81bf037c0718fa883f707ec5c4814317a2065c5ef80e717c604ec5ea80cd1a3a3cac19c834317c20fac04283d5026a2f345cb8bdb034206a45e784f517ce136c54b41fb832e2f7c09d8bd50302)) (q (ReplayFast.packedGroup 6 0x16242c5813989b20f3c5f040b38166060c5ef40b381fa042c5e7809902722f541498bdb051a2f5c18080dd1f8e0204021818d1712016c20280b30d32059426c86fb045e0a6418a88b90c7e19045f1832f19ee2f9a0c6c09902722f54149814319a104e604c80bb003a04e410d82251c2104e67e3813917ce101c0c6423d9f8e15cc7e190d717a5063606e805f02162f3c04080431b4e368c3438d7303062f7c2b98fbb002a0e2a0c1c099019e0e3209cc139080a371a09cc05f1f8e037404c810b179e020402186871ae604e45ed80dd02162f3c04084a117be15cc7f44139851e2f5c0e38fbb1b8d037604c80cf0176042c5e78043004a00ac052818f030606345f38bd117b6342c0a18f6105262fa45c48bd917aa08942508bdf1f661f2a04cc0dd01320e345ef409982722f841748be9047a00ac01280ab01ba034406982d717b60acc5ea805f02162f3c040810f008600cc2b98405070a2f440c186870132191c3a78ddd059e16242de863f064904e61748be9047a00ac01280ab01ba034406982b317aa017c0858bcf0102010c0188401027218fc16d8bdf0ae60e145e881830d0e3f5c3a78bd7245616f21c2c0d302863d348a087cb17110b6e09c863f05d22fa4200802b004a02ac06e80d101a60acc5ea805f02162f3c040810d0086348c5f3818f05b504e605582d702722f6a174c0ab05ae2f6c174813982720c9204cc05f01021a1c47d8d7301310ba601580250156037406880d305ae2f6c1598bd500be042c5e78081021e043402180330c7e193c329861117ce063c1c28be107fe0b6e26d80b30e9a141211ec0dd006608f468e8bde847b00ac05580dd05662f5411e8be9043a2f649108316847b00cc085810d021e03740158025015603441598bd5198a034c16b8bdb00be2f3c040804305b61844174865317ce063c05986890e9a1c6c11e8be1070b165c6ee42e98baa179c1118bd885b7193c1748324847b063c19b84db076a16248d4863f0a09037616b8bdb05662f5402f810b179e0204021802b017a0fcc06e823d05b62f7c26e8be91c4a106c20a85b917c50b6e11e821b05662f5406e82db17ae0fcc05e805f02162f3c0408043082e104420c8be717c22fa40c784db0d121c6c6af9129062f089c5c4423d85662f5406e82db17ae0fcc02f810b179e02040878043047a2f7c20b841108322f9c27a8be117d2063c26d858b0d0e1a241d98d730e36254c70083170afa0be45a0423d847a2f8c1598bd501ba0b6c5eb83f300be042c5e7808100860e145f4841b082a16e65f38be1031e13fc9048da6870b071c1f9810b179e010c7dd85730d7e3f5c388818f070a2f9c19b841317c108f606e82db17ae0fcc05e82d717b60acc5ea810b179e010c015840b1c4a10345ef8be917ce15cc0c78fd681bb0b5c5ed82b317aa042c08780df0e162f8c5f4840b081a10245ef84f509ba08f45c480dd01b62f641958bd0847b2f3c06f8be308122f842068be709b62fa40a18bd101c22f645ea80df17c6102c5ef857312a208f42808bd289bb08745ec82271f0a2e2216dc3f305662f540858bcf00860b6c0c7818317ce2f4420d8417081a050c5f48bdf17c62e242b9914103610b6e1f982d717b60acc5ea805f02162f3c04080430d0e369c3448d731b461c6c16d8be909ba1044209840917be2f9c5f18573070a00541998fbb17ba08745ec8e7d06862e221c2c3f3070a1e4c1ca91ff171113760858bcf0102010c1f982b317aa017c344871b05b600c412c83b397c22fa41f980810086017c344871b1b4e368c343874f0b123bc418b84db17ce105c2068bdf17c615cc19b85b9070a109c1d8431787e600cc00e83b507660cd41e8837717b90b6e1f980310832106c20a8bdf17ce2f8426d833711150b5e1598bd500be042c5e78081008603f4018818d0d0a1c2c36b869905ae0fcc20c841b082a1a245ef8be717c21c6c26d8fad066e0c046bf83b485af00ac01280ab01a21b5c34c86850e16042c5e7818d05662f54087810d01fa00cc0188cc51c3a0b5c5f08db104b234345eb84d924750b5e01986851c3a1c2c0858bcf031a0acc5ea810d021e00ac01280ab01a2331436b86fb0d3203f40188da504b2175c5eb863f0c9a0c0418b861102ca0b6c16b854b09b9369602f8589094618442cc8da49c3b1a14385810b179e0204021818d05662f5402f8033021a043c01580250156034466286890e361b5c34c80fd00622f9c70e8be109b63eb41808bd704b216642c48611076a0cdc2528bde9c3b2f3c6d88ddd89de0f3a6d8c05f0b12166c6d2d16d17ad33166628be708060ffc5ef8be10917122c7174cc589422f7c1fb8be3198a0ff45f04cc59b6210fc66284a30c211b5e342870b02162f3c0c682b317aa017c0408043006602cc6d28be70dae0fdc6e3c4a117bd1b5e019810d021e1a140858bcf031a020402182b317aa017c38580b30056009405583f301a236945f386d717c6383c0798bd91712089415385d91cf22f7c1fe8db117c1370e9078bd69b6317442ea85970c9a18426d2c4031cf22f7a385c025005602ac06980df01a2103c5f1468582162f3c1598bd5004a00ac0558be90d0a034c06f80d117c6102c206840917be2f9c5f084db0e1535fe2c4825917ad1c2e7b890110e151a165f4810b179e06341598bd500be02040218d7f0d0e) (ReplayFast.packedGroup 6 0x4b609680a502162f9c087818317be050c8a08b8904120b5e388867b00e508260c18bdf2282039c5f4810b17ce04b40a18b8901322f34021805d014a043c2dc8e391a3e40cc5f0412d81ce2fa40968bd502162f9c012802b04122f440a18bbb171208945ec4209814a039c5f485b902162f9c0878099179a010c07e8115830a1a0a073c10b17ce029408780b3179e060c5ef8099179a010c07e8025005602ac0738bd91c2a2f8c08a8bd1030a3a845c4922108262f840428682822b02940858be701ce2f6404c8bcd025a2f54087804303062f7c2b98209229d039e0c18bdf025a2f542b9810b17ce02940878099179a010c012802b043a04540c28bd102863a8c5c490b317c502960968bd503062f7c04c8bcd00860ba4052831517d215cc1048bdb05120a3c5ec8bd7043a48e46c68be30d7e1c447b88f7f17c2126c5ee40a5819e04b45ea810b17ce060c5ef8099179a03f405280df1f8e2f8c5ec82d705160a140948be917ae1a4c2b980e6862b04b45ea8099179a010c07e829705222f6c5eb819105b2381a174c12d17aa042c5f380b3179e02645e6804301fa13ac5f0808505d20c545f4829717b606446fb431585d202cc5e7810b17ce13ac5f084d9025a2f540c18bdf01322f34021857304121c245ed858b051e2f5a174c0cf02162f9c04c8bcd01fa029406f8fc717c62f6416b828b050a04a45f48bd70d1a1c5c0598bcf03062f7c26c84eb1a8a2f82096c12d050e2f647e38099179a0a4c5ed8191051a2f5c04183b2825b042c5f380b3179e02645e6804301fa00c408782e917d216e410c82cf1b1e06440968bda85d30ba418a8b8903062f7c0188add04250c56018920485d3042c5f3810f01322f34012802b01562f8c751840d17a203440c280f31712042c5f380b3179e060c5ef8099179a010c07e86830cfe02141c98be117ba13ac24d410f804a00ac05580d301be03442068be28217042c17482cf0062043c5ea82eb85260862174c10f17aa042c1498099179a064c0598bcf0226044402180fd00620ba46c78083010a2f5c5f0870304321674173861085d300c47e386688217043c5ea803105d62f6c07e8099179a042c6398d95021e2f540c980b3179e044402e8031220a2f5c1468f0f0431043e18a82e917b2060c5ef848b17d215cc0878099179a064c02180fd09ba3f3c6c7410f81322f3407e828505122f5c5ed82d9021e31ca245c2e917b20a2c2dc848a8b7b453c5e845b98062020c0428f3f17ad122e1748bd905161c2c04c8bcd03260ece02180fd0d050ba604c8bcd0326010c07e8fc705d22fa43418031010602145eb8be1071b166c35442e99f8e02645e6819303062f7c021823d8ae6087408a416583261be208aceb111f20e2a059c0b3047a2fa42458bd501322f340c58043005602ac145870b022a488437c8b88822b08f45f48099179a062c040818317be017402183f3082a106c207868917c22f9c5f18711066e13fc1c140b381322f342458bd505aa2f64059848b17aa060c5ef8099179a009401580ab022a2f6c0b283f307ee3fbc0688f4d17121e6c5e8416597b23f1c1d9411581663f1c2458bd501322f343da818317be02645e68025005602ac1f983f701a22f8c0798f4d17123f7c5e840b39f8e08f45f4848b17aa02640ac8115179a062c0c18bdf01fa00cc05580cf052e0a445ed8bd705b20c04059838d02ca100c1fe83f709b22f9c5f08be3079e172c6e284651b7d08f62458bd501322f340c5808103062f7c0218573080a16f42eb8bd91f8e08f42dc8b8905b20ba45ed45d78b7a060c5ef848b17aa15cc04c8bcd050a382c5eb45bd83062f7c2458bd50ae602645e685bd05aa13722dec099179a122c5ea82d50b73060c5ef8405076702641d98bcc89bb060c5ef8099179a03f4012802b0156034c06f80d117c610342048be70f5e2f82245c03109160bae7e38bd9050e0baa245c48b01322f3426e828d05262f5c5ed82d3071913760408099179a062c021848b01fa00c410c82cf1b1d122e0c18bdf01322f34012802b006202ac1f9840508060fdc5f48be717c60a548f48e0f043203440798ce917110ece0c58043010203f46c7438d81322f34040818b0086017468d438588162f8a18ac09905aa2f32174c289051e2f645eb8fc7044a3f5a16dc22717a90b5e04c8bcd004a00ac05582d6830700cc0c18d1c85af396407c8bdb1bfa0b645ea42b38bb2176c7248be883d300fc06f88ab08622f841e88f288307060c1678099179a00c40678219031b0b545ea4183871a105c5f38099179a0fcc0c9840b17c6037c07e804308222f840428d8e82733f1c7e29228821f1a4469c410b813207a206ec219059e361a059c69b0dfa3a1a04cc04301fa00cc085810d021e2f3c040809901ba02cc5f4828b052e0a4414a8bd917b62f5c5ea8fc70602017c09c8bdf09422f9c2458be11f5a0ffc6c14139813202cc5f4828b17b20a545ea8223052e2f6c1488bd71cba02640598be9052a2f5402f810b179e0a5c5ed829117ae0c040e3828b17b23f1c06e80cf0102010c07e80330d6e36e46cf86971b4e09540b283fd0b1204e2059c18d0d6e02640598bd9050e2f541448bdb050a2f5c0c18bdf05a21ec20c6c10b179e02640598bd905122f6c1428bd706020a1c5ea81c701ba033c02180fd0066367c34b825502ca))) (q (q (ReplayFast.packedGroup 6 0x2f340a18bd1032e2f9c203818517be0d0400f804d1eda2f747bf8bd504763d74167821480bf47fc02f8be301fe2fa4079819717ce101c0308e2717a6050c5e88063015614b41a3840b07222f6411481b30d5e1a9c36c87490da6140c5eb86411e862f6a1c8c40b1e3a1e9a1a3c14317a2017c5f1819717ce14b407f8be9080e01845ef8341009a2f747df83910e1a1ab439c81b309862f6431682430bd6161a0d9cfc703650d0607f8be91c4e2f4c079807b043608ec280406182862f440c4819717cd017e0a18bd100be06245f384a117be08cc68b8be080bf02ac02f8bd9048639f40788bb700c204e41a08be917ce124420984a117ca46fc6bd406182862f445f0823317be12540308be4868313dc02f8bd91cfa2f740a18243176e0f4c20e80ab02722fa41a384950f4e0d045f2854724460e6c49b922717a90d1e1fc84f700be2f6473e8bdd07a6037c20e814317be0e3c19983830e1a368c3a687270a0610cc2d985b5068e051c2a3884282731054145922080c32f8420e805f17b2090c73e80f117ba0fac1ea92251265017e1e980df00c22f7c09d8be707f2050c5e881b30d4e1d2409d8be7240e0a6409b84a5093a140c31f81390e2a017c5ea832f0476318a09cc08301022f5c5e78dcb065d0186030839523fd01860a18bd107ee01841e9920701be04e40078d7c87a7050c5e8852f0a62122a09cc14317a20fdc09c80df0d5606ca0cfc185033d07ee11d837f028e2f341e98bd91e8207ec24c43d381e2341485c8bd3059e08dc1e9449997be48dc0a18bd104662f8404685db04ee16a403183f700c2037c20e80ab04762a3436c8147179a061434391ed0fd107a65ef8bd504e6018406f83f31a422fa420a841b17c22f9c042833709fe07a40c48bd102862e2416b8d1e856706245e8422185322fa420a8be108362f9c27f8337010a018406f83f3039207445e98bd704e22e0c0f4cda70273368c1c1412f832606541104115822a106411c81d50425045625e80ab02290376055841701ba0a1c25e811481bb123c5f283a1082e016c5ec84a109322f3409c86730cf619d4345872909d6086c2cb821901ba0b3c5e7812f015e06445ed82b303d248a22cbc0df05260a3414a8bdb17ae2fa40c88083103513ae10a8213059e0a4c6ef40dba0a2036c167805b008602ac2758bd92426165c5f18ca91b3a0fdc1fc8fd517c9165e07c80ab07e602cc6fe44eb85321cea26ecbd9045e41441678fc7008602ac045873b17b60b9417382df179a0cf4339868b172e04a225ec4bd0472406a269ce8f17cd12f67bc8bd3007a03d45e880f917c6016c06980bb20a208b403682390cea084c7bd905317ae4414800822089172f942488be688932ffc5eb43b383a60b8c10c439f844a3f1c33a8072862b0ce47e384330bb61f4a174cbdd007e0e8411282b311561ac2150cbcd032237ea104c399073e314a071c0e317a9060e2a98570824f00f413b8fc70f9601c45ea867300ce3704055827704a61f2c5eb8f5117a9043e1a2857082170a5463540ff81fe1794207841d02163d340798b89021e049c096cbd917a22e245ea812d179a09cc7e38e8f17ce1254268921d03122f7c33f83930b0e16045ee814f8ade0912096c2d50f35049e085841d1e9a03cc0ab410f97b208bc05d8fc71ee617445e98589097e338c67488a70441042e5ec85e5081e02ac0858be5021e443406885d50ba2341c224410f9f8e09bc14b8291052a2f6c5eb8bd505a2088c7008db91b0a1b5433982a104be2f4c7138b8900e60e7c1cc8bdd1c5a2f7a085c5e5081e112c2238bd91f8e02ac29d853f17ce2f4490e818902162f5402f8223021e049c14b829117b62f5c1688dbb2209049e2e8812701a1043e03180650d7a2e22085cbd91f8e02ac033829518d63d4411a85d104361b0a07fc0ab081e03e4145811517aa3a7c2f280ff088e112c29d853f17ce2f440c4810f1712042c5e68065014a049e6c88f9b09a6160208ac23918d5043e91082431ccd042e06d8227197a0c9c5ed40ffa21a103c2f28d011a0e3a7c05584490149039e6e085a901560a4c07f8bd70b16039c5ef8f7317a6094c5ec8239042600b40ea87a317c503fe20080ff17b208e47bd40ff810a010c7e38ce305ca35bc5e68715031603f676d8bce81cf0a4c6e0858b01ce094c5bf40e78e02351426c8bd904721a2c02180ab2036355c90f8bce8163355c5e740a98e0e347a052c0f9097902665c480a9015e02c405280b3015602641458e0e8167010c016801b005e02345f083fd1f722f7a052c067245d02665e88b8917b202641f980ab01a202945ea80b319d22e2405480b11e762f4c5d88ce320c902ce5e88b89014a2f5404c81270ca602cc07388b517c20ff45ef848f029d039e0558653013202a402180ff0f420c9468c82df05ce19dc117833c816702ac75b8e48814b02a405780b10df1026614a829717aa3f7c5ed4043815600ac012803301322f340c18bdf01662f3c088811300860fcc202840307fa0fdc5f48be717c22f8c27583cf078e165c308864d19ee22d45e8843d052a0a2c14b8bd517b22f6c0cb8fdf1711010e0598bcf01322f3402180fd004a00ac055810b17ce02940738be90b72106c068810f17c63d3470a8bd11fda2f62087c0a502162f9c0738be90b72043c04c8bcd008603f4096811517a1) (ReplayFast.packedGroup 6 0x4c5c48f7301ba2f4c5f3803d04560fe402e8be903aa09dc2ed8219032e0b3c0978be51e562f8404286650331017605584190271001e0098b8917b2001c02e8be300be2f54143811480bf004c5c4822700ba2f8c5ec800700d204ac0098b890156017c5e9810117ae36346c286730216037c5f0808d01a20a2c1448be917b60fec3a840df80be2f4c0808bd717b204ac6c68d850ce6042c06f805d17c6001c0348013171202ac1fa875117b60a243f280d0821709e4041805d17c62f6400380131712016c1f984170ea211ac5f3410181be01745f18bd9000e01a40098b89015637fc09d81f3082217645ee8be1007e0e74455405f80ba2f8c5ec800700d204ac0098b890156017a06fc05d17c62f6400380690256004c5c480ab043608fc11c8bd317aa017e02f86731b0a07147de8bd717d210646ff405f80262e2406f8de480bb2f6405580070816067c5ea85eb000e102c07f8be9015601a46ff8bd704fa04ac02f805d056d017e0e38013171202ac10d823f0552080c5e987a31b0a00f40448673179e3fec35c85bc800f04ac0098b8917be001c02f80ff0bd62fa40d88bd5050207ec02e8e97056e2f4c10d803d0386042c10181011b0a2f443398ffa80bb0a145eb828917b6004c5c480430156059c113805c83f70cdc199923d17c106c600380ab033f08e41438c6a82cb0f8c223410b880a36bc43c81c717a61c945eb410180262e241cc844b0a7e2f9202fc00717be04ac0558be300be2f840808bd7011637f45ea8013171237c4388867b072e037c7704101848e017c5f08bdf00262e245f18397000e02ac0b28bd504723fe40858dfd0b4e04045f441658256004c5c48df10e1e35cc1138d8c80bf2f8c00380ab011a37f45ea8bdf0256017c5f4828b01a2009c6e183f700262e241cb80df04f206c209dc285056d017e0098b890502089c0098b8901be41d201cc013062d001e0098b89000e08b41138bd31ef22f52003c12b17be004c5c4813b17c6037c1cb8007082a2f8416b8df0800f0fcc5ef8013171204ac09d8be301be0e5c32f800717d23eec5ea803917c2104c5f383af1fc900e61f98bdf0256004c5c4813b17c60e5c06f80070cbe2fa47dd8bd500be37c46d1871106261c9c33d85d9028610c401c803d07aa384c5e9413b8256017c0678de080bf004c5c4821b047e08e45e98bd5007a04ec5f48fbd0d7e361438886730286017c5f14143872e461a09dc013171200f407f8e0517c504ae095813b17bd04ae0958be31eb233f479583ee8257004c5c48143047e2f4c01e821b02562f5406f819f07e6105c208841917ce2f845f482811d3a07ec1d08be5092a05945e641fb810a037c0098b89008602ac6f780b1831e02c20cfc0131712050c11f8bd3007a04ac5ea821b015633ec5ee839d230e19cc6c291af17b60a2409c413b82562f540a182a902762f8c1588013171208fc5e9803d04360e5c0ff918717ce19cc33b8d850d5a46bc61285bc832f0e842958e6f230d06062c5841d080200fc1ce83d9066a0d8c774855f1c85050e0958bd5028617642f385eb055a2fa45f182810ae62f7c06f80ab1a06004c5c4805b02723cac20b8be117ce02141a18bdb0c82065434486ff0b7639dc2c491cb17ad050e0958bd51cbe0adc5f480cf05120a142b98bd717be33ec5ee85870b0634747958d3b1c960cc45f0814317c60fbc7ac41438802004c5c480df073a37d4774413980d204e4068413b815603fc5f4857317be102c3d18139805e3472095c239050e04ac6f08be2825708e47bd8bd7015604e45f4828718d604ac5ef801317123fe41cb83af17ce104c2d28be10b16004c5c48f7917a608e4116893c827308e472f412b850e004c5c481150709038e6a982128137097c152406184ee369a02fc4091ee22f8202ec6b9179d011e45c8be88027050c5e8805f179a01740c2806117c6037c009821b048608ec1208bd917aa2f4c90382d5201e1aec6dc8d731a321ab436a812903660a9c00584230d0d004e0308be301be050c5e8805f179a061402e80e317b2481c04d8be900262f7c73c8f2b03022f845f38f690a5e480a009c14317a2017c5e6806117c6037c0718bd9240e0fdc0c280470026365c1c782cf17ba3a4c05d82170319011e0718bd9240e017c5e6806117c60fdc0a18bd1030a037c7b6813917ca026c5f4823317c21054041800b001e2f5c095838b0522166c6ca85d10d56011c102413987ee06141ca8139001e004a04dc0e317b2481c0308be301be050c5e8805f179a061402e83fb0bb6026c5ef813b17ca46c47a2413b97be01845f181fb17aa08740f4849882730e540cf409b80c22f8c1fd80e317b2481c06f814317a2017c5e6818500ba04ec5f3852f03661abc35386d90e2a2a34041800b04462f5c04d8bd5059e3562071c14317a22edc0308be301be017c5e6818500ba03c40718be907f6341403d8bd30042054409c8bdf24462f5416a82811c12403a09cc06117c6017c5e6837f03f608dc28040e380c22f8c0a18bd101561a5409c8bdf04662f82030c05f028605440308bd9048617ac268858680c303fc5f4805f179a050c5e880f3032e2f9c2038e2717a6061402e806301563f1c903806101c608ec5ea82d5201e398c6dc8bdb21ce369a071c0ff17d2017c079807b0042488c0714061a40e3f1c07f8be900be)) (q (ReplayFast.packedGroup 6 0x545f183f90a5610bc219831507aa176c77b401580122f7c2508be7092a2f945ec800701ee2f440c4852d036500265ec800d17aa09cc0098b89044a011c33987071b0a002402e809b040600541c3405d8026001c0de80fa8013011c3398bd9001a2f54139801317120e5c1cc8be317ca026c248800917cd011e0098b8917b200345ea8225000e034c06c806d00e62f4c01f839707322f745f18f4d17ca04b42b784cb190d003e11a8210801b04dc0098b8917b2001c06980bb1ee6338c2248bd28013100c383800701a6004c5c4805b07120e2c1cb800f1e9a0acc38a4007801a00245ef8007082e2f9c0c980711799001e0238bdb001a029c5f1800917be004c5c4800700ba2f540388bcd03262f9c2478be519f60ba2038c0a717c601c40048bdf00ba2f540038fc700262e2424a84a117ca2f9c1d0852b1e560e7c5f08727085e0c541ea4047801a00240548bde801b029c5f1807100122f7c034800700ba2f541398013171208947e380ab008e2f5c0598bdd007e0e740588def0ce602140068d8517c208042088f4305a22f6a059c00917be0ce40048bdf1a3a004c5c4805b000e3f1c02e8bd504e600245ef841117c2089420b8be71ed21b440538be308323cf45f44047814e2f8c038800917be001c02e8bd504e6004c5c482251f8e016c0418da70cea02c45ee83391cf2011a058c03f073a461a053c0ff00122f7c0098b89000e01745ea82251f8e33f45ee803f014e38cc38c40a780122f7c2058d1d0662029c5f08be9015601a406d80b31e862f5c2c580710086357c1d884d907a2390406f80b117cd037e250853d18f9036e003805d17aa09cc7e380a717c202140098b8900b601c40048bdf044a33f45ee803f1acd02ce5ed80a98322065481a40a78012022e7958bde80e300245ef807117d21004358407181162f9c003805d17aa09cc7e380131712089403882a117b600245ef80690166342a045c00700ba2f541398fc700262e24112807105422f6c0048bdf00d202ac1fc840707fe2f8c5f48be1052e3662038c00917be128490e8be6801301c402e8bd500122f8c04d800704e6004c5c482251f8e3f041cc8be50116029c5e68491028a0acc5f340a7814e01740c640a780122f8c0098b89000e3f1c02e8bd504e6089404d80ff17d23f041c98bdd040e1afc37f8da117c210245f881650b1239a204dc57300bd022e045807187fa100c5f0807117cd022e0048be3000e01745ea82731f8e08f402f407180122f8c2068013171201c41c9921b20b61112038c00917c6001c02e8bd504e6004c5c482251f8e1f2c02fc0ff17d100261bf800700ba2f541398013171208947e380ab216607a41cb83f717d200245eb808b052203440328bcd00e21f0402f40718322026c5ed400980ba2f540098b89000e089413983f7072e42cc5f4837f03d2071c0048bdb052e01c404d8bcd1ce602240468bcf17c2063c19b8be70ca646a41cf85890d8a1c6412a81610769026e14b80ab03162f3c0448fe701a101c602e8bd501060fdc0098b89072e001c13982251f8e017e02d8e38801301745ea81c707ee004c5c48397000e01745ea8273044a017c10086bf1b0a19cc39180091d05017e02e82d117a901760098b89000e3f1c02e826f052a2fa41468bd700be2f8c0538bdf072e01c45e982991c6a485c5ee803f045e004c04d8b88814f017c5f1805d051a2f5c14a8be904de033c0038fc700262e2467d8bdd1e5600fc1ce8be1014e060204dc1430cf21b645464071807a08ac12f873700e1017e02e828d17ae020c1498bdb052a2fa4137800700262e2402f8bdf1d023cac1a28be10802162c04d8235202e0b3c89b82e3179a0644332409b97ae3f1c0098b8917a608ac360405f80ba0a345eb808305262f6c14a8be904de001c7e380131712016c202809b00be2f845f8833b07c6126c2c48c3106ee411402c868717a61b1c129405f80ba0a345eb829517d2001c7e382990b16017c10d8235097d017e02e828d17ae0a545f4858b0136001c7e3829900be485c25f409b80ba0a345eb826f000e3f1c0098b8917ba00fc1c980a701362f840548673045e01c2053cfc700262e2410d823500e22f4c33c825f1fe5026e0098b8917ba0e4c02e828d17ae001c04d9017246a2f4a04dc01317122f741c9803f00ba0a545f48405051a2f5c041829317b609bc00380db17a208bc7e38013171237bc097904517ce407c67b405f802608bc5c4405d80ce001c0098b89015601745f18d9917c2026c5ef822f00bd026e02e8be300ce02ac20580d1005e3a0202fc05d17c6019c00380ab074a017c5f3840d1ea203445eb80ff17d2162c04d80ff17d2103400380131712112c90d8127014e1f8204dc0ff17ae3f1c2ec8db30b462f4c11a87e680bf01745f1800700262e2402f839901fe2f945f4809b0312064c5e881451799026e13b8fc700262e2402d8eaf0ce6313a02fc3fd010a01745f180071f8e004c5c480ff17d209dc02f90291bdd017e0098b89032a2f6c073867300e5017602e8bdf000e0a640098b8901563dcc5e9803d0456050c33c86d923ea017c109822118d5017e02e8bdf000e0a647b98bd300262e24115803d028619e436c91f517d23f1c5ca85d901362f5c02f8ce2813709c404d405f80ce001c14c8013171202ac7a884dd23f22f4202ec0071f8e) (ReplayFast.packedGroup 6 0x604798427399c6086414a8c3084e311dc350816084df1a84166425f88c2146c80586270cb241dc12cc1a11d91095665685071d161512129c49109d23cc2128c4e9047b3cac2574237995a141c74642358a36402c31384e9104108ce2df8d6a8463148c7a7422b822205b2112c30b0ef908860908123006d002e07b800a843b0ef46de42178c6a452a0c7c0f9031d08562658bac8423189c64a4209863e44e2103c4591821081602a8d46840706dc19742018c0e358a0ffc35d096e303a0fec78b1d821d7c2f8881e83f7447405641f38eb210ac3a98c05224e14ca0f4c51f1cf5075676086310bee31a20e9c15909e5072e08b80d8838f083c2e841c582be456a0d9c4cf2141002e207800a83631534688881e80a70fb40298e20833f0d2c4024199823a05e20cbc5631f3205820c9c19316e616dc5bc41938b5a16cc5b7419196ee2df42d58b7a831f103c91f418d831a03442908666831b147c736410d821a0b220c5c54d20b2335c7ee41858b4a167c14885d480c316cc030418189d212a20b2ceab2011058615e82cc81c70bc4179829301c5051618484f723b1050e185898a80e704dc6ae80732306372204cce990b420c2404c413b8a3604e62308eee825f14ac82c412d83ce1d7436e90df0ac504ae2a585f11f5e168201cc45b078230ec24240158aa600e40c188110396014400a4129a3c62ecc76b41279a9204563db86ef0e7e4544182410b82ce05b40d184ec820303a405040ff8c761d6207ec5bf203d03d6125910a81cf0a8c17640e1837a354206fc20f063245f206ec50f0a8e102c25740db8b223e8c18140d99dda352a069c5bf1d3102ce8b590ff15d902c601a825704ba0a4445640af87823992056c4b71d8102ae21485dc815316fc32b40a78b86395a04dc35d0ac102661238302811717cc2f78ef480e70154025815280df01bc30a8617167901c620e854680df185c30c8a19198e2cb2036c9c9137610a44d4406b811a104c7ad40618a9a17740fe856080bf3bc4128859e80bb0af40f38c7b049633b40ba82cc80b711645de4047812a3c22021c5a9186100fe125884a807b01ac1d140398782169200ac09d017603b4695825880270fa4008cdb707dd003e31c9168801b183430282ee80170a5c7af400981c20182003c48d092e354a002c5cd0baa10542d2400380260014001800700122f6407d827700bd00260048bd5000e004c25e8b888013000c021827f17b603f40048bcd05aa000c13c8bd7000e09cc5ec800b00262e240698df3007e00f45ee81f317a5002e0098b8905b6004c0058b88800b000c0038013171203d45ec827317aa001400380f517b2000c13a8bdb04e22f5c1398bd5015a001c06980b500262e240218ce305be0b9c19e92310ce5000e0048bcd000e034c0098b89000602bc00680111e9900360018013002a001c07d800d17c2003c045400d80122f34009840107fe0032002c0051fa5005600180af00122f3400380d300262e2407c8be3002348bc0078bdf00262e241fc80dd17cd003e0048bcd000e004c1fb840508062f8c7a6800d97d202645f34005800e02ec0e4821b0425000e0098b8900062f54002800b843608bc1168bd917a607247fb4005800a00245e6818b179e002c0218eda800b002c0018bd5001a00245e6800701a6004c5c4805b1ace001401e8d8f17a60b3c007400d8086020407e40038016000c00a8672800700e400380d300262e2403680110006003200ac68b00122f340218e4701f900460038009179a06145e88f4d03262f9c0698013171201cc8a083a1245a2f7a006c00d17b200245e680131fb22e22006c009179a001c0698013171203d45e881850df1002e0048bcd000e034c05e80131712016c5ed819100222f6407c8be300162f5416c8d77001a2f4a005c009179a004c5c4800700222f6407a8bd1002a2f6c069823117a600f40238d8b00da002c74a404780262e241188bd3007a001c0048bcd01f22f8c0c880d300b6086c6e88d5903a62f5c8828675106d004600a801317120044115822500de2f4c0e48bd48023001c06980131712016c0048bcd17b606440238da71b72365402e8bd505b201c40088cce80bb00540098b8900ba00f45e9800f8392001c05d800e80bb00245e68bdb0322004c5c4805b000e034c6b38047802a2f6c0048bcd0106000c0058bd7008e2f4c0e5806f1d2a0172038c2d9040101be00380bb00262e2410d822504222f5202ec00701a6004c0368b88808f2f6c0098b89001600245e68191000e034c1698046802b00545ed4047825235e406c4015802a02045e780430156059a00ac00701a6004c5c4805b00122f340c88da71b2a0b3c02180ab1b0e4842006c00d0e2a363c33980051f8a01bc5ee839719f62f7a006c00701f22f8c0048bcd01a6004c5c4808300162f5c09481f31a322f7433b8fc480130024003801317120054003800901ea004c023800d0e0e001c00480f517a203e45f180d300262e241cb83f71ede347c5f48be10fee2f5c13c867f0312134a023c157092a2f7a006c0070012004c5c4800d002b12f45ea400d8ce6004c5c48227000e002407c8be301a6004c5c48e3b17ca12545ef839700e500260048bdf092a2f940098b89001a0e841048be2801b00245ef84a117ce12545f2801317122f640068bd5000e034c1cf86ab0e4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x457c1a8835f0ee61d7c3b58f370aea15dc0e1843308ae005c388838308061d0c0af88d8886700a42198c028863112c56d854f08a20d740148bf908621d6c30986290cd60afc4f8444b88a2112c313843088970d740148ad30a9a185c65181ff057e2b0466389ec885f03f42179119155910be07e802906ba11442178ad713e2153415f861f194510be07e85bf08a210bc4f5861903fe37b455f442f86ba00a42a68617194607fc15f8ded13cd0bee5598aa505f62b2c56483ab08a22b3c01485510c2e10bc2d4901f13d20afc30187750b2a092c4cb442f875600a4601858f09ee1dcc43b8779057e27a217dcab3159e03f44f48619154a00a417d80ad15790bee07e89e9154a16fc2178acf08960bec49c444b803216fc5528847056242bc1c3843923c602a46b6860509ee167c1d290071ca111261d58660885f40e46f68abc884710045298a59149e29341ae842f14aa0eac8628423197110be5278a4d0b7e10ba222c1e3210110ce3bc84f7057e21dc4f1443187560d745d491270cc1108e2d48422860b0c24182442fa18a108e6f691948823057c04a817c873f181c8cf839f1cd9102e4c788d703ce04740cb44018b020c544c78a9b08222a6218ac02908020c542058991154e1046014840488170d746c490c4862b265c5528a530c42401c46f809502be3b3c31983150d3d10163c88761102510065598aa3156a455c7c843fb86e2332424242d581460dec028818284eb2ab48ac8ace81932b543bd8a9a818f006471140c5992e2ab2034c5590f71019e123804280cb0be44e640639ea602aa014ca5b0c7618e411a8a4e804f18e467a402586ca11fa00ccf7d0031008e25d87ba803310442058023004e0064202902d102e3f241fd83092326219a00cc40b0046009c014806700ca018c0128019024a05340d5832b05da01a42f98619085e031a034c06500ce0bb40628023096e01a422684f709621964230882709f21ef2063c027096e3bd405bc5ef0bf219c2013c027018e09d2013c7d504ea00a4033806500c6009400c8861024a04740a684230656008c17688230052009c3f582b1112e213405b842b019109d6014806500c60cb40aa40c788163f8421140298052031c259841d004e09d40d581bf016e008c20585390ea61d54396879905aa1fac3e187e30dce18c216ac7530e5a15ec16a87d5109a2184441811d216109d60328063004a00640a68fe108160492063c065018e100413a4407835614da202c4bb096e20ea16ac7550f321d4c3968d4d0c62212443d885d0be6431a014c029080a102c014d1f3080e01940318153096600a416a82f910110b56033806505da3f241fd830923262142014c06300ca05340d5842302a612cc0118407004e019c01482d51f920bb41fd87ef061213dc30a8f3285ab0be43ee402980c601940a984b300ce091401482d500ce101c032843309ee10c41768fc906121ecc3ed88668867101c1fd843185f210be81787c48847019403181bf0299101e3ea886100c6213403380270fd6091401480250032049408e82d580d2018c5cf8c5718aa0e4c5d1402785fa086c01382f705aa101c4114411837e019403184011fc20532205c4cb04e9102681291270155101e1938816804f006401381ee85ab0b541138fca880b1354200c06500c606fc0aa43f787ee0e0a1fec6390f150fee034806700ca080478842d580c63f2c10f822384462ee2064c06700ca314416a8c32816f032405b8e1a87f32e943058eee87eb0be445e43f38eb61d9437686cf0dca01721ecc6170c32249a1eac59f0b4a0a4419f43d38b5e10842ee41298252478c74c437d86fa457a0aec15d172505c60b8817502e631220b8c00302e2304a1dec15f1d850ed617c89ee82ef0be44f4415d82ba05dc0b88bf687630d1c8c443af96ba419c58943a381aa052419743a18caa0c92137c873023a09ba1cfc4e70826467a1cec22109050e562348467006d0e462a4819d0a810e2e2a98184801719642a1800b0a81015e80480570ae10e260b08a7a870f11042f643858c6a18ec549437f8c761f7a177d05516ad07de67781f705dd052e11d86eb006a052c05d821286ef2a6c572835b15ed09866558c1904c232c21b1c5590ab6088216bc2d71a110d1e25c84b713290d1623084aa86871424278419181f2112a0c5c193032101862598061083a0e542a384f7031505a60b48ffd09010d061f68ff507d10cf62f38c3086730cdc2a68d74866f153440f43358c52142c32c433380f20912198cbbd0c163bf218bc61b09f2350218ac72f096630320b7c6a11819044e0b6816b02de044c01980cd1a3a12c2189c1a302d5066637886f50e5e1a8c3a28c0d033214b4891430388a2057c31d800f1dea14b406c42f1822e0352174c1c50be63b02173c627067208c468e422b845605ac0d08ef885bf0b2c3dd42db89f2049a16cc5ad18090b5e8d38ea48567057c2288cb717dd049e0af8126854f475c1498200854303048c182a0854b22ec08e89d08373133c0dc42a39a4e015a150c62b1ae2316211bc4c7046e3b92146ce3f0f1d0a1e3ac875306aa109425a8ef30a7205dc3f842859d9234d40b3425f88c2146c6b5900b04be13b420a84e91e963c42140c21d03033a44283818084fb118428d900b0c4e32fa13cc15909ee1e3c6ed877c84eb03147e8418188c2) (ReplayFast.packedGroup 6 0x41a2183c4c71cfd05e60df8efa800305e4000817c808b005c0148307008a2b8c4f88a5911ca0a341a8cabb04ef1e940bbc30b19ce1bb43be84f717de05647ff406588b641a40df84d502d215242798cf3078241ea022c30705f201940bb8017005227cc4f78045061209dc4f3903f01fe1e2c25987b70ebe11641a889e51e3e3cb461d834b19e60f045fc89ec86a313e482c89ea84ef27bc01481bf09aa1524197841d025b0a64793404593e60bf415e89ef0c2a22f44038029008a12cc1a88117025a279c07f84550c7a1e043db84fb09fa14b429586a50dca178c322817f059a09dc6c9412da0d213dc6a0896f025a1eda146c15f05190d464f988bd1e3e279409384f91dca279a183c017060e4464032835102ed0c1e5718adf13e2296463685b315ad011681f89f2802f005c264804484bb02a418f83210b7e093c193848c80d33dd412e4045808a2b3c25f801714b2267c472849700d20c1c56d835f8a9e0fcc2b14307909e0b762df8129049f0ad469e406994b223944cf8a9f049e2b6c0348235157501a626c8068849f0af404a854f049609ac12786c9060e1dbc0ac815f0b2a2aec1d282dc849f153c37886f30ebe1b343ba856719da0f5c2ca404586be12fc0148045049e03f443b83610f4a1e443c586ed0d9a34cc1fa84930a36017455b449390ee146c4c943f5905213ac5274361897e1f2427588da849f01141af801700ca0be41274305874a074a127c02913ca25bc22d82bd21b215344f5404586be12fc01484f1060a03f443b901f09ee16a41fa815f0f4a1e440e2873d0dda1d842fe860109c60c1c04280451f4a204c56940458bfa1fcc4cd8999049e1d0c7018361008a158a1fac4bf203e16a407e80291162124c470430589e212fc03e83f502be00a415e81290f4a0ad40de86ed060a0cba034c5bf0c4e11640698655120201a2278c35f097e019407e8a552176260a1afc35f097d13ae314887703d214841d8847689cf045c78644dd8c4e3182269c24b2285130e1d284f285f702a417d8654897f005c2648580897b0abc15480d089571acc32b400b80161952254c0290eb1129605d8e888943148c068449d863a01f4233449983ce2442179c43105e503260648abe892f079c4cf4129842204a224ac1c101a10e5607580a0803300641ca400b8032002a1cec01907390d8e00c8362840b0064102422180320882150c019054101ce00c8072831b00640c6406b803201aa053c019014d04a600c8128814b0064052449180323162246c01914dd122e00c8ede85830064160447780322eba235c0190ccd00ee00c803a88d300645f544678032478a22bc01923cd113600c91ec8897006476b44418032308a21ec019239910ce00c843c886300648c1442f80323d0a211c0191d59102e00c8eb68807006468543b1803234c2068c01901a100de00c8036862b006467240af8b7e0f040578ba503b2181414780a8802f08d400b42dfa026437405041ffa10a13d20e1c78b0ebe1cbc78d402786ba07fc2f885f31f3e158200bcf7d004e005c5568019107e0be417e89e3081624d200bc019002e009c0e18403062a0ec416f8211085e12dc81d8abb109e057c094843f056a17b42d485bf08462b6a217c01908060844558884511ba04a40af843f056a17b42d485bf1582108e2a782bd1f49100e00c84b3191e326a16fd19514b1070e01481c315761e2c3cc8d4d1569070e20182df004e100c228835f08460be40e1442380321f241fa82fd175e0ac4454435f908e108a0e1c0290eb2070c0e287970b7e13dc6a6835e85bf2b3c4cf80c503ce0b7a211c01905f20bf44f4893908170ac45d744038052293c468840188a2421a1c1c309101d070e01481c3181607120e1c0290f161e646a689eb15a6153c0e1435f8caa18a44f54315a0722af2013cf7d004d0b7e0b78160804f009c5518a4d154a2ab488c802910ee13dc4c881e711b21e2c0e2875f0bfa158a013c31505be009c55d8451057a267c0f3840307060d7c32c438388a20e0c4f881e706121002201c0290c2636a456b440191ca03140af81611a1e2fba1c1c1e710ee0d7e27b88e5018a057c1af4027802e0c5416f80271572114417c89ef10ee13dc4ce88e303ce057c08e835f89c2413c0b040278052009c4c981e711b6014e3c5811d1a660582013c02908a21e443378351063a21dc80f84f70b52009c60285df074a107414c832f00a60fa21a8c0290c7a1b943c8876105f225bc0f38ba10f7611bc0b042df8052293c52c845106a218644e6831d1ce2465416f8ef486a300644148029015a3b0452884b319350c565678acd05f227a480f85a9062a185c5644315805202b47608c05157a12cc20e8e84802f100400b8351062a2a745258a951532153c2054315862a005a1a8c6210b7e02a485482fb80d20a3c0ec839f120101a673280691139005e2008017152e292c54a82bd08a22a6454f8a9b0a9a185c17d8a9d06a216a480f916686a300a43bc87732286092c4c742fb953e2a6c30b8a990a9a114407e89e105f613dc61588d685f716fc71540178802005c21141c3857e18643bc401780320bec00b884115462aec55a861703fe2ac410881290a2211040e084cf0a8d005e17d842f08622aa45568aa70c2e005c80f89e3057e3a641848c3f1321005e554854f075620e441e85a90892)) (q (ReplayFast.packedGroup 6 0x2be459b83ab16d11f062e585c901a11ef615f8c708f6b092c61f8fa70cd510263a98781081108c609d862708c2146c6b58659052e1744118841518c91ec64a280ad129d1ebe12387a7874a392a3d1c35d1f211e863ef8b488a6b3c5429a479b8c7218ec4c3479384123492219c43307d91df623090768ef712d477947799aa60862311cc3b079244ac066862284eb123c13a475d8dd6033c3684755841a083c37543db96062c9c56f83db16b91c963928b688d2316942cf85cb1a49173e4d78ae9012a23b22c6c5cf0b1a000a10cc21905d61a423a8c63b0c6e2a2a3a7d07d0a89066e0cd86588b43008400f85cb0b92095c1e385a48ab316842d18559078d05ae0b581a1034619621bcc01b06f1027604e80eb0e611d3605385a086f300bc1bc91de86670ccc068428f852e0a3c2d040c78e6a031a3a4c54b05211d162a685768e77106c0c2473989ee423a17dc5bf0c4e08cc17d47378b7e0bea398d185070d1ca631a8639168d031e06384968e4f332c1e0818481370d74837809a8e373cac716859e8e073cac38180350e3507562f781d48e4b2a0c12589be8e47154c37546b196461ac453443bf8f223bcc7c58761102902c62ac80b1077d1c6e2ac87008e33322c6448c8c8e2f18d46f547118c6a18e4585470b8c6a18e4510448f891e1c2c58c4181899e0602387cb0902be23b2386c78b0ebe344c79b900480330f1400c8d9a85231694148859e8e170d541ad8af8891f0d5c1ad8ae883ff123c0ff46c799c21b1a384ccf309f51c0e68e8e791e56033c27f4701a31e167a37fc441231e017a37dc6270b92451a37cc6390c7629c2377c6390c7629b2322c6350c891bae12b80048dcf185c44743bf877e169236ec3c31d391b6657e8047120d1b5e31d8a848dab0d5c1ad89a28d9f092c46a44b18ade16120a0c4b10282129a289c5130a1e0ec235dc6bb12d10e4e79583ea82e713145c583930b9e000c367817318711b4e7958e791de11b467db81848d9f31141c98c468d8f2b7c54f842915891b162ab85708d87060c2208e4a800b00142d042918522095a360c1c108951afe06b8d7c844f08bc1168227194d1ab656186ad11c50df61be8c848d7b10342a146bb92860eac4aa46b9849619aa35bc35b21222fea358c24b135d1abe2128b028d5b295c57089ef022a2ae2355c42706aa2f1a354c7910ec20d6c2b085fd1f150ebe83383af15551a9e31b86968d3f122c34dc431185114d66fc836b0e6214d4028809d017a03b41e7865c80c301841cd877e8d33116c33c833b09e51a5e0458ec08d2b152c831469383ba09aa348c2950cad1a3661a8df91dfa0484091848a8d170d2c34146898bfa11d2342c54b0ae11a0e2658e7e8017133c005467f8f0216b41d4467b8c6e153c651467988b646847ff467792e630344ba4525812a109c1f044a18a4a128233ac117089e1212171c60905c5002e313800a804f12dc013467388263982118c627046119c600b8ad082b702040ad41c58c760712335c6371d9507ee25b81fa81b318ec06c43db86aa0f6a334c2391ad10d1e1a391888077364401d4347a31a0d1c25d89ac8a0713ec1e480cd1e5e140a1d7c62d075d148e74c852308cd199e31d863713b119960df81568743103420783a08cc339c47688dec8cbf055c08181548c9b186430b8a2e8c8f112c74c46458c6e2c9425b8b5a834b06a40d284ae8c8306ec28646338bfa159a310c6350c6e290a303c6370c79180e289906886cb132c1b246018496025461045eb88060cba2edc45909da13cc24b851d1d91175e26a81788bab0be448e45c19ce2144463a84668b7b18dc14345bb85f227fa2dcc095023a000a2dac5f908e1169e50289d112e62304506815f19811676316804489570c74255459b9862392c2e483c68b2f1834071458388ca14ba191c3230b8e3ed222fc45f0aeb07b40f58036886b0c542ba42b7886a1512065c0cb01720ada1d7c4bb075d15d611091e48a1b14342a24573883615122a3c55322f114fe2f986171f162c7a29bcf7b22fe1682298c5c11f6d04ce18d81328a5f18ac8ee452b8996016a16bc55505ad10de21f843701a1147e69791708a170c2477f43518c760d42281cfff082613ea280c2fd12b113fe0ec85a2809305440aa804919f113f626a8dd282c73c640b18ffe89f7116c61d44f188c214748b944eb920a270404a8afa897f02e405e8526892f116c308436d82be33aa176c2fd12c504ce09982ec85c7183c17184b086cb0db4240847f06ca08821b6c45d062a08841b6848682db2e9c2404105820a05b2249c8770836407a005c51100151236157832e86a318dc53f41cb8612036a062c2f9222101c627b807080cb10a44024045802e00a40228ae313e229644728065158a03141a881158616478427c815f0229031602289f114b20afc0628ace80cb239452c801715c62b3c0e5848d00ca2aea246c15f0f1e1bd41ebc6a300033b942638e7f022e00020e5c2bf018b00a406284971ce9011617c8045002e00a44f989e9139a22f41eb89e7091a0bf448e82b1207e12cc0e589e51e5a25bc1a590ea839700a416d8309065e06ac0e58f06891b27cc1fad111207d0f5e45e89cd13d201141eb906909ee27a44e688bd002e27cc1eb82fd037e019448e89e50562335409343d793c600a415e811d12de079c73a436189ee) (ReplayFast.packedGroup 6 0x18940d5903f1d82185c57f8b55228a2dd2026c4611fe2447c69382a302ce07fc09b8153095a01348cd44418c5a161c037801907460b1e84c8137235a1834163857100ae1104197814d063a103a220c1bd065245f4109917f019e46f20ffc1ff1e2623c46f1440f9ab61f721d1c3a30ae201bc09b84cf05ad102e122898d02990e8e03782a3031b06fc267813702a100660378d910306154c00c836906e21a6a0c2c6151b5900660c180190aa6447c2bd8d9100de0e8c0c291c5055e102c314818c8817154c8e286ea874715ec0c1911f0aa616843ae4185803201bc0c185530af61c6c693911f08c23c4c28c851b030a1104026875504890cd625982a30f9d00660c182a30032349c88f85531b2201bc31685870a6e1bfc19e8701009a1e0c8db8133066a055c129814c866b379c0de8334803300640c1806f0aa60dc46c883690d350cd605385ec8033154c0c18d9100de0cd42bd8018866b01bc316858705aa154c0c18d912132349c380833d0dfe412c8db804d066a0c641948d2d063630c490580d0866b0cbc7458cac8033006418e83350b41006688f875500321d72104c6390c76274a038c20904b501be037807105f2248417c806f07460bf449483d90c6e02b41b08c43125e40fc25c891c874701c417c806f03060a8c1bd82fd114a247c2dc890e872318b42c3436185fa444a156c5bf1861049e17e82f9024d01c6037807105fa0be4492891f114a243c48e8425123618ec3458804834f430c25d90bc824f249425d891c80e301c4037812705fa0d84156906909fa13540df804900fa069c205412780de0bf483481bf09ee0cbc65d823706120be449188a5125e049c48d436185f224aa0fdc1e1182d07060dd86c081f317b42a483910167070405340718bb213f45f99069081a111c05d80f9037e0cbc65d832480df15ec037862d03f603140fd806f00e241b425c83b480e307ec059806f188612cc1b0802905f21d6431e89f313da22f44f089e312de1edc35285ad1882440c60281ab00e10d8625c8b2505f21d6450989f50cfe28320fdc0b300de0d840fd83b50b760be451f8a0f145216f446541fb83f640fc0648ec105f217cc5099087119d07ee0fd82f9117e27d44fe811d0d4d07ee0fd802905f20e8c45e41fb881e0be446288c111920d5431b81fa881f0be41d18637141a047405b43a39d821d642f986130812421c50343618166310c1b6433f947a3b02037c57b00de0d8419f82f9073728a425d89ee867f0d8403784b3016615042dd8b3f0f220be438f8a3f119625f44f78a1d067e02541d5839b07b90d8603780b309520d84207806f096602cc254836107463c7c79683690a050d86259854116861494845875905f21edc1b08a028a83116c78f88eb1e5a441c27d45259686150417c87590f6e14941b089f28a4b109c17c8791180a1c7c2d688cf0a4a26022a0c2f913da109c17c879112f6232438f852486c30d848814525860e0d2c5e344a980de02cc65d82350746103e86a84bb22cd0e8e1d186370f221dd420783ab09820be451284bb13d5103e17c8a15097627921d1c2f9144e12ec4f6406f80de02cc1b6d1770f2e1d64064c2f90c4101be03780c90c62353430c8a38819301bc05982350f2e2cfc3ac406f80de03243188d4d0c3227ea064c79701661d6407f863714c101be11a80c901660e8c31885ef0be6184c30c8759081201bc51388c506da27521d1c0b30f321e5c6ec83fd20e10cfe5e3841d09f9032665d80b3046e28f45a18ec0816718b420780b3018a15ec2078553030602cc88f8d2701921df41a591770f2e1cb419f8759207e17e42388b28867f154c0c180b3223e349c20780c90efa45dc3cb834b0e5a1c743ac903f0bf200a423889b111de149457540c983060d2c31685a1018a45dc3cb872d0eb217e423887108167103c2bd80b30dba08d4064833f096636441d182a9055e090c196911501a10e8e2a981830e3615ec1d18245034a38dc03c842f18610cfe36e8553046a06141d2818308860d2c8bb87970e3a0cfc81f8b0516be4404254433fa2ee1e5c51e84cb207e3b042548b8708561b0a064c55319c609cc10580048167060c1b4857b081e154c1a5821b067e1b44067800519c602cc2a08db507460a6406485410d5a12ec47f8b5f165e28a41468a7881931d643c887810e3e03221d1c3a3048903262ef85e30f9616a42d98ef1074a032425d842715e11f2e2ef85e30b523bc41d286c3097616c455046c3958e109c57a45418c6a18e43618028816715ec0c18369067e103c2658a3d08863b0481f8639170e02cc599433f8aa60cfc652440f8af6060c2078d270a8232b412a8bf302cd15060c1857b081e1f2c88f85408f97060c693911f0aa616843bec2c90ef9103e65d8237081d006637580190552013412245418aa61d72207c3690aa61b44263840f1de2126c3dc8540881f103c20d854086eb06dc0de87ca8033349c88f801906e903be74980ef02a10cfe30786090aa60f542cd83c7019e0cfa3f0c4b900511b0e25d8b328b6b16d43ac45a18306154c88f8d270faa172c2d082570d851f7e1d285a91de11bfe88f86fe8fbb39f48c58e928cd3179c33447db8bca126c778433da3860cf23eacc311de2095c0678fb68fa7298c1d58a708f9736443e047c9881e103432d47c5915e250c04a89168f87))) (q (q (ReplayFast.packedGroup 6 0x37b2107c35d08e907fe8fb844f23c9075645f811d13e9071e25d81d4825f1edc3c0812f21f1058e31a878a81370bf417c891e80d745f46aa821280c7049c81f4027804e058a01ec2fd2299009e01e800d0136009c161806306a201ac12f86ee80d7003480f85a9092621dc18e878b0eb21dac3c085a10c2e01ac14c82af0552177c44084a080d716a40ff832f03f2083c67781c7037a15dc0358c5a86a30ac423b8017097621ba031d01f0b520d4427385690c7617bc5408a5f00c618c22b4cec10eb2185c3c085a089cf1e8431d8a7486a321dc27b831d056203f423b832f06a221bc0d580928587003404d803d004e0b0c00b83f389764102161c00d01361934760863b034f0be44eb409b87e6009c00684e7013505b608b8fe2813700f404d89a515e2069c52e409b807a0fcc0b68569096616f44db88b31312185c31d82bd0586026c7c8844f1dd626b22dec027203e16a443b84f7063a0fcc259803d03ce18bc7c185bd0c7641fc68985fd0a9a0d2c1ae88f7161e3cb40e28b2c8b7b1e043b48a7914ee177c2a68577053207e40ff4569807a0ece86181e705f228943b689d4834f15340f3863b20fd05b61f98027007a00341588017097612e40b684770ff21f44429882b17fa21a439a885882db0fcc00680270562005c25d803d0c5a01f485a816d21aa0d5c0d3416d856212cc1a386270252116405d807901c211fc12283b302da44f2273c4bb002d0fce013800d0f76079c1f989a71a9a1e5c07f898487e7075400b41a783ce02545d08569083a3e1c17c8a2707e62752013c03d001a069c0138b4f09ce12ec33844e7801a07f636b8ec10c2e2d9a013c03d001a069c013903f03fa12ec17c8f7713d107f617c8f771445069e273803d03fa16f425d8029034e079c38645bd937a079c2de8a7c89cf07f427381a7804e00f47bb81a689cf18d43c887610c7a1b940fe84b3004e079c5d0907f069617fc27382cc8bd312ec2ce41fda07e07f462e89aa83fb40fc3dd81e7134207560fe835703a9026e2a687a3023a026a013c03d001a18b401387190bd10dde81f90c8804f00f4316802720d618d401e800d232a18b41a3863d0f22079c37287611a263cdc0b0846f06ee0d5c55340c58c5a0312013c03d207e1eec0f380268bb740fc48c87ba807b176c01e8049837e04dc26780491ba517a681f8afb0ce214c458d45db807a06367bb81bf099e0634469803300ee04922e6c6150c6a11547938309053231da2dac2af05520344223864089d7344c1ab859c88af42248728d12855704740f390931741026e2fc809a807b003401e862d0b0107060798446807b00f415585c5037e01f40e085e923d60ec20e0c07d0382115c19742ab82c60ac401e8c77052e06e4192403d807a058e006805f8c5a161201ec2b1007a160c32d832f0a7a17b201ec2b1001a06fc63b830905be0e1c2f6841d007a12cc2a184f703520c9414982ab00ee17340b18a73060e0d2c24d805f0f5a1e2c3af85b509d61fc457d45cd8c5a011425c87ad136229ac58d81e70b7b18ec386403d856231dc1848db5007a135483484f703521ecc2178c1b218100f61588c77061200342de90c9001a36d431680450b9a1c4c0dc84cf064a10bc1498c1b05561b5401e45cd9032429a2dec7b3093b13dc0d944578b8a194c03e849d08ae3b622c1c3870bda10e424e40338066160a22ec60b0ce5009622e8024851b18ec14645bb8c72456a12ecc7904b90e2e067838a833304740cc45b9a0f203522dacbf91c062dc2240c1bd065d058e22d82b10bda058c29d87090901058e7ff8f2f02c516865a48b6301562bda2cbc0ff152103e619680f8804f26f44d580271361150625d90da8a7f387c7ce453189720d54256452f8d7a1522292c5a910390a8e6c881830a8e0a8a12dc4cb04b50e7622c84cb0739140e2a985a50a6230c2256c4410f2e18c42f7911c88831cb42da440d8c7618dc5334335873e167a187c60b0b2d0b1e092815680df16dc00cc5510d7100360378019009a0c7480f8493001a35548be81c722fd0036037804d203e179c0378019001a0c3c16384b304b50b1e2bd82c6861f01bc663804c861b11641b4852f05470dc41b4869e84b711645d58215234e03961b4847e809b096c006801901ca0a64259806f0c5a0134588864520d604dc16b830d075e0ac415a82a2809b003403784b3009a0392186c5ad0f0901360df804d0486234a072c0e504b73ddc03740e58032003403782cf0c5a1894220857b0b9a0cd4588906b068e46541d784430c7a1e9409b80df057a092c2d686f70ede096c61f8ec3199a31bc2c98cc3204e0c3418780e50d1d0cd62bd806f001a12cc0df85490a86103422380f301c2263412242a38ae23a4c19a428ba2e2015a026c1bf026e06342678dd702a900360378f77009a0a2c03783270ae223d4006428b80de006402682a3063a18a480f828b0bce1aca151c34b0032189415144ab826e0532254c7350745102e315845904a6165c2ed404d80de3ddc02643a388b2132c3158137227507fe3c38244809b110403780df026e00641d1857b0c56013424f840b069615c430691d51a9e0c740ff823b029a045c81f8ec10be6185c77a8b1e881712ac24f82a39d8240fc29f404d80de0e8c220857b0032118412f804d0ae218342aa8d4f047607fc311840a83ff) (ReplayFast.packedGroup 6 0x157c2c2438382b20e0a2d0c11d129514864d7811d116d1476547890b038a2d12284c1171dc913ae31a863912da097c4aa44d781fe40721fbc437209a0faa1d9ccb5045e2efa113cc4d045e2e62111c229045a2e7210fc21f044e088c5da421f8452087c1168bc486bf057c4074089a03e0c74044848d0f810d4e84b8f36868726ec0f3838883e30d2c0f8429581a2029c82584fe836b0e941ea40898a4221da03bcda90cea065a011c077011a021c015801b005a0224011855f052a135c0df88350fb206d40fa815d057a045c09284fb032e0b34834886d0bfa1b6c27b815f22690a567be8077004620d431d802f0056006c016884f1f72085414a886480ef063403b41538a1242541a1415183ce0d7a03bc0231eee01dc2bf82b108ee054c0a8429586b63e4435484b516a506c62a6819682a70e1431e86e502a60d6c0f8415394b2267c1d988e482a3037c15884770afe0e147f88b2b163a2ab458a861b03622ba428e8437215e16a438b40778046086c16782ff0dd21c1c7bb8f7d08c60e142d08153052a12cc2758077022e054214ac7a50ece0a54354835315c62b5c249854d07ee3f720a9c0231efa16845b98b5d02a62b7a2d0cb2b163a2c9c5568b150aef10ac2494569885614cc89985dc82a70d6c0a9451d89ee13e45e18b08892718d42d98c0488df36ac70143f58f22408431a8a6a877f0f041ea4379877e17dc2fc8f9f0acd0d160af8199101d0c8e27b8bc282a712d40e18e030bf2054c3b142958f221e2c3b0872f1c063c6c58e421d8d8e2d743578ade81cf07c407387910ec207c479b81e713520d5c4cf41f1a1d63e444e140f99dde0f0407c40e795ae0d5c57e40b78c6a1472011cf770046157c00d802d03ea0de401340238046012401180b7096606fc2a18dd3026e037c4698e0d01cd075619585ec83770ec406885ed06320a548be406b863a0c8c0354023843a3ddc2b481f10aca29cc01187a50e7a07543db862f05fa0fd43d882cb2102344c83f846f0a9617f44a481bb128d008e17e802283e304dc315862f0966157c0f88027068a13dc24986350e2e1eb43c885a906121d848ea8ba505fa0fd42bb8913023a228a2bbc2fd07ea2e8485d846f129115a610e85db0acb407c18e85259aaa45fc8be451d83ce018a273c05503e9118e06f8462843b02dc2598f7709ce18fc28e8077022e18d4316815180c6079c1a34077841a04dc3e7815100ee06dc10e451d896613ae315813701be0d1407085190a3a0342273c4b3026e037c0708b17094221da249c25f162d02de81f8f7701be02dc231c31d10ee12840de848c816f1eec62e80b70596022c4d840b798ba02dc4d843f58abe0bf4031880d03ce12dc489420d858a0832147c1371e72234a10ec62b006644ec231803682a71ccc86340ef81de054a0d4d17f1ef217b20bcc5bf1f0e02a432a81a9086d02de76087bb059602da07cc73b0b3d018e3c590e120fd01862938dc5122901760d4828f0649008e4a684b712bd000617c80630abe000402e80f9004612cc0bc82090abe1a0c2ce834b097601820bcc3c118bd03e62f4849280bb018c0628001800201741048ec107ea1e4202ec06301f2157c2ce8179092608743338ec10f221e2c31e86130d9a34cc37b81f313b6232c51f805d12f9124e2af8a2713aa2314729835f12ed087607c81790cce0874760425d8c4e09721fac7610be21a2c2b04001800208243dd878b0e5e079c16586768003008c000813b0cce157c6b58e9b0b520e942ce8cb90d52283210ec6130abe01f4805812908c202e41424001800207fe46789df142618ec0c0c11d0d2d05e609d802280c706fc7278179096600040df854309ee018c10488cf13be260451081c503ce17f483f4179837e393c07cc00118ba2602031c023043a0602000c2f902f2000431a855f0b3a1a0c878834b00c3394c689400185f240fc01184b3037e3bec030817909fa10740318001143625d450e81e70ac9018617c802302f240fc259807d01f2018c2af81bf20d2167427b8061000313f420e906909ee18d42e6863d1196276c352800080c328740308a188003057c0004179a07e031417c8023207e07fc25981788773057c7ca41ff83fe12cc2af8dd30366167420e84f72156173450743b3857a079c08e82cc83ff3c143cb81d500c70ecc17c80630abe07fc1dc903f0966317c796859d07360e941a584bb0f7e289a0ffc1ff00450ee631683f48767008c81f84b30501018e01183b300c610ec0e381bf1ba616a42a284b313690ece17c83b30772157c2ce855f0c2a18d43c88ec10ec212ec5138e5319090ee615880230c7e10ec0e3873106820ee48d48c7687670ecc2af805e87670be4011863f05620ecc0ffc6150c6a18b43c88ec10ec207fc88843b380fa10ec0e386410166170c7e643358a9a42da182c3051d6907fe22d83c10072366c1a580310e92158207cc43b01f23bea0eac7591f06079c3cd41c788761904647824f0bda0d041dc83b083771c1429285d28047157c01140b3837602ca011c1d5038e0be401381dd13f2008c4f041d5838e009c0ee82f913f6273c30b854d1e6e065c3ad811703fe07520e3c3350926310c2ce81c70765124e01381dd05f218b44ef863b0d6a01121a8cc010f990cd631a802703ba13aa161c60b06690aa631a86d6841b08346a742138b7e)) (q (ReplayFast.packedGroup 6 0x4741668c4b0dc20e043668b9b045e099a07cc1e10c56086c230813701c60ae41c287590f161edc69982cd0b861734191864281df3df4037821b0096032c0298f770c5604dc187917900ae01d41c289cb135e22dc29089c7138603bc14389a881df18ac10d8461026e038c15c81b51786077427b82cd1a7e190a03ac62b08c204dc07182c5061e1c0c1ea853709e20f141e1917d076210f418c8329052a01d4255405380de3df401189bf03c22db431a8a831eee2c640298902819701bc0448f7d16fa272431a81e1151e3ddc82186df02c1012e037804b04361592025c0f900de086c7bb804b006712cc039813705ae00cc2b8805701dd012e037821b01963df407c8f770e52012c0289125026613e44798aef050e2c22028c553035e014484c818305c21c02099c729224a37a42128aef15d223a406f8a6280a306bc381909923a1012e0378f7d019603e47bb821b026e06740258147036a35742b781a90266353c8be820108620c647898051086e0e4a0dac21b026e18ac1878571081e0dbc2ed8367054212448d68d4f03ee0c6c1148031086e06f41958e2100ae06ec2f6822308321484165826504c208bc1cb8cae828f086c0ce81370c560c3c115854701621b4c02b8f130c1e475c10091ad063607446b086c50e9a392c0de83e5028e13e40fe41479366051c479419d826e12fc0ce81b51aba05942b78e551a1a053467b82f507d506d60ce81370c560c3c2b8840f06de176c1b382a10922353c18d900d045210dc0ea419d8aa601840ce8ebb0cd204ca025c62b043604dc0da82271aba01cc0b2856f035204cc6a7917d0402012c21883191e2605340288d1d06560fda0d4cd61039206a477c8e8105c5089e10d862b026e0c3c2b8836f0bb60d9c20784911a9e089c1958228836b086c3158f7d026e0c3c089854701621b4c02b8f13089e183c8eb8201235a0c2418d81d11ac21b143a68c311c960d2c0de85a9074a0f940da87b70c9207f64e58147121906d6396873f08e2137c58441af8aa635748d1815d078e04cc06780bd01fb34943a640f980463df4037821b166e2db407c8b190e322a0c48180df823a037a07cc4cb17560e8c25f819d051d032e7be808900de086c5be8b4501962c9c25a8a8f164e242c82180df9dc60ee2037c0fd04be03f47be802301be25844b68635115e01bc4a584b50c5611841438943122e24c407c896904961e948438ec30ede17f40ac84c30b2903e62a983be80df3df44b6802312c2245c07e862b03fa0a8c4b2896900de24c206fc0fd01be0a0c2bd8f7d01be02244e48b7d16e606bc230862b0aa603e40da83da859f33c42cc838d23310a0e07e80df059e15ec0448f7d05062df2167c62b08b6154c151854707aa0f142ba428396e627240d7cb790326154435c8a8e81bf3df40118b6d1efa008c0448b6b08c23df40118b65210606bc38184f11e26037c27b851901a206f4246830908a906be3928b690aa216dc33540fd81123df40d7828312d6245c4aa8965203e03f42d48931115e320c4b4428388c606be7be81af115e0a0c25a8f7712950a0e4aa87291eee10044a541af81123df418881af096a15ec12d8b26835f3df4044831107663df404482cf05fe0c4437487290af61d643db8753112a22645a2890b09f23c845b98de9035e06b430d8317083e1c54141871686231ca40118b6d16d60ac47f8831107461c62188c023166e2dac15884f90eb2024c6f487b70356107418843f59e2e3bc21d9c57b16f90c46197830908aa19242f985a9215e1472186c30d1e59032e06583a283fb116c0fe40898112086c2ec8f7d0b0d02260448f7d00460c444ae89590aca0dfe09b895f207e12cc25c807305ae251c77e804c8623022418883b31efa3ddc1fc84630bb2083406f813704ae0dfc25984b9232a0b5c58783f50eea03d40028b1086ff40fc5aa837f14f90fe61a38463207e26f21d9cf7d0046118c1d6cf77169e1c6481f431181123df40118b4d08c626ec43a88710bb20b3c1c28b610eb21e945a987810f6e1dbc24985b30bbe41647b1821d085a108414d84f70612065434386fd062203d45ac855301621d54369917b1e2507f686690f2811310ac0fe84bb011221dc27b85331a5240f43a94089804602240fe84bb075a43c41d98966875b40fc4b141fd811210ac7be84eb0eb21e040fe901f063a21dc2d484f70bc2334c6a141fd92da15dc4b2408983fa21dc27b901f0b5210ac7be80891a5217bc6024089885621dc27b901f0b52177460287890ea21be43ab8407011107f60fe83f921e212ec21583b3138a083406f8257151218ec15e8c051e4e3d1c2d48299035630c419783ad16e10ece25d842b0c2e35346948ec10f3a1e7c27b866f0eae17742f185390b520a640d5832f06320eca1fccf7d03fa0e1421585d9180a062c10680df0e450ece3128a7318620fe4692800c804b0094198845f177907f60fe901f0b5210ac011825f0dde30120fecf7d004607f47bb871883fb0ecc0fe8b6c876710ac878849316c90bce2a98ba485cb18d431c8b38845b13e46f4415d839214da0a3c1e102b9012e025814705e508a68d582e5003e00c45c64227876608b41148bc88447088c11345db86ce0dbc21845d3887632622decbc102ad032e0658ff080473df401185bc8b9b242408e8b228b872c7408e89068b7b) (ReplayFast.packedGroup 6 0xa405682d3016a110c562821d0f561a8c07e832f035604048a288e5096602544028c4117ea0d2c556813d090d03f6014812f00d63df405680b5043a04b205ac0cb1efa213c00c89f100d6027c0df8c77055e29641858ae3016a111c8f584bc816b1f2428a8d80815b032c056812f00d63df454f801913e20aec427809f0052296447280950f221e9461f871f0dda2b6c7228bef016a091c0af83a518622aec75c8415158a16d463b40cb815a04bc0358f7d153e00644f882bb00520c240658ac5133e23943d587a5012a1c843768eb9074a296405acc3f1c8a02d456d40cb9efa0c240658c4315c5032e7be801913e200a430e80fd1b5902b67be8019008901ae7be8019008a006403582f9015a185c4f540ad8a56006403582f913c604bc01480ad13d6279c62180cb13e501ae7be899f0a563df455688e5023a00644f882bb025e00a40998ac50f1634cc39782cd03ba2b5c0a18adb0aa6060c1a5871b10e611d403584b3089e189c09b84a682870aec08e80290f1634cc16687910eea1f1c88584c1089e114413183a51576074c6e741378a362aec1818a5882673df4472801913e2310c267828114b22b8c1468aba825f3df456f8019076903f67ab8ad6813f027c07cc01901f1027e17e80190ba9023604680bd21360f1a046c09f0ada15ec0468d5d079a0f1c06780cd01f903e64f882f7127d027e8da8183018215e42bd8503001a01a484c8fb7017a027c24d82e106961ca479583a501aa11f42dc8545025e04340998033194203c484e80f882670bdc524412f92ba1f148ce896d12aa13e4617410d85ee280207cc2f7119903c60a1897e81a7073408640c181a60302076ce271a0a17b2060c0c106760d242b8857b01d9030606083c881db35748e380c1a256105432d40bf80320002034c2cf0fa900e605f8a45078200e450880c1146a0bcc72582cf0062118403440c192fe02fc52280af149218d451d854d03ce452470b403992fe02fc52280af149218d451d803906960dac51a854d03ce385a05fc0bf0276292205fc3c108c23bbc06084f7069603b41238f0102b202fa076ce4b146a28ec237905881833c0477781a309ee05641e08825221e34ac408841d01da034451d877f1492172c2d18247017f3b0c4ee40b5848e392a024cf07022e016c5a680490eca1b941a1404988b211fc1a5805b169a2e844dd403385ee28aa011c0bb1cb50076018801d03e9006600c80330186030405f80b518d604dc024917d04020c7416080f8803306347be8033018603040118d9101e204dc6c8857b003220c47c9801b005600bc0168fb9018602fc29391a51d8240fc3734019911a20d444988a11002064c00c4023806602340168023105a21f409b812f203e0c743fd85a923aa0a4400c887e825f00cc0118f7d110e21bc43e8617105a18ec09780ad10b504be05f84a881f300bc015801b005a3ee478940f1a03e15ec2e840ef852e30c2008c011088503962c684c5071e05c463f81711f1e30f2071c4d5086a0c54072409d89aa0092019c03301c6012203ad0ad013a0074010836f17da1fd403a8d0c81c7063401940cb8c6a185476084b30eb21edc249873920b102260788e9280eb071c0a985e700e746a41974051898e016a025c66d020216f2019c04b0aca00cc025808900ea022430a80330096445c0118051005240fc05684b300e6003419891b281133df4019804b005224fc4cf81e114b20af47bb8aad11ca047473a407585fa2502028c2fd1271012e02580510066008c2bd8abc80970144025803315862afc30b8463158e16cc014903f030a1c5c259814480a3118c028857b009600cc014807515b2185c0568f77155d01d6025803300ea3ddc1d7903e80eb3ddc81f84b7232a2a9c07f812e80a3008c019804b0ce2185401480ad1eee2a92025c0331efa2b14025857b00a1012e23180331efa2b8c56f899f00962b5c03a8adb14b215442d986b880eb154c035cae315ae186c56f85b30e2e124c27c821d0e4e2aea029cb7b232201bc5bb40519efa00cc025c023159d00ce01180890066012c02880530a0201ac17e837e80a70bf44ad405180a215ec0258051056200cc7be802308ee0eb2028c04b006602240118b4b08c62d444dc8b5f1eee29e41d78d4d0f2e1e543b88ce701c62d5c17791b88097012c18e901f0a4a118c025c0330976014c02580510c4a3b0430b80ee80a3012c02980330196008c1768f77026e12ec2a9854700ae1c0c03a8051033a3c4c3078201235a0574362834b01de35343cb872d05fa255a077c2fd12cd038e10681370aa61bac3aa838b054e45f4795850b1e25014e029857b019700cc25d808900962dd46a685970f2d01a61e08d9a80a73ddc01182a90066012c5b38b1b0c2e02b2025d0f1006702247be802300962d745a680330af601aa019cf7d0046012c5a6808916ba26ec5b088fd0c562d4c065805312ba01a40f08b15006604dc08e830f14f60e248bc86e10dc6015c3ba873300ea11cc5ac85fd0b6e30da065cf7d1662008c5a688fd1376014c4ae81e104b62c54019811d181a1a841c440539efa008c2bd8b4c8097012c12f805280df1544335406988c218ac186840b04a6426c18783fb0879014e7be80cb00a601bc0258f77043611843158137061e038c8bc82b900ae01d403480ef03c203e448691911656)))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c676417b9efa20cc0428081039a3df4435817b10c63acc3a386f7204d05ee7be808100fe1f5c0e8817b0d3a1bb40e941d183a207347be886b03be227c04080850106075427284e3089e13dc29684cb0c4e19640b58901192507567be81d483bf07340e88f7d10d602040428ee703ab1d1c37b81d3a04e20ca0e8cf7d10e90736040807f1efa20cc81386f30dea1b3438f86a30fae3b3c0be8863022e3c643ff81c98696021403f808319da22141ef836b10a9071e67d84ae83771bec313846b0212172c25041b58c7629a20d7cd65065d06b60f383528337145c0cd91ea8353112c0688657051217b202cc0591c61068e00c8a34833b0c2c88d409d986a027201ec019007905c60668170815f03dc0574025986a00920c9c07f0d7d044e189811282e3033c1d0409f9efa054c4b54029813e24ec035857902e21534014849920fd0636035818d04360bf42bc80f8831b01ac00c818d0af624720c6c2f9031a3df407c418d8af601aa0b8c01913d20be47be8ace825f00641b0410d89a63e9c8e040ed80320bdc522408d803227547be82f914f501d60b8897e80d33bf4006404d809a01d40df8069011a3a4421c91c681cf00640c9408785ee287a026c04d036501ce0868942809b15ec0268069037e143c2888513010e01cc076408780d2013403a85790012144428987310142067427b81bf062600640c6832f025e0c24073864b010e1edc2a887710b22163c3e9824b135222dc4d9815f0e85021e5808b41151624244e3809502be3022026c07500d20f2c2bc8511010e006c01681ef009a21b442b88930fda1f640fd8800833b06742bc8511003600b403a8069034607bc00641a3911a22842db8892833b144c2d4819d01db01d400680ed0ade17b429d830702ca19920cec069037e16a41c385790bda10e40048019065e119c0c685b7032725a417b8a40831b00641264075887606fc856807523d61454647844d037e42b403a85e7030b194c1974181a136343203ac069037e01d40df843b215a01a41db83ed0826143464783b10bda1cc42f5410f9d0233f408740b38aaa15c2034cd9100d210ec0c080b3065a0606034843b099e1522059c0b30bd90236283854480d300642a980690ae215ec0c085e518623bc40c28ec5011906166568d251d5640c20c0c55300d215ec2b881811d5609520c0c553196601a42bd8571030203348d18d5d078d06062a980690ae2084c192808d234501a62a98d9103021f6c659806920d2131c301850f092a1522034c1810a0615bc84c8068830315bc11b8cad2132349c7458167067a0684197417183ce28d20aeca030852291a0adc01902c227720a9c01920e5051e01a802103e9050e4d68019140e051c0a182f7128e2c3c2be84051619051e31d8a6482870be458a4137a1a2252a019c03312b904262918e2a81cf106c32991a8815f14f48c0405789b20f3a004c9c3120e2a1c0578b65001205445b740098012015c0738afd150e241c00c8a3b028e2d4c0a1815316ee223416e40af815e023c004805701ce2bf4543814716a6241c00c8a3b06d60fc4084801503062cec2f2811518621e4c5bb410981ce2bf402b80af011e00241b583f1087e006451d8a87057e270c4468b6f0d0204a45bb40af80ae006451d81090012015c0738afd150e050c0a38b531386241c00c8a3b111a054c5bb80af1676057c09b82dd16dd04de12587bd1da633b2057c137015e2dba0a9c1150f4a05dc59d40e780ae006451d80e702132d9417b857b12c9039e0a1814716a6473c0b889c3100a241a02bc05702122d940a180e68213241c4e1814716a62dcc02b8afd012a10a4221810906960dec876410980ae051c2218ad7003228ec15d8b7316a62bf421489c3120e0254004810903ba42945c0878b1a6605b41664109828e2d4c4e18b7300ae2bf42148907012a22240c18b6f0c6e1fc43c8863d18ce30141a683590e3e1bdc14d829f0b5e43bc2c58a871d7e1b640ef815a80af002402b8b65028607c434140578a5600262e1801914760aec58e8907028e2d4c4e18889105e05745b2805716de18dc3ac878b0f0234cc17b82cd12ca077c0f28ad7096a3bcc843834f08a615ec3318b73085641741e985e3180a06b4004405782ba2d942e18b1d120e051c5a989c30aa6054c57e82d5012a000c02b8107021241dc5bb8635050e2b5a0a9c1810aa6006451d818516ee1e2c0a982f7167625942bd8726830b241c0a38b5302762cec1818a8682bb170c00c8a3b0576458c0ae82cd15fa1b943038b6f0c7a060631a863916ee04ec59d417186ae2b5a0aec3d1163a170c80182cd21261b8c2b387330d11051e0a28b3b028e2a1a0a9c451057634cc3978217059a41848e94147920e057c00c8a3b188606cc5bb84f706161e3c15986f507ae2c720a2c5070365050e31d8a86826f270c12582bb08b6153c8b190d30de21dcc18287bc8267091c3d384e4825f187c30d8a48825b233408e8a108203047422b40fd948a000451940cb897a0cca052c0a50ae502d657e8b0320b22c1a056d16112c207844df406b825e00647be809f00d602b42ce82f9001a25bc4f081eb03da077445e880b0052025402387910e3e19bc05a841d0852279c0718dd313c612cc0c040b5848e0f741d28e4b13da162c2ee40ad9efa267c065806b1efa2a7c00c89f1025e) (ReplayFast.packedGroup 6 0x343c986270aa61a442cd80190a7d00a611a801b001a0774313849f0052006403587590ea6026c2d4865509ee016c0a184bb0a8207cc573405b897214c476085f50c3227dc02d88be8137127c04d8ec10be217cc30c80c11dea44c4152897103a627f2060c107141d026e1d784b9020d015632f82c68053003c2bd801a801f006c00690a50c4e08d40b5862d171e357402a8165013600642b782110252347401c800f039200a419480e501e605ca04dc235003600343c98d5d0b36127c3138019025e026c0a981e50181015611a801b001a1e4c6ae859b093e189c010801900aa04bc04d815301831d6420440559d562e3c2598459039e04cc2348482809f07ac1058244805b08fc197402b84860cba00ec6590836195a00dc62d0b02161400d80c1003218b4000801d01aa1c6200ec001034e08d4158800100fa075418482f9142e28bc6a687950dda0d7c463401b803a00b400d802b005e01f47dc82150249007631685810b0a013c06d82b103aa0c8432986510bda10dc0138147003a015410284590249013e31685850b0208d471582b110ee01f40ea83210b7e193c2e2844b0bca06f403c80fb1782147c02780c707d20b9c23d8140818f14fc1e740c1856206fc63b85830c9e07ba051c01d02cd021631887971d8202142064073897612d4584407186d202ca010c45900460304010836b21d215ec2bc8371014615ac258806900e201ca060c0210ad615ec1b583690046031c07c908d064e030207cc0f91db9031e1b583690cf2125c0f48111220e042a010c2350046036c82380210b8a044c8e4801900fa04a405c81311fc62f0422c80230b8a47242bd8579018e04ce02a90f2826310dc32e41138042193c2bd800e81f3194400740218042407c03e857901b615ec01190470c4e04a47158459049e060416f90f3018d008680f807d003e00841ce40c7801a01ce01c80728047154c15680f9004642fc156837106d60304696803103ae3b6c19391b71ffe19440634023855a154c01180f98f2615c2011c04d1b2215e485f857b055a12c40118f87056a0cf484c83bb08ce003a011c3e30046447c12b40db863e171c74c40998976050a02cc1cf00b2139c24140819886189c4328081025202ec15a809902f20bea04cc081164629a435880990de21bcc3af877501f20c7450882f71296002459180f906120af443281290aa2036c2ca85a91ad6093c2bd8aad15d20cdc3e140f99d3216a48aa800881330af48e08c7b061213743874081836a2c9c3d2876f01022c8c07c8a68810329a459381b50132020458c4099857a06d43d286ed0aa6026455685a9020f09240a140f981ea0022076c107026101fe03f904881bf08042c2409fa15a100c6e640638dda1cf40af81331d7d011600c818d0089016e08e816f0599012e5b68903169a045454140399efa0bf400c82f712fe012c10d801905ee078406f8039025a018a01cc2f70032233410d80f905ee037c00c805b146a078c2228a4100721ad4500405b8436006411b803301f20bdc06f845b013e12141a5805a813f086c04f80df8c7603b204fc2f7003225fc0f0811700c71e2c699815a80b70dac5008425100a25fa025c2f703f63c940f886390436006410481f500c60bf407c804b2222116402d8a01119a10944bf8eeb1009012e17e81fb1e4a00640f8821b041207d4031809f12fe03e4025852b01be003c12e830913ba465c520404b9e4a00644bf81e103e218e450084250f16309c6f48d3309f22924313811302b623340258c06813f0bf403581f103f6086c792820903ea18e400c81f7013d018e10d805f1e4a006403181171e0e04b2031c639003228d40f180628413086c0fd8f2503fa017c00c81f1146a078c31c820d1dca04b4104420d83fa3c9408b820980be00640318a34840301342c341fd809a3c942c341fb9efa07c410d82f7099e07d400c82fd05ee086c25984cb142207ec007830913ba0d1446641fb85ee0bf410d80df8032292450888cd01be03b20fbc42b053a25fa0fac019025e28aa0f8c2f700323df417e8a1e83df194c3a741df81b2063400b41d3857a1ed20e6c01921f904de00c82fd05f2248a06cc0d91efa2d1a06cc01921e9024e02f892c801f003c27b8092810f021c4aa40938c4e1962007c1cd03be03b426e86f9003239c401981d3035607bc4aa88af02be071406c800f0126113c09b41ef8df2006404382f7119a071406c8093089e045c867812c83a707340ef80ed03a6027c19782991d3216a426b41df9ce2137417e86270cb213dc0ef81e58032049a0efc01905f2248c452891b04120ba20e9c01900fa074c09441d583a6080c32340878032021a039c8af122e01cc35d80e70c0224c20e9c2b50901074632c8657083617942f38203065e06f40d441cd89a2341a076c01913ba0bdc4984073803201ca04fc0ed013d072645282f9115d05ee7d087211d71020e2148183069616c43ef8c0481031014004407f803201fc040808305f23b0c40140858eb21f84220407f82f602443eb81d1112202144318637010201fc6e740858fae1ffc0e88891039a2214040808500fe020c4198c7b0de61b3438f8775039209ac34a8594839b074444881cd0ffd07463eb87ff010201fc0418833204e1bcc37a86cd0e3e1a8c6768ecf110a218c0e486930305073603f80831d7a)) (q (ReplayFast.packedGroup 6 0x254541802716d6310c5a6802502f62c641d2811d1d360c0c0214027804e00b6313823304ba1cda013cb691506240c2c480270086057c66089be804f221c09480b90422189c230851b04be0a14640853f1ed500965b58af90c76009401383a51dba317c27b84b30235009e31d87ab0e4243bc4df402596d618ec57c863d0d4a10a4021815f004a20144df40258696009404a89be804b05b40be401592062c6408e8a83060608c4021400da016010a003c4cd1a0d001611a80428003009c000857b000a001c51e800d002a3b02006c001001a00140138045096612ec25c802502860be414085a6802b001c064400d802a009c000800d03d607b403e80e3000a001c3128045005a12ec17c839b144e27e4516842705b100b6003836c802b00140038045002a016c3128ec1207e186403040158002009c0df800d03da09042678054800b00040138553002a00ec0068007037e00b40028ec501dd00ee00a800100a2001c01d803d05f207fa01ec0450972429a01dc001000e00542a9903f0966374c0d981b90076017463b401585f200f40138001008a005425984bb00b600944fc8007084e28b42498a24802b011402f8007002a40fc030ca130a62280a00ac05f0002001c81f8a13095a0d2c00a870b067d017e000852b0002110c81f8007130228b4501815d05aa233c04a84cb185900f600382f922ca0e6c318879905f2058c5234027804e000404d8126804f001c81f803c8003001c0008377004e017c0008045097608dc820405f804e0114056814500b5009e0008027008a02b425c90a2804f001c000802705ca0be402188c713ae1eac0af83d6804f009c0008007008618b402280d50996017c82082f9146e375407e405f80020fcc082807d0002001c02182f912f2231c51b89d714460b6c0af84f90612330402f8c9f14620ac41b1820300c1009e0008045004e0d4404380ad09720be41838a08815b0be400080070159021e0008007010e0dda056d03f146d021e00083f300890016692800480ef0d5c02240738b660022021c01900ee1a2c7be804300e62cdc4d981e70df2344a03bc0431efa0304039cf7d0086021c5778045015a0dac50f800900ee1be453880b101b201cc6218b3080e7189c03981f2815b010c7be800900ee287c43680ad166229c400580d9016316cc63640ad80ee010c7be842b0aee036437c8c050b5216ac5a081830f2630c2043c0431efa26cc4798077012a021c59880ad0c7e077c37c8a710eb205ec3c083a5075200242d485ab1de22d02056c0d9204619bc02292010011021e7be804311e601dc4d98c430e521eac3908087161202763558044810f13f4183841d033d010e021800701b2185431a87590f2e011431884b921ed010e00380d90086011430a863505f2285425d8ec0808701140568087000e036403b82f912ea010c17e809d1245010e31a802713ee07743ac8427008e1e0489085dd048e010c50d40779efa02c403b8b4500022cd203bc0b11efa01dc05e80c1966e3df44798b091366079c03f8100817f0d74319820e80ef01dc05ec0b1010f00048a9407781623df459b8f7d1366079c50f88f3010e01dc06c90230ec23cdc0044077936601dc5a0815114e101de06d82b11366079c15d85bf09fe3e1c37c8a710012126c2a6861f00ed02c67be80b1168a3df450f82f70af62552058c1cd0af604da056c2f91185000e14580028137133c0fe409987320112042c0bf22b901fe1ad804480d7017c05640698b66186c0b188e70eb2301438b876b0f0206543a285df04fe01fa022cf7d0089005e0348f7d0abe005c1ad800716b2173481b8a8b04e2079c4e34069800e2c8c79284b30286157c3138017081a01a450681f3164215fc86540698abe001c59180171e4a12cc42f8627063a21dc80f84f70b5215a40e88b2080b712e404c40298876323c11a821323de108c7538432801f00640de800e80372dac547915d036100460f38a82801f01f40dd40078032003c03e801b0022049c007807d003600440038235093e00e41ec8ec0803717042888e7106520ada008c0110036003c11a8627000e00a405e80c70cba127c0628ecd00b500a6008800f00fa08d40038627021200a41a0405b810a44745054029882a031a008c01b00fa15ec00890fb0211004601482350c4e006c00380bd018e15ec0f6856f002100a600d8627001e001c02d8029051603cc07b82af017a02ec2bd85d10caa091410c84891aa5016e07982af0036189c2ab8219048a15b400d402980d214d401281eb22e211e48ba40078032016c00d80230aa600a4313806905160e446c881bb0172172c2e48375019601e4139814d000e055a02dc01b0aa6189c01480230722364432b86550b3e30c418f8321082633bc0654029803600a401181eb072100a600d800f005202c40118d910c5a11942ba85868053006c6c885530c4e18441648eab037606f403c80ec801f189c00d8235001a006400785530d220e7c29f8cff0c221ee40698fda801f003c00c86270052145400e81711da900a600d800f009a1982007c0190036003c2b6800c801f189c00d800d001e07ac0f6805b005201f418a8611059245c40108235093e01ac79187590ea600340698ec10c32026c060854109ee132c3c640c18c3217c4046897703a6289a04dc9ff03e627e202dc2350036) (ReplayFast.packedGroup 6 0x1be004806f002d01ce039819c808f1e44041871f03ba43bc3d78046825b031c08e80d880d3012c034412b8c720114116406f82de01ba08bc8e701f1028e0228081068d027e22880810215024e2288d37224501a602290c48037006c004801500020604049401b802a002400d809f03ce310c082863502ba086c0348014813f15340008f37032e1d943728c43000203cc2ae815a8037000400d40939e6e1d94372803900d60b3415d809281230eac00b4001837e02446218001006a047406386350a12062c31e86f7013e005c01f80a2813f14240c586350c7a1bdc3ac87b70f221d8400c812d0616212c30e824711ce16a4618801500fe079c0958566806b047406040018a12054462180ed0c6a021c04f82b10f221b3414c80d9022e05d400080351a01045e28486350c7a1bdc3c780a3803204b2000c18b04d209b4123800103ce30c400a409f9886142406c80ed013e05f400c812d014301cc636409f98ee027c00c8d64813f14240c5804d002a079c63b808702a6045c04f81a301420dcc0bc858d182a068405141518a12024401c8147833e04ca078c0f1020904360888635017b02f405988050265009e2bc800702e2030c2a9804d006202f40c68195004e1fc4345809a806303ac148810d00aa00c45f64027817a06340ca8026827701dc402412980ba13dc81284b302d211fc478810c808b12d4022404389de010a086c4f30085040627a804281d70f0402140e98a32010a066c5070085030e23080428127006404940a585260c9201ac0cd014900be01780348067006401940a58186029203cc42b008900f609d8042805b01bc004402383060d2c3bd80448043007c166401381da045418580d8800f00647be8007005a005a003c03d000e01f4011801301ca00242a8868b0042005415885610eca1b9406a811702c207741228079025100f600f80070042005400481e71e6e1d9437282f10599001e00380230012011401e857b002900f631381e71e6e1d6c376876f01d2036401e80c681d30af40864007800e008c085857b002a01141a3818b0d6d007e15e82bb01b5004e011857b01d205dc00b8045002a338c0fc800901d6007c3138d53089e004c0f38f370eb60cd406d81510159004e227854d01ca034c15e861f06723aa433d81450b520d2c32a845d002503ae011807d04720bac0ea40e999c62274302855b0431008e07480230b0903a600b80090aa2189c01c80c503a602ca054c6550cb216a40e540298a36010a003c2350426001c21d8c8f0c4e3c2c0cd85d3035203a407590ad030a3732003ccbb000e00a40a3804d002a084c00b814503ce04c40b38f54805308d41e886271e1600a42df82c3015224042ac4029800e08d402180170756001c00b804d002a37b401485a906f900a600b80450abe08d46f68cbb008616a401481730892079c0a240299bda171c31382110876066c014402587a20e941d5804309f6009201ec35b020100d601a83648003000401e41a78002324200ac001002901ce00080728037000400d401180020042040c0010101068e00085ce833f00042d04075800201d20adc00102b500ce0008032825b000409640f1800203c2004c001001102d600080b4832b00048ce418d80021f12024c0010091014e0008052831700042904181800245820bec001208505ee000821c82f3000413a417780021d420b9c001091d05c6000838482df00040c5406d800201b20b5c0012321059e000915882cb00043ec415d80021ff20abc00110e1054e0008864829b000444d414780022ba20a2c001135104e60008b02826f00045794133800222ba098c00111d104be00088fc824f00044854125800222da08ac0011421044e000895c822300044b6410b800226ba084c0011391041e00089ba820b00044e540ff8002200207ec00116b903ee0008a2a81f300045be40f780022c1a079c001152503be0008b6081db000459540e78002298a072c0011315038e0008a8e81b700044ee40d9800229a2069c00112fd03260008a44818f000446a40c5800224c2060c001121902f600089428167000448b40b1800224b2056c0011199026e000894a810f0004476403b80022c9a013c04b0fe1005e0008019148200ec54589c7002a079c0138909002e2dec1468061828a010a013c00112120af400b8b7b225a2d6431e87a50dca00641668a410b9a0454013403b80022a2c00b8b7b007603fc00c87b714821274112403b80022d640308001002e2dec5bc80450aee002200bc00115160004484863b002e00ec4e3401780022c8c621801716f2189c31d8b59008a40dc0f940178002005c030c57b01cd005e62180011516000431d89c71212005401d801680bf0d9c059405d88b6010a02dc1390085000600c800080ab13b402140518a96158a025c355008900f629086b1023a1b3c2e640258d323c6200ac0250086240c541801516da0a340d14025828a0092013c1770085009600a8019146a012c0218461004a2a0c00a8b6d0616009c276827909e5009600a8019146a012c02180251632240c5b68045169a18d41438af8804f2a0c00a8b6d07822da43d489be804b2a0c00a8b6d0c6a09da00ac903110e00540058b4c802b0094541863b137e009c00a803b8f561e2c3518d3301aa132c13e8117008605840af8fb11d85009657c89bf1206))) (q (q (ReplayFast.packedGroup 6 0xc407e803b0212002c00b824b001a057c0cc8c7a801b00a400680c30152196412c854b20ed002e07c817d024e038c01880fd001600ec181803c8063002c01880e30212000401d8127037e01840af80410d3a1b6c3958ecf02c230348e9808f03ba12cc1a583ef00be060c297805680831bb4228815f00c6020a018c03b01c60af400a81270082033403f8031010a12cc13740418076038c228849d024e057c00084e10e8200646998152801700ec09c800301f218d431e86e50096038c0208015010a0de40b0800100150106001804101c6006406480f90c3a18d431e86f70616212c03381168083005c00180f90c6a18f437b8109000603e400c80c9007e038a01ac015008a01fc0e1403382b213dc02140318186010c1288054804b00c4001400b81fa011401d4005800e00142678ded0c72002c74285a91f560532007c029001a0e0c32c40038082000c8108775001e005c02c800f002e00940018041003614a4003863f028a042c0368032801f010431d802500361e2c699800f0c4e1bec01a810b01fe062c0dd830302c2006401c80bb0172030c0ee80b30ef2032a01ac0410c76009400d878b1a660af4040811d02c2079c01180148007003c02082bd0036001c09c817d021200ec04a8051002e000c01a801480a3001c0078109003600ec02082bd0c4e092c00c80c9001218ec30f8551015213dc014815f0125003e028800f026101460038126801f010400d863b004a1e943768087024a059401c813300a2005c00781bb091a0c24407815900d20032028c04120421dd402d40338c761e94376878b0e5e1e4438f8069008a012c8a2811b1de621cc2d883e11f16062406b84f7023e0e941d38505089e1d2c080867d02b231ec04b4025800e009407e8e71061204e4002804100020424093835f1d8e1042012cc43008200640288017006604dc083916f01f6092c032805d025e025403a826b0d961b2469986ed0ede058475f8593034e05640124075812a005c12582cb00ea472c1ca8c1f05a208e460e4075865e06ac004817f0eee03d2032c051002e010418491c10de61dd402c405d8b56002202dc04100b303d400440519886010409781070c76001c0288015026e05ec09d40518036041c09b812f012a069c001404f90260052001c6270aa60b540014047808e024487740418082310c0464041809e16a400380e3000a0ff43af80e700821eac39080e5018e43bc1d283ab002e011c00a801100a2167a027c04101ce001c07187910cde02aa024c0e70f561c8406390ef074a01943ab8077002a011c04e80d900ba04a402a40418c72001201bc63d0dca00640ad403583ce0d7416690930dc61ccc05f40238f1634cc16681dd004500c631c86370052016c00b402f80b603ac27b83f4805700d4076401b899200bc015801b03ba0054004854d20fe0bc40a8402f8056006c22c86270996016200dc01b083a13f4264802f00361074027817a805f006c20e804f0081006e03a802f099200dc01580150032132c34180d506960f9c1f1801b0bae10fc03e90e3002e0d8c71e859f031e029c0d2820280371324015801b1f2e0d9426484cb00921a0c1a580d50056005400c845921c6005c1b185a503ae32940184075806e01d42218041899200ac003801500820d2c03b80f7028a05b405b4041800e00540b8804080eb41a4066863900560c1c1a584c900820052018c01521c6005c0b880310c7a1d6468986f70f6e01d403891e101820d7c079404f81aa00ac341834b08b2132400a90e3002e3e341b1804f006101c600a81e701e100de341834b099200ac01b404f8c7201067c88008806f005400485811f22001c31a8b8503ce0412015c4cb1e0e00ac2b78682805700ac02084cb08b201c48ed86090af61a0c00c807d044200dc68e810f1c5a3cac067901903b2442201bc4c900560104265868d009a001c341834b0af605c405e8123003212bc0038037029202240d7807a806f055419680af2032087a015c68d0d060da4265804108b200ac30491da8057132402084cb014a05ec221868306d20b5c0908123194a00ac0aa81b7037a02d404c8b9101a200dc0b48e192256161c8e2804e8133106c20b84131de205bc04c40b58d060da409084cb0992116483c823d1c5a1b4c02a820702de336c64e84db19bd00ae264804109960b5c65280a502f61a0c1b4834b0242048c0a4802b1a2a02d4257814b0da6076c123806e816b132427b841b01d2104c31c8ef10f561d6400b87210f6e44fc05a402b89960b5c65284c9014a05ec34183690696071c5c880370072043426582d701c2469c015823b034a10bc0ed40a5837e374c06e81c102a9026666c8bcb01323372020c68d00e20064020813d08b2037c2658135044213a42bd8103014a13f4834852f094a128c6a980ca8207132431c800d02e10296264868302f60d2c00c8041044204d409f813d08b202942518d53029e0c9c25e801d020502962648683099605ec1a5801908b20294081862705ce129a081cdb5065e0a640ae40a58d06006422c8d1d097a05040a7832f0c4e029206fc1230992006402081030916161c2b8800702e2037c1a58039017b065405e415d8f563c9c390813902122f1c09340b181a60784058415b859a00e415d80b082a70054042909f0191054631a85fb035a0412041cc7b002d) (ReplayFast.packedGroup 4 0x1e94376873d0006050c0ab812f08a2352c1de815f06be16ec272818704f6373c1ff8192801318ec31387a50dda003a001c63b000e18f437282bd0bb2000c00480ed0056041416681e7002a008c0b5806e8013000c31d87590f6e002400c800a801300640038009002f028405640098c76001c3c887750032002400b85ad18da01640694009857a18ec08e80230069000e313863b0f4a1bb4007802709ee189c001863b000e1e94376873d0f221d8429485d9013e138426f81c5074a049401c813300520c24180801d0cae16a40048015006200b400b403186ea0cbc246819106810026409800880530af47228c3f048e005c725804f0011009e313863b000e19542d480791809003600385d9001205bc24980528017001c07680730229001e01c800d001615ec00a800702e200a403f8027096600c400081bf0a86417c0664031808a005403f800b000e0d1c83582ab08d900a6005800702e2005408584050011009e005857b002a01fc00381711de6062c0f38378801b002c003809b022202cc31a80c5001a01340898133028e18f418180370dee006401380b1007e005a006c00b000e044431a806b028e00da005c00b01c600ec093803101fa18ec3d2873d07721d643db863d0dee006406480c3044a00cc3c7400b81c60af407c8627024e)) (q (ReplayFast.packedGroup 3 0x60018001011a001c0638011000a03cc0b890230e3e002407380470091002600180d9000202340968007000a03cc0b887590f6e004403c80450256022c017800c800b000c000808d000e03640968627014601e408c84f70caa16a40128c048003310c00c800301ca000c079800301b2058c3978d330002000c030801f01b611448e982cd042e0d2c0ee86850021000e00380030012001400c800b002e0302005c00b0c7618f437282bd0006002400c8005001e004c07887a5059a01c40208060801f002c31d87a50dda0d7c030400b8006002400c8005000e03bc05080fa801300040d340058012001431d87ab0d46) (ReplayFast.packedGroup 1 0xf7d0036000400180e4800300040038025000604b4002878a800f000c09680f302c6001669980190041))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29163 : (runProg 6 (evenMask 217) (s29163,get4 s29163 0) p29163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h76 h94 h96 h100 h107 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4248 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z938,Z5462,Z938,Z938⟩,⟨(R u7 Z1993 7),Z6924,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4684,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5574 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7303,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R Z5044 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5748,Z1461,Z1461⟩,(R Z2423 u43 43),Z3620⟩,⟨⟨Z705,(R Z5221 u86 86),Z705,Z705⟩,⟨Z1771,Z6083,Z1771,Z1771⟩,(R u116 (R (R Z2713 u100 100) u115 115) 116),Z3827⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4360,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5487,Z973,Z973⟩,⟨Z2036,Z6976,Z2036,Z2036⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4732,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R Z5662 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2233 107),Z7456,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3455⟩,⟨⟨(R u76 Z470 76),Z5092,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1589 96),Z5783,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2443,Z3677⟩,⟨⟨(R u71 Z745 71),(R (R Z5257 u86 86) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z6741,Z1836,Z1836⟩,(R (R Z2767 u118 118) u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4484 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1012 116),Z5504,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2076,Z7068,Z2076,Z2076⟩,Z3231⟩,⟨⟨(R u71 Z325 71),(R Z4956 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R Z5689 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2266 u12 12) u43 43),Z7639,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3517⟩,⟨⟨(R u76 Z576 76),(R Z5137 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1698 65),Z5833,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2501 u110 110) u128 128),Z3737⟩,⟨⟨(R u96 Z804 96),(R Z5302 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1905,Z6805,Z1905,Z1905⟩,Z2854,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5538 u93 93),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7203,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3319⟩,⟨⟨(R u7 Z342 7),(R (R Z4998 u78 78) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R Z5706 u100 100),Z1379,Z1379⟩,(R Z2318 u46 46),Z3568⟩,⟨⟨Z615,Z5181,Z615,Z615⟩,⟨Z1734,Z5852,Z1734,Z1734⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3780⟩,⟨⟨(R u26 Z875 26),(R Z5443 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6895,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2902 u54 54) u64 64),(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4322 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z5467,Z943,Z943⟩,⟨(R u71 Z2007 71),Z6931,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4701 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5580 u93 93) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2216 107),Z7316,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3390⟩,⟨⟨(R u65 Z422 65),(R Z5052 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z5766,Z1553,Z1553⟩,Z2429,Z3644⟩,⟨⟨(R u7 Z714 7),(R (R Z5228 u86 86) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),Z6713,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2719,Z3831⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4376 u93 93) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),Z5491,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2044,Z7001,Z2044,Z2044⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4909 u78 78) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1213 96),(R Z5668 u100 100),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2237 107),Z7494,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3470⟩,⟨⟨(R Z514 u12 12),Z5098,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5787,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2454,Z3696⟩,⟨⟨(R u71 Z751 71),(R Z5266 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1876,Z6766,Z1876,Z1876⟩,Z2825,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4494 u100 100) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,Z5508,Z1028,Z1028⟩,⟨Z2080,Z7077,Z2080,Z2080⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4962 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5693 u100 100) u115 115),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2271 107),Z7662,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3527⟩,⟨⟨(R u76 Z583 76),Z5153,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1704 65),(R Z5838 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2506 u110 110) u128 128),Z3750⟩,⟨⟨(R u65 Z840 65),(R Z5310 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,Z6836,Z1920,Z1920⟩,Z2865,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5549 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z7232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u71 Z362 71),(R Z5010 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,Z5715,Z1386,Z1386⟩,Z2334,Z3581⟩,⟨⟨(R Z647 u78 78),Z5188,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1746,Z5858,Z1746,Z1746⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3786⟩,⟨⟨Z887,(R Z5448 u100 100),Z887,Z887⟩,⟨(R (R Z1971 u110 110) u118 118),Z6900,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2914,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4332,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,Z5471,Z964,Z964⟩,⟨(R u71 Z2016 71),Z6939,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z261,Z4715,Z261,Z261⟩,⟨(R u71 Z1171 71),(R Z5585 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2222 107),Z7336,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R (R Z5061 u86 86) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u32 32),Z5770,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u107 Z2433 107),Z3651⟩,⟨⟨(R u7 Z722 7),(R (R Z5248 u86 86) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6719,Z1820,Z1820⟩,(R Z2741 u54 54),Z3839⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z5495,Z997,Z997⟩,⟨Z2053,Z7040,Z2053,Z2053⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1226 96),(R Z5680 u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2241 107),Z7517,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3489⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5113 u93 93),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1659,Z5821,Z1659,Z1659⟩,Z2472,Z3712⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5276 u86 86),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1894,Z6773,Z1894,Z1894⟩,Z2829,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4510 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5525 u93 93) u100 100),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z7102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3256⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1346 28),(R Z5697 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7787,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3545⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5167 u115 115),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1718,(R Z5844 u115 115),Z1718,Z1718⟩,(R u57 Z2518 57),Z3757⟩,⟨⟨(R u65 Z849 65),(R Z5421 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6886,Z1924,Z1924⟩,(R Z2874 u115 115),(R Z4096 u78 78)⟩⟩,⟨⟨⟨Z164,Z4665,Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5564 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7244,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R u71 Z366 71),(R Z5029 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1390 u92 92),(R Z5733 u115 115),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2345 u110 110) u125 125),Z3593⟩,⟨⟨Z653,(R Z5211 u86 86),Z653,Z653⟩,⟨Z1758,(R Z5865 u115 115),Z1758,Z1758⟩,(R (R Z2611 u118 118) u122 122),Z3803⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5452 u100 100),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6905,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2939 57),(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u115 115),(R Z5483 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2022 71),Z6954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z269,Z4723,Z269,Z269⟩,⟨Z1182,(R Z5657 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2226 107),Z7363,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3446⟩,⟨⟨Z447,(R Z5072 u86 86),Z447,Z447⟩,⟨(R u96 Z1584 96),Z5777,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u107 Z2438 107),Z3665⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5253 u86 86) u100 100) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1827,Z6734,Z1827,Z1827⟩,Z2758,Z3860⟩⟩,⟨⟨⟨Z35,(R Z4473 u100 100),Z35,Z35⟩,⟨(R u116 Z1003 116),(R Z5500 u115 115),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2064,Z7060,Z2064,Z2064⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4936 u78 78) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5684 u100 100),Z1235,Z1235⟩,⟨Z2256,Z7567,Z2256,Z2256⟩,Z3501⟩,⟨⟨(R u107 Z535 107),(R Z5132 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5827,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2480 u46 46) u64 64),Z3729⟩,⟨⟨(R u76 Z791 76),(R Z5295 u86 86),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1899,Z6795,Z1899,Z1899⟩,Z2848,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),(R (R Z5530 u93 93) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7158,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z4992 u78 78) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5701 u100 100) u115 115),Z1358,Z1358⟩,⟨Z2295,Z7826,Z2295,Z2295⟩,Z3550⟩,⟨⟨Z599,Z5172,Z599,Z599⟩,⟨Z1725,Z5848,Z1725,Z1725⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨(R u65 Z856 65),(R Z5427 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6890,Z1937,Z1937⟩,Z2878,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4670,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1141 7),(R Z5569 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z7298,Z2166,Z2166⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R Z5038 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5741,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,Z2404,Z3609⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5216 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1762 u100 100),Z5869,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2703 116),Z3823⟩,⟨⟨Z917,Z5457,Z917,Z917⟩,⟨(R u7 Z1986 7),Z6919,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2943 57),(R Z4228 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4315 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5463,Z940,Z940⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5575 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),Z7308,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R Z5045 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),Z5750,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2426 u43 43),Z3632⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),Z6171,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u116 (R (R Z2715 u100 100) u115 115) 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z975 28),Z5488,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2038,Z6978,Z2038,Z2038⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4904 u78 78) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1204 u32 32),(R Z5664 u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 Z2234 107),Z7457,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3456⟩,⟨⟨(R u76 Z481 76),Z5094,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1597,Z5784,Z1597,Z1597⟩,(R u107 Z2444 107),Z3689⟩,⟨⟨(R u71 Z746 71),(R Z5258 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u52 52),Z6743,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2769 u118 118) u125 125),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4487 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1015 116),Z5505,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2077 u100 100),Z7073,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4958 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),(R Z5690 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7642,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3519⟩,⟨⟨(R u76 Z577 76),Z5146,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1700 65),Z5834,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2503 u110 110) u128 128),Z3738⟩,⟨⟨(R u1 Z814 1),(R (R Z5305 u86 86) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z6806,Z1911,Z1911⟩,Z2855,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4583,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5540 u93 93),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7204,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3321⟩,⟨⟨(R u7 Z343 7),(R (R Z4999 u78 78) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z5707 u100 100),Z1381,Z1381⟩,(R Z2319 u46 46),Z3569⟩,⟨⟨Z620,Z5182,Z620,Z620⟩,⟨Z1735,(R Z5854 u115 115),Z1735,Z1735⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3782⟩,⟨⟨(R u26 Z879 26),(R Z5444 u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4324 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z944,(R Z5468 u115 115),Z944,Z944⟩,⟨(R u71 Z2010 71),Z6932,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4702 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5582 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2217 107),Z7326,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3422⟩,⟨⟨(R u65 Z424 65),(R Z5054 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z5767,Z1566,Z1566⟩,Z2430,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R Z5233 u86 86) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z6715,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2735,Z3833⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4396 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,Z5492,Z982,Z982⟩,⟨Z2047,Z7011,Z2047,Z2047⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z309 7),(R Z4914 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1215,(R Z5669 u100 100),Z1215,Z1215⟩,⟨(R u107 Z2238 107),Z7507,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3471⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5099,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u96 Z1640 96),Z5788,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2459,Z3707⟩,⟨⟨Z758,(R Z5267 u86 86),Z758,Z758⟩,⟨Z1879,Z6767,Z1879,Z1879⟩,Z2826,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4500 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5521 u93 93) u100 100),Z1032,Z1032⟩,⟨(R Z2081 u100 100),Z7083,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3237⟩,⟨⟨(R u71 Z330 71),(R Z4963 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5694 u100 100),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7666,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3530⟩,⟨⟨(R u76 Z590 76),Z5155,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1712,Z5840,Z1712,Z1712⟩,Z2507,Z3752⟩,⟨⟨(R u65 Z843 65),(R Z5312 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,Z6877,Z1921,Z1921⟩,Z2866,(R Z4092 u78 78)⟩⟩,⟨⟨⟨Z141,Z4643,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5550 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z7233,Z2136,Z2136⟩,Z3327⟩,⟨⟨(R u71 Z363 71),(R Z5014 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,Z5716,Z1387,Z1387⟩,Z2336,Z3586⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5190,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1755,Z5860,Z1755,Z1755⟩,(R u116 Z2589 116),Z3787⟩,⟨⟨Z894,(R (R Z5449 u100 100) u115 115),Z894,Z894⟩,⟨(R Z1973 u118 118),Z6901,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u116 Z2923 116),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4338,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u115 115),Z5472,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2018 71),Z6941,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018⟩,⟨⟨Z264,Z4716,Z264,Z264⟩,⟨(R u71 Z1172 71),(R Z5586 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2223 107),Z7339,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3428⟩,⟨⟨(R u65 Z431 65),(R Z5063 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1576 u32 32),Z5771,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u107 Z2434 107),Z3653⟩,⟨⟨(R u7 Z723 7),(R (R Z5250 u86 86) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,(R Z2743 u54 54),Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4415 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5496,Z999,Z999⟩,⟨Z2055,Z7048,Z2055,Z2055⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z317 7),(R (R Z4930 u78 78) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1227,(R Z5681 u100 100),Z1227,Z1227⟩,⟨Z2242,Z7518,Z2242,Z2242⟩,Z3491⟩,⟨⟨(R u76 Z525 76),(R Z5127 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),Z5822,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2475 u46 46) u64 64),Z3713⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5290 u86 86),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1895,Z6775,Z1895,Z1895⟩,Z2830,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5526 u93 93) u100 100),Z1046,Z1046⟩,⟨(R u57 Z2093 57),Z7145,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3257⟩,⟨⟨Z334,(R (R Z4972 u78 78) u93 93),Z334,Z334⟩,⟨(R u28 Z1347 28),(R (R Z5698 u100 100) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2280,Z7788,Z2280,Z2280⟩,Z3546⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5168,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1720,(R Z5845 u115 115),Z1720,Z1720⟩,(R u121 Z2538 121),Z3759⟩,⟨⟨(R u65 Z851 65),(R Z5423 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6887,Z1925,Z1925⟩,Z2875,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4666,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5565 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7258,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u71 Z367 71),(R Z5034 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1391 u92 92),Z5736,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2346 u110 110) u125 125),Z3594⟩,⟨⟨Z654,(R Z5212 u86 86),Z654,Z654⟩,⟨(R Z1759 u100 100),(R Z5866 u115 115),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2632,Z3805⟩,⟨⟨(R Z913 u86 86),(R Z5453 u100 100),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,Z6906,Z1977,Z1977⟩,(R u57 Z2940 57),(R (R Z4205 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5484,Z970,Z970⟩,⟨(R u71 Z2023 71),Z6955,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z271,Z4724,Z271,Z271⟩,⟨Z1186,(R (R Z5658 u100 100) u115 115),Z1186,Z1186⟩,⟨(R u107 Z2228 107),Z7366,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3447⟩,⟨⟨Z458,(R Z5088 u93 93),Z458,Z458⟩,⟨(R u96 Z1585 96),Z5778,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u107 Z2439 107),Z3670⟩,⟨⟨(R u71 Z739 71),(R (R Z5254 u86 86) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,Z6736,Z1829,Z1829⟩,Z2761,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1006 116),(R Z5501 u115 115),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2070,Z7061,Z2070,Z2070⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4952 u78 78) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5685 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,Z7570,Z2259,Z2259⟩,Z3503⟩,⟨⟨(R u107 Z538 107),(R (R Z5133 u100 100) u115 115),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1692 65),(R Z5830 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2485,Z3730⟩,⟨⟨(R u96 Z794 96),(R Z5296 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1900,Z6799,Z1900,Z1900⟩,Z2849,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4568,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5531 u93 93) u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2115 121),Z7176,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4994 u78 78) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,(R Z5703 u100 100),Z1359,Z1359⟩,⟨Z2310,Z7836,Z2310,Z2310⟩,Z3563⟩,⟨⟨Z602,Z5175,Z602,Z602⟩,⟨Z1726,Z5849,Z1726,Z1726⟩,(R u121 Z2551 121),Z3775⟩,⟨⟨Z859,(R Z5428 u93 93),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),Z6892,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2888,(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4674 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1143 7),(R Z5570 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z7299,Z2171,Z2171⟩,Z3359⟩,⟨⟨Z386,(R Z5039 u78 78),Z386,Z386⟩,⟨(R u28 Z1403 28),Z5742,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2409,Z3610⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5218 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,Z5871,Z1763,Z1763⟩,(R u116 Z2705 116),Z3824⟩,⟨⟨Z924,(R Z5459 u115 115),Z924,Z924⟩,⟨(R u7 Z1987 7),Z6920,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2944 57),(R Z4232 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4316 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,Z5465,Z941,Z941⟩,⟨(R u7 Z1996 7),Z6927,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5576 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7309,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R Z5046 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),Z5751,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2427 u43 43),Z3635⟩,⟨⟨(R u7 Z710 7),(R (R Z5224 u86 86) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z6383,Z1788,Z1788⟩,(R u116 (R (R Z2716 u100 100) u115 115) 116),Z3829⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5489 u115 115),Z976,Z976⟩,⟨Z2041,Z6987,Z2041,Z2041⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z304 7),(R Z4906 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,(R Z5666 u100 100),Z1205,Z1205⟩,⟨(R u107 Z2235 107),Z7458,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3458⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5095,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1605 u93 93),Z5785,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u107 Z2446 107),Z3690⟩,⟨⟨(R u71 Z748 71),(R Z5261 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6764,Z1871,Z1871⟩,(R (R Z2770 u118 118) u125 125),Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4488 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),Z5506,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2078 u100 100),Z7074,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4959 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5691 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u12 12),Z7659,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3521⟩,⟨⟨(R u76 Z579 76),Z5149,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1701 65),Z5835,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2504 u110 110) u128 128),Z3739⟩,⟨⟨(R u1 Z817 1),(R (R Z5306 u86 86) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z6807,Z1914,Z1914⟩,Z2859,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4584,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5544 u93 93),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7209,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3322⟩,⟨⟨(R u7 Z344 7),(R (R Z5000 u78 78) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5712 u115 115),Z1384,Z1384⟩,(R Z2320 u46 46),Z3570⟩,⟨⟨Z625,(R Z5185 u115 115),Z625,Z625⟩,⟨Z1743,(R Z5855 u115 115),Z1743,Z1743⟩,(R (R Z2584 u52 52) u58 58),Z3783⟩,⟨⟨(R u26 Z881 26),(R Z5446 u100 100),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1957,Z6897,Z1957,Z1957⟩,(R u116 Z2910 116),(R Z4172 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4328,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z945,Z5469,Z945,Z945⟩,⟨(R u71 Z2012 71),Z6937,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4704 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5583 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),Z7331,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3424⟩,⟨⟨(R u65 Z427 65),(R Z5056 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1568,Z5768,Z1568,Z1568⟩,Z2431,Z3647⟩,⟨⟨(R u7 Z719 7),(R (R Z5234 u86 86) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6716,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z2738,Z3835⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4400 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z984 28),Z5493,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2049,Z7027,Z2049,Z2049⟩,Z3071⟩,⟨⟨(R u7 Z314 7),(R Z4915 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1217 96),(R Z5670 u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2239 107),Z7508,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3472⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5100,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5818 u115 115),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2461,Z3708⟩,⟨⟨Z762,(R Z5270 u86 86),Z762,Z762⟩,⟨Z1888,Z6768,Z1888,Z1888⟩,Z2827,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4506 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R (R Z5522 u93 93) u100 100),Z1038,Z1038⟩,⟨(R Z2082 u100 100),Z7084,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3254⟩,⟨⟨(R u71 Z331 71),(R Z4964 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5695 u100 100),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u107 Z2274 107),Z7681,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3531⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5156,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1713,Z5841,Z1713,Z1713⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨(R u65 Z845 65),(R (R Z5419 u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1922,Z6884,Z1922,Z1922⟩,(R Z2872 u115 115),(R Z4093 u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4644,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5560 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2145,Z7234,Z2145,Z2145⟩,Z3328⟩,⟨⟨(R u71 Z364 71),(R Z5019 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u92 92),Z5729,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2342 u110 110) u125 125),Z3589⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5192,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1756,Z5862,Z1756,Z1756⟩,(R u116 Z2590 116),Z3789⟩,⟨⟨Z906,(R Z5450 u100 100),Z906,Z906⟩,⟨(R (R Z1974 u110 110) u118 118),Z6903,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4340,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u115 115),Z5481,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2019 71),Z6951,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z267,Z4721,Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5653 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2224 107),Z7346,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3430⟩,⟨⟨Z436,(R Z5066 u86 86),Z436,Z436⟩,⟨(R Z1577 u32 32),Z5772,(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2435,Z3661⟩,⟨⟨(R u7 Z725 7),(R (R Z5251 u86 86) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z6732,Z1823,Z1823⟩,(R Z2744 u54 54),Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4416 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1000 116),Z5497,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2058,Z7054,Z2058,Z2058⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z4931 u78 78) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1228 96),(R (R Z5682 u100 100) u115 115),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2253,Z7519,Z2253,Z2253⟩,Z3498⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5128 u100 100),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u1 Z1666 1),Z5825,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2477 u46 46) u64 64),Z3715⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5292 u86 86),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1897,Z6793,Z1897,Z1897⟩,Z2834,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R (R Z5528 u93 93) u100 100),Z1049,Z1049⟩,⟨(R u57 Z2100 57),Z7147,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),(R (R Z4977 u78 78) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),(R (R Z5699 u100 100) u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2281 76),Z7791,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3547⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5170,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1723,(R Z5846 u115 115),Z1723,Z1723⟩,(R u121 Z2541 121),Z3760⟩,⟨⟨(R u65 Z853 65),(R Z5424 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6888,Z1928,Z1928⟩,(R Z2876 u115 115),(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4667,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1137 7),(R Z5566 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7267,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R Z5036 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1392 u92 92),Z5737,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2347 u125 125),Z3595⟩,⟨⟨Z657,(R Z5214 u86 86),Z657,Z657⟩,⟨(R Z1760 u100 100),(R Z5867 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2634 u52 52),Z3806⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5454,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1981 7),Z6912,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57),(R (R Z4206 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z5485,Z971,Z971⟩,⟨Z2030,Z6959,Z2030,Z2030⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4730,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1195,(R Z5659 u100 100),Z1195,Z1195⟩,⟨(R u107 Z2230 107),Z7391,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3451⟩,⟨⟨(R u26 Z459 26),(R Z5090 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u96 Z1586 96),(R Z5781 u115 115),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u107 Z2440 107),Z3672⟩,⟨⟨(R u71 Z740 71),(R (R Z5255 u86 86) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,Z6737,Z1831,Z1831⟩,Z2764,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4475 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5502 u115 115),Z1008,Z1008⟩,⟨Z2071,Z7063,Z2071,Z2071⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4954 u78 78) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5687 u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7581,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3505⟩,⟨⟨(R u76 Z573 76),(R Z5134 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1694 65),(R Z5831 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2489,Z3733⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5297 u86 86),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1902,Z6800,Z1902,Z1902⟩,Z2851,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4570 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5535 u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z7177,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u7 Z340 7),(R (R Z4995 u78 78) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1367,(R Z5704 u100 100),Z1367,Z1367⟩,⟨Z2313,Z7845,Z2313,Z2313⟩,Z3564⟩,⟨⟨Z605,Z5176,Z605,Z605⟩,⟨Z1729,Z5850,Z1729,Z1729⟩,(R Z2556 u115 115),Z3776⟩,⟨⟨Z864,(R Z5429 u93 93),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),Z6893,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4130⟩⟩,⟨⟨⟨Z194,(R Z4676 u115 115),Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5571 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z7300,Z2177,Z2177⟩,Z3373⟩,⟨⟨Z387,(R Z5040 u78 78),Z387,Z387⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5745 u115 115),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,Z2411,Z3611⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5219 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),Z5872,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 Z2707 116),Z3825⟩,⟨⟨Z926,Z5460,Z926,Z926⟩,⟨(R u7 Z1990 7),Z6921,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57),(R Z4245 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4321 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z5466,Z942,Z942⟩,⟨(R u7 Z1997 7),Z6928,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4688,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5579 u93 93) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7313,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),(R (R Z5049 u78 78) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z5752,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u107 Z2428 107),Z3642⟩,⟨⟨(R u7 Z713 7),(R (R Z5227 u86 86) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1789 u43 43),Z6675,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u116 (R (R Z2717 u100 100) u115 115) 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4366,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z978 28),Z5490,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2042,Z6988,Z2042,Z2042⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4907 u78 78) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u32 32),(R (R Z5667 u100 100) u115 115),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2236 107),Z7490,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3469⟩,⟨⟨Z493,(R Z5097 u115 115),Z493,Z493⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5786,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2451,Z3691⟩,⟨⟨(R u71 Z749 71),(R (R Z5263 u86 86) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1874,Z6765,Z1874,Z1874⟩,(R Z2771 u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4492 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5507,Z1023,Z1023⟩,⟨(R Z2079 u100 100),Z7075,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4960 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5692 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2269 107),Z7660,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3524⟩,⟨⟨(R u76 Z581 76),Z5150,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1703 65),Z5837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2505 u128 128),Z3741⟩,⟨⟨(R u1 Z823 1),(R Z5308 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z6818,Z1919,Z1919⟩,Z2860,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4586,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5547 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z7227,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩,⟨⟨(R u71 Z361 71),(R Z5005 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,Z5714,Z1385,Z1385⟩,Z2332,Z3575⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5186 u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,(R Z5856 u115 115),Z1744,Z1744⟩,(R (R Z2585 u54 54) u58 58),Z3784⟩,⟨⟨(R u26 Z882 26),(R Z5447 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1963,Z6898,Z1963,Z1963⟩,(R u116 Z2911 116),Z4176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4330,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,Z5470,Z948,Z948⟩,⟨(R u71 Z2013 71),Z6938,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z247,(R Z4708 u115 115),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5584 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),Z7334,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3425⟩,⟨⟨(R u65 Z428 65),(R Z5058 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1569,(R Z5769 u115 115),Z1569,Z1569⟩,(R u107 Z2432 107),Z3649⟩,⟨⟨(R u7 Z720 7),(R (R Z5247 u86 86) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z6717,Z1819,Z1819⟩,(R Z2740 u54 54),Z3837⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4403 u93 93) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z987 28),(R Z5494 u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2052,Z7028,Z2052,Z2052⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z315 7),(R Z4919 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1225 96),(R Z5671 u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2240 107),Z7515,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3473⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5101,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5820,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2463,Z3710⟩,⟨⟨Z773,(R Z5275 u86 86),Z773,Z773⟩,⟨Z1893,Z6770,Z1893,Z1893⟩,Z2828,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4508 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,(R (R Z5524 u93 93) u100 100),Z1041,Z1041⟩,⟨Z2083,Z7098,Z2083,Z2083⟩,Z3255⟩,⟨⟨(R u71 Z332 71),(R Z4965 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5696 u100 100),Z1341,Z1341⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7707,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3534⟩,⟨⟨(R u76 Z594 76),Z5165,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1714,Z5842,Z1714,Z1714⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨(R u65 Z847 65),(R Z5420 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z6885,Z1923,Z1923⟩,(R Z2873 u115 115),(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4652,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R Z5562 u93 93),Z1129,Z1129⟩,⟨Z2151,Z7237,Z2151,Z2151⟩,Z3335⟩,⟨⟨(R u71 Z365 71),(R Z5020 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1389 u92 92),Z5730,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2344 u110 110) u125 125),Z3591⟩,⟨⟨(R Z651 u93 93),(R (R Z5210 u86 86) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1757,(R Z5864 u115 115),Z1757,Z1757⟩,(R u116 Z2602 116),Z3801⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5451 u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6904,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2938 57),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u115 115),Z5482,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2021 71),Z6953,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z268,Z4722,Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5655 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2225 107),Z7349,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3443⟩,⟨⟨Z440,(R Z5071 u86 86),Z440,Z440⟩,⟨Z1579,Z5773,Z1579,Z1579⟩,Z2437,Z3663⟩,⟨⟨(R u71 Z733 71),(R (R Z5252 u86 86) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z6733,Z1825,Z1825⟩,Z2757,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4469 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,Z5498,Z1002,Z1002⟩,⟨Z2059,Z7059,Z2059,Z2059⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z319 71),(R (R Z4935 u78 78) u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1231 u86 86),(R Z5683 u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2254,Z7541,Z2254,Z2254⟩,Z3500⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5131 u100 100),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u1 Z1672 1),Z5826,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2478 u46 46) u64 64),Z3727⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R (R Z5293 u86 86) u115 115),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1898,Z6794,Z1898,Z1898⟩,Z2836,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4548,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5529 u93 93) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2102 57),Z7153,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z336 7),(R (R Z4991 u78 78) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R (R Z5700 u100 100) u115 115),Z1352,Z1352⟩,⟨(R u76 Z2287 76),Z7811,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3548⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5171,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1724,Z5847,Z1724,Z1724⟩,(R u121 Z2542 121),Z3762⟩,⟨⟨(R u65 Z854 65),(R Z5425 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,(R Z2877 u115 115),(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4668,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1139 7),(R (R Z5567 u93 93) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7293,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3355⟩,⟨⟨(R u71 Z369 71),(R (R Z5037 u78 78) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5738 u115 115),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,Z2401,Z3596⟩,⟨⟨Z663,(R Z5215 u86 86),Z663,Z663⟩,⟨(R Z1761 u100 100),(R Z5868 u115 115),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2635 u52 52),Z3808⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5456,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1984 7),Z6918,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2942 57),(R (R Z4208 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4356,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z972 28),Z5486,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2035,Z6973,Z2035,Z2035⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z295 u78 78),Z4731,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1198,(R Z5661 u100 100),Z1198,Z1198⟩,⟨(R u107 Z2232 107),Z7392,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3454⟩,⟨⟨(R u26 Z460 26),Z5091,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u96 Z1588 96),(R Z5782 u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2441,Z3675⟩,⟨⟨(R u71 Z742 71),(R (R Z5256 u86 86) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6740,Z1833,Z1833⟩,(R (R Z2766 u118 118) u125 125),Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4476 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1009 116),Z5503,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2072,Z7064,Z2072,Z2072⟩,Z3211⟩,⟨⟨(R u71 Z324 71),(R Z4955 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5688 u100 100) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2265 u12 12) u43 43),Z7607,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,Z3506⟩,⟨⟨(R u76 Z574 76),(R Z5136 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1695 65),Z5832,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2498,Z3735⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5301 u86 86),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1903,Z6803,Z1903,Z1903⟩,Z2853,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4576,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5536 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7184,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨(R u7 Z341 7),(R (R Z4996 u78 78) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R Z5705 u100 100),Z1378,Z1378⟩,⟨(R Z2316 u46 46),Z7847,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3566⟩,⟨⟨Z609,Z5177,Z609,Z609⟩,⟨Z1731,Z5851,Z1731,Z1731⟩,Z2560,Z3778⟩,⟨⟨(R u26 Z869 26),(R Z5430 u93 93),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6894,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4132⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4680,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5573 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7302,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R Z5041 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5746 u115 115),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,Z2417,Z3613⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5220 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,(R u116 Z2710 116),Z3826⟩,⟨⟨Z935,Z5461,Z935,Z935⟩,⟨(R u7 Z1992 7),Z6923,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57),(R Z4247 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29163 ok29163)
