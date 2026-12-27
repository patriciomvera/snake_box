import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 13691125836) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 5682263784414951669772) (lf 1810525) (lf 1810525))) (node (node (lf 1187977) (lf 3375457) (lf 1187977) (lf 1187977)) (node (lf 2617548835) (lf 918820093407363100) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1053954470507790412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13134604257418382426180)) (node (node (lf 5436219409) (lf 83572212662296) (lf 5436219409) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 1053936877919043628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 134699302215688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007715)) (node (node (lf 84023517546408279781031942) (lf 983047) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 918834386253217846) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 1103473179177041956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16040845503))) (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 8117414157133615939724) (lf 963853889986805784) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 851282596235411612) (lf 14362280022) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832738461) (lf 7453178237092054122508) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720901) (lf 3359083) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528894341157) (lf 8634085118581622439964) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253833) (lf 1008922872280514644) (lf 14564253833) (lf 14564253833)) (lf 109412288176133265261609002)) (node (node (lf 82814444134824463330082835) (lf 1008900883859898412) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 1103475376321282056) (lf 13893198023) (lf 13893198023)) (lf 1108019663920054450)) (node (node (lf 18143619768329) (lf 116556286296071) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 1008906378935009334) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1103478677137915946) (lf 52232641372183) (lf 52232641372183)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 12819112095) (lf 774704904525938716) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 15704342630) (lf 5033730115) (lf 5033730115)) (node (lf 14967038111) (lf 7969741119849947774998) (lf 14967038111) (lf 14967038111))) (node (node (lf 253963) (lf 3473779) (lf 253963) (lf 253963)) (node (lf 10847144907794593103878) (lf 837764095402262572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 117655261184086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315742821)) (node (node (lf 46732801187861) (lf 12214255627) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 954862083894837300) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 720652914447876108) (lf 15101206735) (lf 15101206735)) (lf 2023607)) (node (node (lf 84122774184073) (lf 9329115236) (lf 84122774184073) (lf 84122774184073)) (node (lf 65425170161703) (lf 128655343566906) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 1103490773510832196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 87046200935750735069642768) (lf 837755298638151708) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 112156897656908) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 7305766428382346068006) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (node (lf 96768164659336) (lf 918828888695078956) (lf 96768164659336) (lf 96768164659336)) (node (lf 59928820162629) (lf 128650914381914) (lf 59928820162629) (lf 59928820162629)) (lf 62129856897103)) (node (node (lf 117108525670533) (lf 14227767307) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 7822257256844736544822) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1103472078725873686) (lf 14295916691) (lf 14295916691)) (lf 2105581)) (node (node (lf 85231410240267290920763402) (lf 8264952076524132401176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 171527438237720) (lf 102262635184186) (lf 171527438237720) (lf 171527438237720)) (node (lf 119311441764505) (lf 6493884492663606050824) (lf 119311441764505) (lf 119311441764505)) (lf 3490077)))) (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 85837127663780156267462668) (lf 10201464856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124085) (lf 123159530176596) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 6272559594774731063308) (lf 6241869853) (lf 6241869853))) (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 11476967587) (lf 954848889621086236) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 963886875201421396) (lf 13893165251) (lf 13893165251)) (lf 13134604257418382180388)) (node (node (lf 14026940557) (lf 810733704162213916) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 1053936878321745964) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 134701181263908) (lf 6376005711) (lf 6376005711)) (lf 811059)) (node (node (lf 118208171548823) (lf 954875280517398604) (lf 118208171548823) (lf 118208171548823)) (node (lf 6863008549520194945170) (lf 954863182601158710) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406084) (lf 1103489671851704356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753462083774))) (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 2214846491) (lf 1008889886126374936) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 15704342618) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034767) (lf 7453250294686092181516) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 95118293049477) (lf 3506539) (lf 95118293049477) (lf 95118293049477)) (node (lf 10773348923200854310916) (lf 85769960865820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027366537) (lf 1053958868151615572) (lf 14027366537) (lf 14027366537)) (lf 130307900137643)) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 12080414772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1103490769484300296) (lf 16040714439) (lf 16040714439)) (lf 958549)) (node (node (lf 48929945346057) (lf 1008923973335646294) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098977826827436180) (lf 100063075139638) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881943) (lf 1103489672657010736) (lf 122610110881943) (lf 122610110881943)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 14966579355) (lf 810733700873879580) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 983152) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 8781505945485701529622) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (node (lf 11745419427) (lf 116559775957036) (lf 11745419427) (lf 11745419427)) (node (lf 113813212455107) (lf 117655798071382) (lf 113813212455107) (lf 113813212455107)) (lf 7584194637)) (node (node (lf 99516071190675) (lf 954863182198259723) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 963869283820683316) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1103478675124649996) (lf 15101206673) (lf 15101206673)) (lf 1007723)) (node (node (lf 119307280507017) (lf 128652189565034) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 918836584605384762) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1103492972668338246) (lf 53332287348821) (lf 53332287348821)) (lf 3227925))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 123705863954585) (lf 117658213859356) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 112158239834188) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005126304) (lf 7969903260431649685546) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695919) (lf 1138695) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 8634031084182186917932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 123152819339360) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943823)) (node (node (lf 7822122132367603810436) (lf 1138778) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1103503964563554326) (lf 1744981) (lf 1744981)) (lf 2007261)) (node (node (lf 102815008792731) (lf 7822239225953552613400) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 102262635266106) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 7969660047360073564168) (lf 15101272277) (lf 15101272277)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 86322065875085) (lf 918817894920978456) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074909) (lf 14227996756) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7305577262904345001996) (lf 6241820749) (lf 6241820749))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 12013854883) (lf 963856088875843612) (lf 12013854883) (lf 12013854883)) (node (lf 14027382981) (lf 963886876543598676) (lf 14027382981) (lf 14027382981)) (lf 13208400242012121219142)) (node (node (lf 11879587985) (lf 954848891969896476) (lf 11879587985) (lf 11879587985)) (node (lf 33538124898341) (lf 7896026217641687826484) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 134705073578078) (lf 7449731147) (lf 7449731147)) (lf 2007251)) (node (node (lf 118209782210711) (lf 112159515148364) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187605) (lf 954863184614424630) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834291348) (lf 1103500666968145956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 2080595991) (lf 83570400722968) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 15033221216) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393488019486) (lf 7969849200743446724620) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148121765) (lf 100067101294636) (lf 12148121765) (lf 12148121765)) (node (lf 1777873) (lf 116556286525524) (lf 1777873) (lf 1777873)) (lf 129207851638955)) (node (node (lf 12013756563) (lf 954862086109429812) (lf 12013756563) (lf 12013756563)) (node (lf 8707709974640019669132) (lf 12080578612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 972852294557827080) (lf 62128917192783) (lf 62128917192783)) (lf 2023543)) (node (node (lf 1677893641) (lf 117657073287254) (lf 1677893641) (lf 1677893641)) (node (lf 4228309043) (lf 100063612108854) (lf 4228309043) (lf 4228309043)) (node (lf 118211661586583) (lf 936845487771353136) (lf 118211661586583) (lf 118211661586583)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 100066027552796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 954875277900152908) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 7969759136447480545306) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1187975) (lf 3473785) (lf 1187975) (lf 1187975)) (node (lf 11208532105) (lf 11543543852) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 123152148201562) (lf 927853687049044106) (lf 927853687049044106)) (lf 7315497005)) (node (node (lf 117110136283283) (lf 12483354682) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 1008905279423381556) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1103490769752735756) (lf 6107603027) (lf 6107603027)) (lf 1007709)) (node (node (lf 972865490711134356) (lf 7822122132363240767512) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161174) (lf 8634031091878768312378) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348761) (lf 1103496271471706186) (lf 53332287348761) (lf 53332287348761)) (lf 3293463))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 123705863905425) (lf 10469818396) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758931077) (lf 1008918474234003532) (lf 13758931077) (lf 13758931077)) (lf 6913040483)) (node (node (lf 2214731789) (lf 810731505138958360) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 94564711612460) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 7517028452) (lf 114912724033677) (lf 114912724033677)) (lf 1657386792662171728)) (node (node (lf 7822230220957885309060) (lf 1138788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 12214632502) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1103472079396962336) (lf 46734814781461) (lf 46734814781461)) (lf 1810621)) (node (node (lf 837756402579759242) (lf 102264782405656) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 94905178115550791936065562) (lf 102262635364410) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905638552) (lf 7969687068957837836296) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 954846691403137048) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 14362116182) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217805837) (lf 3359079) (lf 42334217805837) (lf 42334217805837)) (node (lf 8338730055520019054755) (lf 85769423896604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335815) (lf 116556286345300) (lf 14564335815) (lf 14564335815)) (lf 59930565173323)) (node (node (lf 1204243) (lf 85771236081692) (lf 1204243) (lf 1204243)) (node (lf 90673421238057828838834188) (lf 102266661453876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 1103466580228128776) (lf 14027448523) (lf 14027448523)) (lf 2023603)) (node (node (lf 7896026205551489900678) (lf 1008922873824018516) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661720085) (lf 1008906378532306998) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1103489671985922086) (lf 52232775720983) (lf 52232775720983)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 6375596055) (lf 83570937692184) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 835684) (lf 12819292319) (lf 12819292319)) (node (lf 123710025162911) (lf 7969714098252183502870) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 810742502000967812) (lf 819749697698054188) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 8634085150467459645526) (lf 1663051) (lf 1663051)) (lf 1062978719843958954)) (node (node (lf 46732801122323) (lf 98965375467572) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 918833288083767348) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 1103463281961631756) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986798679)) (node (node (lf 48930482233353) (lf 9329115226) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 12482986042) (lf 4228309015) (lf 4228309015)) (node (lf 135804116066455) (lf 1103490773108179006) (lf 135804116066455) (lf 135804116066455)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 53328528777241) (lf 8264961085922410414108) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 8265105227498765598796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 7674701306558673305632) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302667) (lf 3375485) (lf 1302667) (lf 1302667)) (node (lf 11879620745) (lf 11543707692) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 7517012058) (lf 1679437) (lf 1679437)) (lf 130307833036972)) (node (node (lf 99516071190661) (lf 102263910498362) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 98964100399156) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 1103478675661520916) (lf 6107586627) (lf 6107586627)) (lf 892989)) (node (node (lf 1269787) (lf 774702706844860440) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 1008908577555562554) (lf 3691421721) (lf 3691421721)) (node (lf 66526426865689) (lf 1103503968455868496) (lf 66526426865689) (lf 66526426865689)) (lf 3244315))) (node (node (node (lf 1188963496839159814) (lf 3162463) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1008894837821505680) (lf 7822338307344378200092) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 112158239916108) (lf 1630279) (lf 1630279)) (lf 15772442787)) (node (node (lf 3288473609) (lf 10201686040) (lf 3288473609) (lf 3288473609)) (node (lf 129204361715875) (lf 8634085127377715462188) (lf 129204361715875) (lf 129204361715875)) (node (lf 8117504253868195217548) (lf 8053981284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974965)) (node (node (lf 84022336846697872777953286) (lf 15704580202) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 12214796342) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 1103490771094913056) (lf 51132995510293) (lf 51132995510293)) (lf 17248936127)) (node (node (lf 18143888236565) (lf 112160387203096) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 6494019600652427411464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326247))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90117) (lf 90117)) (node (lf 33537319477261) (lf 10201366552) (lf 33537319477261) (lf 33537319477261)) (node (lf 846779546229620890) (lf 13691191372) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321755) (lf 5903624713299868942348) (lf 6510321755) (lf 6510321755))) (node (node (lf 1253513) (lf 3408225) (lf 1253513) (lf 1253513)) (node (lf 2885984291) (lf 918820093944234012) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 1053954471044661324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13134604257418382426148)) (node (node (lf 9731940489) (lf 83572212678680) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 94566053871660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 134699570651148) (lf 1695823) (lf 1695823)) (lf 1007699)) (node (node (lf 100615582834835) (lf 1106040) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 918834386387435574) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 1103475378200330276) (lf 119311307530389) (lf 119311307530389)) (lf 140753999085790))) (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 8117414155484147122316) (lf 963853890657894424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 15033172058) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 7674539165976971395084) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 95118293082253) (lf 3391851) (lf 95118293082253) (lf 95118293082253)) (node (lf 55528357404677) (lf 1008892086491807772) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630345) (lf 1008922872817385556) (lf 1630345) (lf 1630345)) (lf 109412288167125515646877738)) (node (node (lf 10134659219) (lf 94567328940076) (lf 10134659219) (lf 10134659219)) (node (lf 103915460059301) (lf 117659824472116) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (lf 2007157)) (node (node (lf 2214797335) (lf 116557293224020) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 1008906380142968886) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 936842189236469802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 14966595743) (lf 774704905331245084) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 983142) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 7305766419586253045782) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385035) (lf 3506547) (lf 385035) (lf 385035)) (node (lf 10847144912192639614982) (lf 837764096207568940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 117655798054998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315742797)) (node (node (lf 46732801122309) (lf 12214951990) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449468971) (lf 954862084565925940) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 1103472078054785036) (lf 15101206733) (lf 15101206733)) (lf 16577650871)) (node (node (lf 119307280507029) (lf 9060679782) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841255) (lf 12483166266) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 1103492972534120516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223))) (node (node (node (lf 319495) (lf 3539285) (lf 319495) (lf 319495)) (node (lf 10625756950164884619280) (lf 8264979100320919928860) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505150469) (lf 112157031874636) (lf 55530505150469) (lf 55530505150469)) (node (lf 9445746397716005191888) (lf 7453340380972290916390) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1695879) (lf 3506557) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 8633995055385167888428) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8053981274) (lf 44535388872717) (lf 44535388872717)) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 14228217940) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369121227842879504) (lf 837769592289312822) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 747680009770287126) (lf 14430134467) (lf 14430134467)) (lf 2105565)) (node (node (lf 85232590831888008332066826) (lf 810731503863889944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 171531867439128) (lf 1008908579166224442) (lf 171531867439128) (lf 171531867439128)) (node (lf 15101272279) (lf 7453115184498247565320) (lf 15101272279) (lf 15101272279)) (lf 3522845)))) (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 85837127663781805736230924) (lf 10201530392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 14227898452) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 6493920523659648335884) (lf 6510321749) (lf 6510321749))) (node (node (lf 352267) (lf 3539297) (lf 352267) (lf 352267)) (node (lf 12013838499) (lf 954848889755303964) (lf 12013838499) (lf 12013838499)) (node (lf 14430036163) (lf 963886875335639124) (lf 14430036163) (lf 14430036163)) (lf 56631493189671)) (node (node (lf 10805715081) (lf 819740903416971292) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 1053936878858616876) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 134701986570288) (lf 7449747535) (lf 7449747535)) (lf 111830139851395718072385586)) (node (node (lf 118209782161559) (lf 112159514902604) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 8265096208204882935862) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1103490771363348516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135255903944894))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 2214846487) (lf 1008889886260592664) (lf 2214846487) (lf 2214846487)) (node (lf 1432179320012849198) (lf 917594) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690034719) (lf 7969759128750899150860) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 112710479093893) (lf 3260783) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185315) (lf 85769960947740) (lf 11611185315) (lf 11611185315)) (node (lf 1777861) (lf 116555749572692) (lf 1777861) (lf 1777861)) (lf 131407411962059)) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12080431156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1103492968507588616) (lf 16040845519) (lf 16040845519)) (lf 958517)) (node (node (lf 5972893719) (lf 1008923973604081750) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 100063612010550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1103490772168654896) (lf 119311441649815) (lf 119311441649815)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 12819095703) (lf 8264952078723155656732) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 7896161338824648720460) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 7010483408616565243930) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (node (lf 12282290339) (lf 117659287601196) (lf 12282290339) (lf 12282290339)) (node (lf 129206509478091) (lf 1053959968602800214) (lf 129206509478091) (lf 129206509478091)) (lf 7584194605)) (node (node (lf 117108257235091) (lf 100064886997046) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 963869284357554228) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1103486371706159116) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007707)) (node (node (lf 88520954912905) (lf 9060679792) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968320663) (lf 8265060181606887161914) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 1103496271203270726) (lf 66526426882133) (lf 66526426882133)) (lf 3162391))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 88521223381137) (lf 10469720092) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295802051) (lf 1008918473428697164) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397715736690848) (lf 7969903271426765963326) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7600842271574581133446) (lf 702645113813434392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 954857686519414828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 123153356210272) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791)) (node (node (lf 7822230220957885309074) (lf 15033491552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318457409680) (lf 117659958689846) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133264076883) (lf 1103478676064174106) (lf 51133264076883) (lf 51133264076883)) (lf 2007229)) (node (node (lf 102814874558611) (lf 8264961083723387158552) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 1053944574500454458) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493337) (lf 5903633718300100444168) (lf 123709622493337) (lf 123709622493337)) (lf 3195173)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 121506572230805) (lf 7896161310237346398232) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094009373) (lf 14228062292) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7453151215494289850380) (lf 6241820701) (lf 6241820701))) (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 15235080355) (lf 963856090218020892) (lf 15235080355) (lf 15235080355)) (node (lf 14564253893) (lf 1008922871206723668) (lf 14564253893) (lf 14564253893)) (lf 13208400242012121219110)) (node (node (lf 14027071633) (lf 954848892238331932) (lf 14027071633) (lf 14027071633)) (node (lf 24741897609229) (lf 819754095073476660) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1103458883646619656) (lf 6375989319) (lf 6375989319)) (lf 2007219)) (node (node (lf 6715326495144419672198) (lf 963886877550231636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074917) (lf 8265105215404137693238) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 1103503965503078436) (lf 1761367) (lf 1761367)) (lf 3195139))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 4228112411) (lf 83570937593880) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 128657893703776) (lf 12819325103) (lf 12819325103)) (node (lf 12913148743045081579550) (lf 7969669061156398088212) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611185285) (lf 7822239236948668891180) (lf 11611185285) (lf 11611185285)) (node (lf 1712265) (lf 117654590013526) (lf 1712265) (lf 1712265)) (lf 1071986469458690250)) (node (node (lf 14161240211) (lf 954862086377865268) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 7896125296833490157620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 1103503963624030216) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495)) (node (node (lf 48929945329673) (lf 123154631229530) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691405351) (lf 112162668904506) (lf 3691405351) (lf 3691405351)) (node (lf 135804653068487) (lf 1103500667773452336) (lf 135804653068487) (lf 135804653068487)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 7527091322972686172188) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 954875278034370636) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600452128) (lf 7969786158045244817434) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (node (lf 1368229) (lf 11543560236) (lf 1368229) (lf 1368229)) (node (lf 1053955576194228362) (lf 1053965465221333082) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 15906726093)) (node (node (lf 86321931657349) (lf 12483387450) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 1008905280094470196) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1103496267310956556) (lf 6107619411) (lf 6107619411)) (lf 1007677)) (node (node (lf 972861642219094152) (lf 7895909108658213191704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 954865383637680186) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882073) (lf 1103500669518282826) (lf 66526426882073) (lf 66526426882073)) (lf 3326231))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 725166411895472272) (lf 128653330300956) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14295801989) (lf 1008918474770874444) (lf 14295801989) (lf 14295801989)) (lf 7181475939)) (node (node (lf 3288473613) (lf 10200743943) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 94565516918828) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301325) (lf 8053899364) (lf 121510062301325) (lf 121510062301325)) (lf 1657386792662171696)) (node (node (lf 1237015) (lf 1106022) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 12214648886) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 1103478676466827296) (lf 51133264076869) (lf 51133264076869)) (lf 1153055660864929980)) (node (node (lf 837755303000948874) (lf 7896044216647034552344) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105016045559979) (lf 116561923440716) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398212635) (lf 7969714090555602108424) (lf 51133398212635) (lf 51133398212635)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 6936696433977169445004) (lf 954846691940007960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058221) (lf 14362132566) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351717) (lf 85769960767516) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 1008922871475208276) (lf 1712327) (lf 1712327)) (lf 59930564976683)) (node (node (lf 1543675923) (lf 819749699509993516) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 837768492777685044) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1103469878763061256) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 7896026205551422750854) (lf 1008922874092453972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025196665124454420) (lf 100062269751350) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1103492970520854566) (lf 48934106488855) (lf 48934106488855)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 15704342628) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321423) (lf 7010510428015306260502) (lf 15101321423) (lf 15101321423))) (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 819749698234925100) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1008923971792142422) (lf 58829979623499) (lf 58829979623499)) (lf 1071985919098699946)) (node (node (lf 29139004497941) (lf 98965107179572) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 7896161325630509187124) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 666609718919331852) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986798647)) (node (node (lf 5972959257) (lf 123154631262304) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 123157785346106) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 1103492972131467326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 53328528777233) (lf 819740900799725596) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 963882477154910284) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 7969849211738563002400) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433739) (lf 3391869) (lf 1433739) (lf 1433739)) (node (lf 1450149) (lf 7822338316140471222316) (lf 1450149) (lf 1450149)) (node (lf 44535388921925) (lf 8053882970) (lf 44535388921925) (lf 44535388921925)) (lf 1957999)) (node (node (lf 117108257235077) (lf 13691347020) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 1053941276905127988) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 1103489670777962516) (lf 6107586579) (lf 6107586579)) (lf 761917)) (node (node (lf 50029725442067) (lf 98966247473176) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120623157) (lf 102261293006906) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769369) (lf 1103503968992739416) (lf 66526963769369) (lf 66526963769369)) (lf 3277083))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (node (lf 1008894837821472912) (lf 918820091930968092) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687883331) (lf 1053954470105104460) (lf 56630687883331) (lf 56630687883331)) (lf 128658095751330)) (node (node (lf 5435957257) (lf 954846692946640920) (lf 5435957257) (lf 5435957257)) (node (lf 129205167055019) (lf 1008900882047959084) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707800064226900869260) (lf 128650914381926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1007735)) (node (node (lf 84023517438318590189256710) (lf 15704612970) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 7822338321638029361206) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 1103492970118201376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577847519)) (node (node (lf 18143888236557) (lf 116558433779736) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 13691027532) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 7969849198544423469064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 85837127663781805736280084) (lf 10201382936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855786745484361882) (lf 117661971955796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 6051198665889813790732) (lf 6241869909) (lf 6241869909))) (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 2886000675) (lf 7896161312436369653788) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 112158240014412) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13134604253569890156580)) (node (node (lf 10805715085) (lf 83571944390680) (lf 10805715085) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 94565517017132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 134700107522068) (lf 5436465227) (lf 5436465227)) (lf 1007667)) (node (node (lf 118207768879251) (lf 983051) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 918834387595395126) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1103478676735262756) (lf 117112149942421) (lf 117112149942421)) (lf 140753999085758))) (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (node (lf 8117414157133615890572) (lf 963853891194765336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576148527) (lf 819290) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 7969687071156861091852) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3441003) (lf 112710479126669) (lf 112710479126669)) (node (lf 55528894275589) (lf 85769423978524) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564335813) (lf 116555749556308) (lf 14564335813) (lf 14564335813)) (lf 131407546245347)) (node (node (lf 10403094675) (lf 94567060668460) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 12080332852) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1103486371437723656) (lf 16040714443) (lf 16040714443)) (lf 991349)) (node (node (lf 48930482233367) (lf 116556286296075) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098981675319574692) (lf 100062404050998) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 1103500667370799146) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 10671579287) (lf 774704905868115996) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 15704391786) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 7453340372176197894166) (lf 1843297) (lf 1843297))) (node (node (lf 385031) (lf 3539315) (lf 385031) (lf 385031)) (node (lf 10847144912193109417990) (lf 837764096744439852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 1053959967663243350) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7315742765)) (node (node (lf 83417800140907063963435012) (lf 918834388870463542) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 954862085102796852) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 738667312957390860) (lf 14027432081) (lf 14027432081)) (lf 8121147481)) (node (node (lf 88520954929289) (lf 9329115238) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 12483231802) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1103500669115629636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522835))) (node (node (node (lf 581639) (lf 3359063) (lf 581639) (lf 581639)) (node (lf 88521357631641) (lf 112160655638556) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953868503918561476612) (lf 1053954470105006156) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8302034753247350751392) (lf 7969849215037097885734) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 918828890037256236) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947140) (lf 123152819322976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 61030076833839)) (node (node (lf 117110136283269) (lf 14362402902) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369155862660497424) (lf 8264979114614571089974) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134419) (lf 1103478675795738646) (lf 14430134419) (lf 14430134419)) (lf 2105533)) (node (node (lf 85232590957988797898440714) (lf 100065759117336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 1053944574500438074) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 7674476113383164837896) (lf 123709622509721) (lf 123709622509721)) (lf 3178785)))) (node (node (node (node (lf 286731) (lf 3424565) (lf 286731) (lf 286731)) (node (lf 88521223397525) (lf 918817893578801176) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124061) (lf 14227914836) (lf 4094124061) (lf 4094124061)) (node (lf 6510321741) (lf 7010429357724455305228) (lf 6510321741) (lf 6510321741))) (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 15235063971) (lf 954848890426392604) (lf 15235063971) (lf 15235063971)) (node (lf 14430101703) (lf 8634040113371674230868) (lf 14430101703) (lf 14430101703)) (lf 61029808136231)) (node (node (lf 11879456905) (lf 10470088732) (lf 11879456905) (lf 11879456905)) (node (lf 33538393350187) (lf 94566053969964) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 134703328747588) (lf 5302214727) (lf 5302214727)) (lf 2023669)) (node (node (lf 100615985488019) (lf 1008918476045942860) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074931) (lf 954863183272247350) (lf 4094074931) (lf 4094074931)) (node (lf 9002984002601856041108) (lf 1103492970386636836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105569))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 4228128799) (lf 1008889886931681304) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012849182) (lf 983130) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332690001999) (lf 7674638245168773726220) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148056227) (lf 98967589650476) (lf 12148056227) (lf 12148056227)) (node (lf 14564237449) (lf 116556286443604) (lf 14564237449) (lf 14564237449)) (lf 131407411962027)) (node (node (lf 12013723795) (lf 12080021515) (lf 12013723795) (lf 12013723795)) (node (lf 8707655931444491223180) (lf 128654940913716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1103496267042521096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007253)) (node (node (lf 18143619751945) (lf 117657073123414) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098981675319459988) (lf 100063612026934) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122609976631495) (lf 1103492971191943216) (lf 122609976631495) (lf 122609976631495)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 14966579351) (lf 810733702350274588) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 954875277229064268) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 7969714100451206758426) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282355879) (lf 11543461932) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 117655798153302) (lf 129206375243971) (lf 129206375243971)) (lf 7315693645)) (node (node (lf 99516339626131) (lf 1008906381418037302) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 1008905279020679220) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (lf 1007675)) (node (node (lf 720660063086346376) (lf 9329115248) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855784546461073558) (lf 918836586618650682) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603545) (lf 1103500669249847366) (lf 48934106603545) (lf 48934106603545)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 123705863938201) (lf 123155772080156) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289283) (lf 1008918473562914892) (lf 117111747289283) (lf 117111747289283)) (lf 9445746396616225063072)) (node (node (lf 1187857) (lf 702645114081869848) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 954857687056285740) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1053965466160939104) (lf 114912724082829) (lf 114912724082829)) (lf 131407344681134)) (node (node (lf 7822230218758660702340) (lf 15033524320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 12214550582) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1103490770692259866) (lf 48933972369477) (lf 48933972369477)) (lf 1941725)) (node (node (lf 6862900449933387776138) (lf 819738701776470040) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665770) (lf 102262635282490) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 6124994647185017716744) (lf 14564368537) (lf 14564368537)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3211577) (lf 548899) (lf 548899)) (node (lf 88521223348365) (lf 8265096191712208519192) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107381) (lf 14362034262) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 7674512144379207122956) (lf 6241755165) (lf 6241755165))) (node (node (lf 1663115) (lf 3506533) (lf 1663115) (lf 1663115)) (node (lf 12013887651) (lf 85768618590236) (lf 12013887651) (lf 12013887651)) (node (lf 1630405) (lf 116554944168020) (lf 1630405) (lf 1630405)) (lf 13208400238163494748198)) (node (node (lf 14027202705) (lf 85771235917852) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350181) (lf 819754095744565300) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (lf 2023651)) (node (node (lf 7895918115861830975622) (lf 963886877818667092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074901) (lf 963870382527004726) (lf 4094074901) (lf 4094074901)) (node (lf 48934106587207) (lf 1103478676869480486) (lf 48934106587207) (lf 48934106587207)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6375596059) (lf 83570937610264) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 15033303136) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162959) (lf 7010456383720266088468) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148056197) (lf 819749696892747820) (lf 12148056197) (lf 12148056197)) (node (lf 1777801) (lf 117655797973078) (lf 1777801) (lf 1777801)) (lf 1071986469458690218)) (node (node (lf 7748434236364146507923) (lf 98965375369268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 918833286070501428) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1103512759717183496) (lf 62128917192721) (lf 62128917192721)) (lf 8121147479)) (node (node (lf 5972893717) (lf 9328951386) (lf 5972893717) (lf 5972893717)) (node (lf 3691405335) (lf 116560715481146) (lf 3691405335) (lf 3691405335)) (node (lf 122609976533143) (lf 1103503966308384816) (lf 122609976533143) (lf 122609976533143)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 53328528793629) (lf 7822239228152575868956) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 8634031101774372962380) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 7969849208440028119066) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 1450151) (lf 128654404042796) (lf 1450151) (lf 1450151)) (node (lf 1053954476615417994) (lf 123153356161114) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906726061)) (node (node (lf 99516339658901) (lf 102263910252602) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 1008905280631341108) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1103500665357533196) (lf 5839151171) (lf 5839151171)) (lf 958525)) (node (node (lf 972865490711134344) (lf 702645112806801432) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220062870) (lf 963872580879171642) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769429) (lf 1103512764146368586) (lf 66526963769429) (lf 66526963769429)) (lf 3162395))) (node (node (node (lf 1188959098322862084) (lf 3490139) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8264866511433774596240) (lf 10469900316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 117111747289221) (lf 1053954470105088076) (lf 117111747289221) (lf 117111747289221)) (lf 7181492323)) (node (node (lf 5435957261) (lf 10201653272) (lf 5435957261) (lf 5435957261)) (node (lf 129205167038635) (lf 94566053789740) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 128650377511012) (lf 130306155323533) (lf 130306155323533)) (lf 13577312605488510795824)) (node (node (lf 47832447000599) (lf 835595) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 128655075131446) (lf 3691405331) (lf 3691405331)) (node (lf 51133264076821) (lf 1103486373048336416) (lf 51133264076821) (lf 51133264076821)) (lf 17249001663)) (node (node (lf 837756402512576650) (lf 837753099614896152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 117661435084876) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 8117288054694580748428) (lf 8265105198911463276568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058205) (lf 128657222615126) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528357404707) (lf 1008892085149630492) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027382921) (lf 1008922871609426004) (lf 14027382921) (lf 14027382921)) (lf 61030076604459)) (node (node (lf 1812111379) (lf 11543830572) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511147) (lf 837768494790950964) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 1103472077786349576) (lf 14966989007) (lf 14966989007)) (lf 1859763)) (node (node (lf 1253401) (lf 116557561495636) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 100063611928630) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641470535) (lf 936839990213214246) (lf 52232641470535) (lf 52232641470535)) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 10805829787) (lf 7527046286976412385308) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 917604) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 7305658333195195957270) (lf 15101321375) (lf 15101321375))) (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 1008923972329013334) (lf 58829979639883) (lf 58829979639883)) (lf 1941613)) (node (node (lf 46731190542357) (lf 98965375615028) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 954862083089530932) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 720652914045222924) (lf 14027448525) (lf 14027448525)) (lf 7986667575)) (node (node (lf 5972893705) (lf 123154362990688) (lf 5972893705) (lf 5972893705)) (node (lf 34638307680295) (lf 12483067962) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191327264458147414166) (lf 1103496270666399806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528744465) (lf 819740902141902876) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150531) (lf 963882478497087564) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025113761) (lf 7969759141945038684196) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695883) (lf 3416479) (lf 1695883) (lf 1695883)) (node (lf 1351817) (lf 918828888023990316) (lf 1351817) (lf 1351817)) (node (lf 44535388921869) (lf 128649974825050) (lf 44535388921869) (lf 44535388921869)) (lf 62129856929895)) (node (node (lf 117110136316053) (lf 14227767303) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 98964100481076) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 972858891627593748) (lf 14430150867) (lf 14430150867)) (lf 14020074998952721350716)) (node (node (lf 50031738724379) (lf 7822230218754297856024) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623129) (lf 1053944574500356154) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509781) (lf 1103512765085892696) (lf 123709622509781) (lf 123709622509781)) (lf 3326235))) (node (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (node (lf 1008894837687255184) (lf 8265060165114212745244) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 56630687948871) (lf 112157703061580) (lf 56630687948871) (lf 56630687948871)) (lf 59930162520133)) (node (node (lf 3288604689) (lf 954846693215076376) (lf 3288604689) (lf 3288604689)) (node (lf 129205167022243) (lf 1008900882584829996) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132620) (lf 8053981286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974947)) (node (node (lf 84023517546404981246148614) (lf 1106032) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 918834385582129206) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1103500666699710496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577847487)) (node (node (lf 33537319477275) (lf 117657945423896) (lf 33537319477275) (lf 33537319477275)) (node (lf 855787295844221098) (lf 13691043916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357895706) (lf 7674755336560062316552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 85837127663781805736280076) (lf 128653061865496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 14227816532) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 6124985642184786214924) (lf 6241869901) (lf 6241869901))) (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 11208532131) (lf 8265096193911231774748) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8265105231896812109908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 107598678076771388835266596)) (node (node (lf 11879456909) (lf 810733703893778460) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 94566053888044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 134700510175258) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 100615985504407) (lf 1138808) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 7896161326730020814902) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1103486373316771876) (lf 121510330671253) (lf 121510330671253)) (lf 140753998954686))) (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 83570937511960) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 835674) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 7969732107153134878732) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552868493) (lf 3457387) (lf 112711552868493) (lf 112711552868493)) (node (lf 10773132750418740527108) (lf 85769960849436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712325) (lf 116556286427220) (lf 1712325) (lf 1712325)) (lf 131407546245291)) (node (node (lf 12013707411) (lf 94567329103916) (lf 12013707411) (lf 12013707411)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1103489669972656136) (lf 14966972615) (lf 14966972615)) (lf 958565)) (node (node (lf 1677910025) (lf 116557561659476) (lf 1677910025) (lf 1677910025)) (node (lf 1098981675319574676) (lf 1053942375477182518) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610110881991) (lf 1103486374122078256) (lf 122610110881991) (lf 122610110881991)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (node (lf 12819095707) (lf 98966515908636) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 15704457322) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 7969849206241004863510) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 117655261200470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584194661)) (node (node (lf 86321931657363) (lf 954863182198259719) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 8265105214304626065460) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1103475376589717516) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264583256)) (node (node (lf 119307817394327) (lf 128651921129578) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 7822338323837052616762) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1103503967650562116) (lf 1777753) (lf 1777753)) (lf 3195157))) (node (node (node (lf 1122439) (lf 3408215) (lf 1122439) (lf 1122439)) (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940561512599404548) (lf 112157702963276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005191840) (lf 7969786166841337839658) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 954857685714108460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 123153356193888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503516619794991923246)) (node (node (lf 6641530511650192507012) (lf 14362435670) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 112162400469046) (lf 11879702701) (lf 11879702701)) (node (lf 963886882651390098) (lf 1103500666028621846) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007277)) (node (node (lf 85232590957989897410068490) (lf 7527091320773662916632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064422427) (lf 102262098395194) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 5534689829625983565832) (lf 14564384921) (lf 14564384921)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3473717) (lf 548875) (lf 548875)) (node (lf 88521223397517) (lf 918817894384107544) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074925) (lf 128657088397396) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 7231790286609372577804) (lf 6510321693) (lf 6510321693))) (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 11476983971) (lf 954848890963263516) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 963886876006727764) (lf 963883583311200390) (lf 963883583311200390)) (lf 65427854647335)) (node (node (lf 14026940553) (lf 10470121500) (lf 14026940553) (lf 14026940553)) (node (lf 26941055131661) (lf 100067638165556) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 134703462965318) (lf 6375989323) (lf 6375989323)) (lf 2007267)) (node (node (lf 118209782145171) (lf 112159514984524) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187621) (lf 954863183406465078) (lf 3557187621) (lf 3557187621)) (node (lf 9003002017000365523092) (lf 936838890701586468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 6375612447) (lf 1008889887468552216) (lf 6375612447) (lf 6375612447)) (node (lf 1432179319744348190) (lf 15033204832) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913153249393756454942) (lf 7969786150348663422988) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499043) (lf 810742498980167724) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613961) (lf 1053958869091172436) (lf 1613961) (lf 1613961)) (lf 131407411765419)) (node (node (lf 14161207443) (lf 12080734260) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486540) (lf 12080513076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1103500665089097736) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 2214797333) (lf 117657073139798) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 1053942375879884854) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 1103496269726875696) (lf 122609976631447) (lf 122609976631447)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 14966841503) (lf 810733702887145500) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8265096220299510841420) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 7969741122048971030554) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1187979) (lf 3449251) (lf 1187979) (lf 1187979)) (node (lf 819750800901554310) (lf 123156845821996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 123152013983834) (lf 129206509461699) (lf 129206509461699)) (lf 7315693613)) (node (node (lf 117108525670547) (lf 100064887078966) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 98964100300852) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 882782501033508876) (lf 5839167571) (lf 5839167571)) (lf 1007725)) (node (node (lf 7969714099905612644488) (lf 85772107743256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161190) (lf 954865381624414266) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 1103503967784779846) (lf 66526963769431) (lf 66526963769431)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 123705863938193) (lf 10469802012) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 8634085144969901506636) (lf 14295867589) (lf 14295867589)) (lf 1859683)) (node (node (lf 1140957193) (lf 810731504870522904) (lf 1140957193) (lf 1140957193)) (node (lf 129204361732267) (lf 963864886311043116) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 123153356292192) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849)) (node (node (lf 7822230220957683957892) (lf 1106020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 1103496268250480666) (lf 48933972369429) (lf 48933972369429)) (lf 1941693)) (node (node (lf 711654513434574986) (lf 819738703118647320) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 94905178124558541550665754) (lf 1053944575440011322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 7969669054559328321544) (lf 15101272217) (lf 15101272217)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914654638221) (lf 954846690597830680) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 123159664394326) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 15235113123) (lf 1053928081825939484) (lf 15235113123) (lf 15235113123)) (node (lf 13356277897) (lf 116555078385748) (lf 13356277897) (lf 13356277897)) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 85771235934236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 819754096281436212) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1103464381204840456) (lf 7449862223) (lf 7449862223)) (lf 2023635)) (node (node (lf 7896026202252887867526) (lf 116557561413716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557072917) (lf 963870383869182006) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 855775196920397862) (lf 52232775721031) (lf 52232775721031)) (lf 3252619))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 4228112407) (lf 1053925883742339096) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 15033368672) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 7674755343157132083220) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517413499013) (lf 8633895976193365557292) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882010476680) (lf 1008923970986836054) (lf 972891882010476680) (lf 972891882010476680)) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 1008905281906409524) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 8265060178308352278580) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 666609718516678668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147447)) (node (node (lf 2214797321) (lf 9328967770) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 117660227125306) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068439) (lf 1103489673596534846) (lf 135804653068439) (lf 135804653068439)) (lf 3326221))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 53328528793625) (lf 819740900128636956) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 954875279242330188) (lf 15235375299) (lf 15235375299)) (node (lf 12986944727638820388896) (lf 7969903251635556663322) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 1368201) (lf 11543642156) (lf 1368201) (lf 1368201)) (node (lf 1053955576127045770) (lf 128649974808666) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 15906480301)) (node (node (lf 117108525703317) (lf 1053944576715079738) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 98964100382772) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1103472078591655956) (lf 5839151123) (lf 5839151123)) (lf 893021)) (node (node (lf 972865490711117960) (lf 94568200896536) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9076653868811560468630) (lf 963872582892437562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 1103500669920936016) (lf 53332287332377) (lf 53332287332377)) (lf 3195163))) (node (node (node (lf 1188963496369373188) (lf 3539291) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1008894837821505688) (lf 10469965852) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 954875284410613892) (lf 112157703045196) (lf 954875284410613892) (lf 954875284410613892)) (lf 15772442819)) (node (node (lf 2214731785) (lf 10200743947) (lf 2214731785) (lf 2214731785)) (node (lf 102816082649251) (lf 1008900881242652716) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132676) (lf 128650914381924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657386792527724592)) (node (node (lf 47832447049751) (lf 1138790) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 12214730806) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1103489671583268896) (lf 48933972254741) (lf 48933972254741)) (lf 17248936159)) (node (node (lf 1286173) (lf 837753101628162072) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 13690945612) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 6493992579054663139336) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 8117414157133615939732) (lf 963853889852588056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 14362214486) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 7010456379322219577356) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528894275619) (lf 1008892085283848220) (lf 55528894275619) (lf 55528894275619)) (node (lf 1777863) (lf 8634085149367948017748) (lf 1777863) (lf 1777863)) (lf 109412288176133265261609034)) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 112162266251316) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1103473177297993736) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 1677910037) (lf 116557561512020) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995733) (lf 1008906378800791606) (lf 103915996995733) (lf 103915996995733)) (node (lf 47834326425623) (lf 1103500667102363686) (lf 47834326425623) (lf 47834326425623)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 10805829783) (lf 774704903854850076) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 983140) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 7453232285785140805654) (lf 14967038159) (lf 14967038159))) (node (node (lf 647185) (lf 3424627) (lf 647185) (lf 647185)) (node (lf 10846928735012479320070) (lf 837764094731173932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 117654590095446) (lf 58829979607107) (lf 58829979607107)) (lf 7584194667)) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 8265096207105371308084) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1103469879031496716) (lf 123709085573325) (lf 123709085573325)) (lf 2023639)) (node (node (lf 88520954929301) (lf 123154631426144) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 12483084346) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1103500668712976446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (node (lf 10625473221738958618640) (lf 102265050841116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042021443) (lf 1008918473160212556) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 7969786163542802956324) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1302663) (lf 3441021) (lf 1302663) (lf 1302663)) (node (lf 1450121) (lf 8265060173910305767468) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 8053899354) (lf 42336231399437) (lf 42336231399437)) (lf 62129856929839)) (node (node (lf 99516339626117) (lf 14228185172) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 720658411603361814) (lf 14295916739) (lf 14295916739)) (lf 2105589)) (node (node (lf 50031738740763) (lf 7896017195049270280216) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120606745) (lf 102262098313274) (lf 8120606745) (lf 8120606745)) (node (lf 14564384981) (lf 5460866824533992112136) (lf 14564384981) (lf 14564384981)) (lf 3440925))) (node (node (node (lf 10268844169) (lf 3342687) (lf 10268844169) (lf 10268844169)) (node (lf 1335331) (lf 918820092602056732) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 112158239932492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 55531981545509)) (node (node (lf 5436088337) (lf 963853892201398296) (lf 5436088337) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 94564845912108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 128650914431082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974931)) (node (node (lf 84023517546408279848181766) (lf 1138800) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 8265060179407863906358) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726246480931749908) (lf 1103503965234642976) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577716415)) (node (node (lf 15944730714125) (lf 10201284632) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 128656551526476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584816600607743361050) (lf 5534689831825006821388) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p38362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1e07c8f7a8fe70d1403182331eee1fcc7834fb587763c5a3f9c7f3118e209271fc3b7077238fa424c82b10911f5646a87d48fef12d40e84799802e1e643fb4fb3806211da7d8c09104923ea27d7c23f01d53d6601984769077060c09a45f79eb20baa2f9c5f70be63a223dfc063107503363df80cc9f5b17bc3364fab822a146c0754fa9822a3e9e28e80ea9f4b178c13d4fa38dde14e27d0c08b1e993e7e41b87a29ec73d8c1314f8788863e1a7cec1c704f53cae79580cc9f370cfc7834f998c2a3a227cbc1151e61211646b88449e63024c1a580ea89a70254269483b876e0b1a3dcc05f019a1ee446a87a300ea001c78447bd819a3cc40bd4073819a1ee43de88d5118e1e8c41d8073001211fa26bc09509ad3e56035834d01d53e4611980891f213e4e1df8f169f23047c1df8f4c9f1f15140754f8d8072027a79fc50500be3cfa787cf0f01993e2e02f800900e51f0e3e180cc9f13017c0d0817a9f0f1a742634f859e9e21527c1c30b06c53d960d08f649f031ee406647a78f4e231c404836480f3017c03c4f7f819a1ee446a87a300e93df624f85be9e133c241604f7b834e3c5a45ec8dd117a1c2a7bcc05f007a01c27bbc3e908513dd67a788089e033c0403c4f73834203dc19c8f169ee3017c0394f6f80be00fc0394f1780be3cec43e87f7057e00440038f169e77017c3d587d11e753cae79582c4904f22b44134f1d802e033478e8792900321f44004f6d80d209342d481949067231c4194f5185120cba420c82b10811eee3dd80cc9e3f0fa40668f1f03c1097e7a8825e9ed73d3c3d942e787d20b9a7b4c6030aa6189c2fd4f6781160b9a40dc8dd10353d9602f80f70456097c0bc8f639e6a1f9a7a0c141181d0c9e0478107064e3d023ccc87d0f313d863ae88cb11ba236a782c5c5038e16ea3d0c7a110c121be46e886e919b233c46647c18f82033242dc8dd10b51fee78287fa9ebf0b341e748b7820a22da7aec51f01d51e6e081879a9eb70ba47acc0cd1e3a1ff27abc8d50ff53d56142868d058d3d4e46387f29ea31f9c7a7c8c70f4d3d3603080cd1e62060240cc8e710313d2e089866104f51ec646b87b09d131c2c3ae8e8911753d263418f118e163c444464f4180a602c2797c8d70ff93cae79787f28fdf018c7a0479b811e012c05847918fde1fdc3c8879b0f4620fc7954f478f7a0332795cf2b00e93d16463883a9e871fdc43e883e9e830a141604f3f8886120279ec4430b42121a3e6c1a71e4d1e5e03080f9034e03343dc87bd0f221e5c3d187cd1e7701c400281789e73026c1b187b1100f235c4034f37812a14640754f2d9e5a033279ac8c70f993cce07e8f029e631f34797c8c70f793cb63df8ebb02f1202e3cd880a9e57002424048b7811e085445b47cb91aa1f2a794c061007a03dc0d08f2780e23c060668f010f451f6e45687da9e273c4c3f74f25846205e2791c8d50fdd1f5e46b87d6906f235441b4f21819a3c7e3eb8f1d91ae1eea787cf0f0f813c6e03182bf04be1fbc46a87e483e302440f84f198246064a3e7c7cf115a1fd278bc17900e23c563e58f1391aa1e8a3e3c8d70f8d3c4647388ba8607024c1814eab812a3aaa787c2bf1e1b1e6c3fb4f0b86b20f4a451c8dd11453c263fb80cd0f361f02181c355060507d604881f49e0f0a1415f4f058f2220141b141f5825607d2781c363019a2014780c8d50f7122de02880b08f3f1e7c45b4eff8a5e13da77ec09103e93bee396846f0c3a1622148c29105261c823d0c7a111a53be630782590ca13bde0c583d29deb02942804ef383ba0812778c41d02aa3bae3978377074d194e3ae86531dd6236a776ceed0ca13bbe75680349ddb216c775c8dd11053ba6396855d0bc2187c0ab858a9dcf1cb41bc815d074d22fe45f870a9dcb1f7c42ec8cf10b93b8e43a8889103d3b8642c886d91ce21b276fc5fb1dbb1c2c43888cf117d21964738864901b233c4064edb805e00c433d4ed98c42029413782209daf0a5c1ab83009dab1cf42e881750b493b4e1aa82fe9da30d4c1804ecf8aa2156c417c465002e20bc46a878e9d9b1d1c3278ecb919a233c442428b85160a242014ec987fe100c049828906aa0c02191c28906460bfa763c5b50b5a04d22e1c44f0b853b1604a8521089e135a761c1bf0246059a760c41708053afe293824d0b6a190a411c8d5104509d606b80e704e93af641e8ebb915a1f3a75cc41506f20e9275bc73f1d3d3ad606e80e300693ace3938eb18d123abe3ae8891119e237a756c28b051a1c82755c52309ad3aa629580ea9d4f04a42b34ea58c3213f2751c7150e3616fa750c51d1d3f090c3214e9d8062112c226816f07421c8243cc8d510f13a6e09181689d331864280427d81a2037c13c427784fa034c13b4e9795b2105c5e24e9581ca09e2749c11106d5170e04a852109a116f62e187170b7913ae04a844909d614642684e918c42107c3b94e8f8c421dca746c5f91d171d744368e8991ce2362743c28f05fd3a16465888f91ba223a741c75d100622e44704e818e221b5c73fc6190ee539f63a58607097617fa73dc6030bf539e62a0854901d5328609981ee991f323c65085cb1975323e2e785d5191d39de53a840d178539d62098ad69ce7157c2b080349ce30a3c1a982ce9cdf180c3a586270aa617e2736c6c90c1a13923a3c7250e8d) (ReplayFast.packedGroup 6 0x3fea827c7b1107138b607d80ef01f238b2826c48120973e7c03a50498a4e08f42d68ca104de190a823c24302263e9a75ec0610b42235c75e8180a08b0cec214504386761f044148428a083186c112503f807e120481ecf9f1ee140ee02580b2a0730d4428f86ec9c8b38fc72250378256087281ac6d709fd40ce1dc81788cd717bc332c66b0ec61992818c22d00e140be11b83bf02f140b60c9819b0b52075a787c08900c60d141198f0ea05708fc13d4fb98cf23ee2814c61f0ee53cf619f8f3ca04f0d3c1b550258e821e0a811c6370cc5114e22984510e414086420847e9e3f022c1a08f1ea03f10741d245f781160d041f485f6a03b05b430f8220a037229c43885f89e7b0a141f483b71e7a0baa80cc5510bf13c4e1408f791e260afa80bc3770749405608e8fea9f6f0cfc7db50138a4e123a808c069049603aa807c73f0f1a18dc3c3500d8072138c7b8900b9ed60272804c7ad10ae14ea803c24d0325401636986b8a0071ba43c150018c0623027ffc3b71f353ebe0348fae9ffb03bc01c8f709ff7197413c4ff98c3a1dca0f0c3e9046607827fbc34f049e3ea2754c24f1d513fd60b48171024e0e927f9c5df0aba3bea7f8c64d0a6d3fbe21f847e9fdb048c0cd47fb849601a43fd4feb808a0e5c0a24fe98f4601d27f3c03903f601c27f2c01509013aa61ae8ea89f0b3e1429b4fe387763c92279c37107d90866084821909e602ca7f0c8430f861e8c4208075001211fa7efc5a103013f760a682ad00693f6e1d7843a9f9b3f3421d4fd98d7219e415c4fd7888e123a7dbc2851e463d5c15f8fb705d53f562c9848e9fa73ab415c4fd19e1a1eac03c4f3d9e7a1ffa7e7c43b0e7e3f361ae87829f971cfc3c14fc984963f1e0918192865b14a40754329865a1dbc1944217842e02c27e2c6d30ee53f0e75786869f8300bc09683a705713efe1dd8f9b0f9e3c92130c285011609827dbc3af1f570f9421d4f919e9e01e27c6c10909e202d27c4c6d5065d3e06045830b1f013e1e06d843a9f030a0c130444d889a112c3904e7f8f1a39fa7b9c78d0e7e18dc3c14f5591b6221c3274e9d81e6010c18b8e9c9e87214446d4f3d9ea63e6a79cc1a11e493cae78687ab00e93ca610a8fb687ab067403c43cd879a1c641ea4f1b9e861202784cf4f00e93b3e07e8f1a84c30cdc1304e9d810e3ce273dc0631e1139d60318f2a8ab315647674e6d80b23a723c8c0650f21239e1158f2885cf022c17348e581f614da471c33b06c923860468f8691bf145c31948dd868a3e4246cc0651ea9235e2878f3c91ab01b47d548cf84563e22463c22b1ee522fe0438f8c80eb017c03a407780be01da351c7490d451a863a486a08d3f1d2434f45fd8e9617f22fcc74b0bf11a1639386848d0f1c9c34341e18112078215fc063057d027e043809e85d3022c17441e38112078a0f3c08903cd120e032848289030194240409b810e026a261c08d098511fe032847e890f0194243448580ca1212161c06305850b1e03182c68583018c16042c580c60b120c0c061030105ee030817a82fb01840be417f80c205fa0bcc06102f1130604684c0898b0234262409d810e027245cc5331cd90e6e395839a8b031ca42c0457f8e5215fa2bec7290af90bae04582ea898f023426343ed8e9a0fb22ffc74b0bfd17ee3a585fa915f1d2c73d43f18e9a0fc21f7c74d07dd15ee394857a83cb02240f248ad9cea29d2344c7270d111a0639386808d071c9c34148a7919e22fa44ec8cf113921a646788689123233c448488991ba2362425c8dd10951e5646387948f93231c3e4484391aa3e023c7c8d50f1d20b646a8842824320b40904821905a2082409c82d10251f8e41687e2910f22244434875911221d2435c88910d52186444886090a3222442847e191121f82450c8b9114d227e45c889e909f22e442748939172224a3cec8e70f39226647388a090ff239c44c482b905621fa42bc82b10ad21f643e88ae8fdb21f43f6487b915a21ea40bc8ad102d1fa645687e88f27235c3c9483191ae20c23f5c8d70fd51d76472875c91b7238c3ae48d991b61d72462c8d90eb9230e470875c9183237c3ae470b918a1c2a45dc8c30e151f16460870a8f3b22ec38541218f8a048200bc79d002d1e563ca80168f271e4c00b478f8f1e005a038c0f700be01c27dec3e904660d042144f9b80c63e6a792c11f00c23c927b4c74b1ed13b9e20a8ee69daf024c76b4ed181263b42769c0931da50c8e049832289a3025426840b9811e02e205ac08f01690ea639783a887571cbc1d544d5812a1352167c06b059d0c1e049830685ff024c17f430181260c02743c0931d0d0c1604983048b171cb42c5419380d2064a0ccc0690331066e034819a8167023c05940b1811e02c205bc08f016d065e0348196832b01a40ca45918e5a16422c6c72d0b19162639685888b1f1cb42c743a78e5e0e9a1d6c72f07590e9639783a49943024465041ef812207ba0f6c09103d907ce04881f29d731cbc75c4e7180d639c27ddc78d0ee51fee1ae8f5c84c31fec174425f83720982038c25f00e13c6611f8069037e3c627dcc6770069200e45c88029f6f0414139421d80d208fc0e28192843708743b8821a900f0cec07e83628ffb201c3fe4f7b8dae13da750c65d1d413dde32d8276891f01b424748259e6a2092414c87d1051)) (q (ReplayFast.packedGroup 6 0x44de12090d08ae31c1c2b88686a26b104c36880992267230c42784e8a2630df40a883aa9e8718347a188b8a25f1b7433a869ea25b107c36b80af065d3ece00e8fb2a257224445a512988b61632727c6191c9d449e49e81411231387e3618e1ea24b19c43938e88a23f14cc7aa511da1a6194280ec5430cd9393e04a808f0da6393a7f3c8bb1e3321842bd4e6b8106074a734c4bb1cdd396e31084fc931f1b444c74e578bda162a728c08303a9393e2a184fc92471b34491480f9126203a725c137044538d630b85dd212538c63398682931f1b3c4c7491389761a7a484c4bb0bf123c62a8857c91db23b448488f1028223f2484c13d027624ca476c8ed121204fc4894e238a9e17342be4e1f8ce60b9425d86a292ff023c014801b0122407410d494b8c4a17ea48dc41b12350216042898691d3230c3cf86f0810b39a44a9808511d2243c4a5897f03ba25a24bfc0d90052066c48784230ec6036c067808f0126024439f900f0f0e16a41b5897f0c3a447c7298e511c4a0c3c48f497f92da0374067808f0122152c4ad897f123e14cc04c8e229bf7230c4a7c8930d01252e042876d0126023c3b8833105624482474c8e91285246e158833091d339a448780d901b610ec0428e6912a625a42068373005203640c9819b03ba0fbc40e885d224223a42f28617123523a604780911c3e0364067827912da392c1008e35038605744748962810b00a406c8193010a179c0cd408592d20364014819b010a424c734895301b610ec4a1891b805203640cd891b201e447a48dc90f0122077448d8e54928b1b2446d491b81b600ac04883b7059e393a474c603011e02442a885d50afa39341008e24810b036406d843b010914c6430857c884f18dc333442586260fc2042c085084a448420d891f0d9e25c2212c0d9005210940c94085884e1d8404244279cd2077c01480d903261dcc35e8425884a0574890442581b200a40cd8969026e39a44a9890f0e4a1d34206860912c61544807911f20fd077e014801b0e5e1cb40b74085810a00a406c819b201e25b2042c02901b2064c0e08f19026e39a44a9891b02ba250c4b48645033a025404780850122180c0ef8425084e243c0ee911f12c623a47268df11cae38942a8825b00723dc42be897f0f46216c4219105110614c432741df811e25140ef81dd1226175472d8e311fce37ea4a2c6450122447c72a491b925e0364014819b1cd2006c0b7855d0b1204dc4a9891b07b6252a48dc7250c060f6c1b884090e9a023c049890b03ba11bc4a2894f0d9a236c46087e1101a08241cd809905360cc448d4e6992a600a406c81930336023c048911d130e44947c38e690ec61d947354f8781b23e1a892c08f01221db43b78e6b84423c641114e69812a3ba4049809122421cbc20e8155074e1dcc891871d0c421ae488f895b12d225ec25d8e691cd60fa472b5123811e024430d826d044144864a183db125d447e4b685d512c51e863d0857ca23b023c04881c3038e086a88dc55120ff41fc4605119a15215ea88bc7250e8e232c88ac88f11121c0434151138e7e1e1a888cf1502f10a5614a82970e41443e43788830ca14436855841f0165442e08a854a8f1f018c140878ea2131444221868d090d441e3468484a20b02342878842a2070d1411d8f46a2030a0415350ff82b20eb2228c5b108a2123a87ec6470c6143ee083831f016943e612383f903d943de08890f5848203aa879c11121e3090c07550ef86960c6c14482fea1db090486b50eb8d8e42ea871c06921c543a63398686a1cf434407580910805439626e84db1c1d40f681e847e8353385c0d48dfea1c701b42de50e18a521e0a86fc113020a385286ec5072096121286dc03909ba027286cc05702d9435e1a7843aa1ab3dac04d50d3910e236a868c09306aa03aa867c6d30d69046e08d811f1c0143360988efca1971e4c3d247bd80c21ef2864c05b00691ff619b83630ffa3d9a174c33705060c2c17450c78dde0d92862c2450256066a861c377083a0e9a860c24707f20d5421d50bf87f23b4a85ec621015e0892720c3b91c8142ee3388682a173153c2e4857ca16f21fc44650b58ce21e723aac7590eaa1d4c7a4c6711e9142ce0aa83a682e3185c2c4416b82e200740b550b18212152a857c891114942b6461879f0ded42ae08480b4a153218446d50a78c061942831c6c120c542961bc8402a147216c44786810e0e15ea850c379074d427e3a185c4a13b0ddc846509b8e860f4284cc55d0b19425e04181d6a12b230c45086a2a12715742c5509186ee0ea2847c5e90b1142363a1818b07a1422e17a8ec0a1131f8446d50878e86062c842c5e70b7d420e441864ea1031d0c0c585e10b7d41fe42e857ca0fb14cc36484e6a0f705842c750798baa15f42bd813708b6089428082530a5e195a83bc4170ee5417e302905ea0eb09bc13380eaa0e7058c1d5507182ae162a837c35d0dd9081e1298206a0db17a4331449189221622835c2f50d6941a6462837110320fc27b0cf610e8d419e17a83fca0cb0dc41f85063811a022c8304e6382c60eb2722c8cd114938fe7228e3f0776398a830c6730d45417e2a885fea0bb1cfc3c5505b80c620fc7a28f0d1e8e00341605059811e041407550578ede1dc427b50558d26227c3e2505380aa02ca828c4d309ae112474c4ffb8226) (q (ReplayFast.packedGroup 6 0x187423a907aa4f32294448913aa4ef1c943938b56a4eb0f6c49f4ee39dc60fc2939c0e7032549c636e8c0ca4df00bc018830701d2135a841c86f210549b62048bc4a4d700c4010816ca4d300bc77e526787be27ea932c3db16d1498e1ef89fea4c30f6c5b6525f87be281a92ec73716e9496e2b18034a4b316042bd83970ae141863609060a4af099407552118862495a83cc6211196234c42d888720f147e68fc9210a4af1d043c552558afe494e4308894a4a314941ab83070066135a927d2451661493638d87150b75492e1e89249848a491e09581ee9dc339bc77090b8a48b104453b52438a86198a920d089041548fe430857ea47b19c43638dfaa47742a42bf5239914648de45986f0a46b104453a5233868a3ed2918cea70e4148be2b28720a45b154482f8ee10af548ae2b2818f213d48a60a0813f139d489e4068870a39347240ea506588124192912c3db14a1488e55581411961488639287291689487e11e80eaa43b104453650958e92425290dce45227d48668578682a42f1afc67c521591961d1a909c2591405484658c920f881a291a906c1d1095a0732905cb210822299a904cc3f240f0f6c5b85205851e0d4c183520387b627a2900c12502dd47fe2e78a12a3fb11c428051fb8d7e1b04652506988121d3483451f98812104452f51f787b62dd28faccff0d8e33da8f9c5d50b922d2a8f8c5d50bae278a8acc0fb22b144d630a9134a05b09348164fdd856a3f7278fc2331e3d17de11985f69f83048c7e051a78a4a469a8c1c0fd23053e2e07d8f8aa18f0404863510380c6440a12fc0f704bd43f628490fca1bb03ec86e4ebd84723af2783c3391e0d46e636091b89de7103477951978daa465a815c1112055027e021809ea29f08d48a7513d8e5a44f2880c03d2201441e28a9106a1ef0d3c87b44278f1a109a819c2372065403607a900c85cf0d0417348e381fa238a470c50d11c1237e11d88de91b30d0c46c48d780ca235a847c617211d46a628291a8a3df09240f751738c4245ca874c6c121d1124639f8490a25f1afc89750b3883a42ca8f6c35b059d42e630590b8a21b04248864ffb84863fea45fc0ef117d475e1bc91d6a34709248d149238da2248a650c2491941086602882189daf1ab476b4e8786a63a1a13ac1c704e947ae3468790a3d314ac8f3c35701d5479629184d2a3c714cc32751e18e561d3420488c2a3bf1c641fe51dd86fe0f3a711c13f1c45476e2ef8588a3b3179c2de51d7882a0ff2039c0730006003c81e4df9880a37e41fe4217820a085a8eac6c70d01413682682c2a3a703e43c851c3887e00fc1dd91c30f4620dc791848101960b1232ac2530ca9474678a8f70a39f1c7c1e951cd835a00ec81851cb86f210541ff51c983323fb40eb40b7821202da8e3c30b100d471629283570d5e1bb23c8d04d0f21470e0d38076a2930a148a451c18f1a1e1a8dfc05702dd46f65da840d14cd46ee2068a6894f7181453d51b988c243a2640cc7719021b243638c74990331dc67a86cd190131de35f86c30d8231da53dc6130c2229ea8dbc41108262aba6adc93d138224644c8814108c2356a8dac6170b15379e0da8de6a3671b1c87586830ce631ea8d8ccad08c231fa86ac03921a914ee326853aa35f032c06482bf0f9e05fa8d6c281068a0afa81dc103207507060268123038205a2779c6091de546ae30585d5222d46a622084db0981469e35784d69da30a3c76851a5868a0edc73a50d581de43547b851a382663bf28d0c1b701ee3dc2812d0250875467e3698677099a1aca8cdd19b181246762e58c36a33717242e78c12a3330a1c167519785ea0caa719c055016137a66f481a71c654656044811f04623c724d4c5cd0ba2174c65149998d9a1a024c9c9a91332173c4c949a98baa172c4d4515b8d1a456a8c9c6210449460e1009182a32318742c7518f841e02ca8c6c6050aa215ea8c5c6c70de1434e86986568cb319643215189875e43028c3c239230b16840bd5183862e026a8c0c3bf118d027e18b809e9bfb0a0415f4df9883207ba6fbc2851cf51fbe19f87ee9beb0c3c18b8df49bc337846fb83131bf137966fe84df1bc945963a0916491e31814478517f8f3a23228bec83d1e8a3aec7a3800b02f545ee33986c10d05241e3978906a2f319c43405177868a3e4a8bac61d212545ce36b80af0a0145c615086cf0d1145be8658f70a09b0054003904ca2db20c43d2516b8f4620dc23f504fa09e02728b4c54f0af540fe21f903ea2cf01b4034855d0b8137ae0d58deaa17b0b1c3e781809d1f107c85e4907883a3a3a475c90711d54596035806908620dfc1eb516380d601a41bb83d29f171ea441e8f8b08fd411611690449f6b069c7da47918f220b028b0c71b0e3e0a628afc41707fd4576140915b868e0b028acc5371e133c2442a4f9d81ce035c7ce515789de455622484d0a2a71d043c2515188323a3a8a7c5f503cd4536118811f0301452e2b1845788ae1c828a4c33f058d451e11b8180a28b178c33190e31cf1124631b878d0bba198c2ae84910b7524c683a91389223230c450869e91f7228443948eb91d623ec0a088ee920f24c4483813f122124c609e813b1261450e0348195005203aa8a0c8cb111e1a0276fc6090e960dcc0ee8edea27f1ccc3a3513d8aba1d0c390513b8ce61a0289cc61b0cd1) (ReplayFast.packedGroup 6 0x4d429b7c41926dd4f1e4488e3099af1d2c3a48cd690d321a460353c5891211629e1c46f26592c2658485a4a78318fc24685bc9f1f14f47c753bfa0be4ef647d869ea7334e6445753bb8066159a9dcc57f24a644ea272c4bb09c94b1e14d8eb8a45b12ec230918d245a217c0ec88a1258e100a9dbc73d1d114ed639392ae90d32da44fd8c050aa621a29d7ca4b080600bc9d748698c4e21a47b453b390da22329d8c453091d4ebe019856705294eb6393928ca757153c60a53a98e7a16929d3c6050aa24e647b453a5a16628029d1d0b3140d4e8685989faa73f158c9444eff89723bfa9cec5d914014e6e2b1848b08b14e669c58870a72f0de485950838c06420c2fc53958ac61c829c9c51909a54e2e42e938b0af94e461bc938f88323b2475c538d90da17ea9c5c137074d4e269c280550445317e2a986271da91bd629986f48fff0a0c3ca87ff1ecd315638c878495d3317c6264adb95b61b443618ae895b731543628adaa70f15444575385843e088c08280b49927154473e4c4d992618343018c4c9927313c3038c9295f31bfc88c4adf95f21b0c3628ade95f331bc3688af8a7074c3c59853818e4a1ccc33a917f227d4dfe39b8733171d4df6305860519a94dee1ec89da9ddb3bb42bd522d8c0a48b29bcd35107f94dde3018c98a6d74dac9ae5375812200ac525537382263bd29b8c6750dba1a82588c7370e6a2c429b7c37926db058c1d3536b81c20c029b4cb270bb6173c4ef536788324d0c1ff8241043d4d96306860316694d8e1ff840101264d429b0c091012610029afc55d251125fe06780d904f625fa9aec41926a200d49adc1eb14954d6620c932703d61064993930d03d206529abc0d70c854d5657a8f6915dd4d4e20c934ca6a30e141c38034a69f02440478222a69b0dfc2188741256d4d2e5bb8b75225e2dca9a4c7370e6a2daa9a3c27b044149ce76284d324e617129a2c5cf0bb627f29a1c21f0446041413d53418e961d24670533f8e961d24614533d8c1a180c5be43d9a6162de41ec8a0aa4ff49fc27f533b86ae1e12986c37f08621d0498683d6a67303a4321533786fe48442188741266b0ff476b8720a66723144368e7ca23f183488f51db8aba187c8ed53318aba476a571ce8315c54cbe99786c30d8a2b92997cb0b0da2320a55cc6c50d7e2ae2996c61f02ae17b42c8532b986e0f6c5b74b7f9732181c5bf532983b217fa725c72b1182230c406880307360c6404b8e4aa64f0dfc21883fea64b0dfc21883fca5a71d2c96953238a6602642734d4581323512434c87110d23b52584c86910e12c0658486cb0d8e2c0267ac33d1e052c2667a86cf16114c8610681eea63f0144058531d8e963d82632c60d0c06319254bc60f0c062a5a3efc7df0fc620343ae87058e0a0e6a98dc40f15a54bf620782a125f94c66306860318c14c5e98b86070c0631ca98bccd50c1a31a298ac40f14894ade95b83fca6270a8456c5311985a180c61b530f881e2b625a6c051020e02c259bcb370c0e2d32986ced107f9292e20183ff06aa0c02524ca49149618245a64a498c06183c524530b87b60f7c4f2530998d6181c66753079d0a1d1a982ca6b0c0629b2981c37f22793d863928f60a6031c741fe52ff8c12183c61152fd91824bde406889107364bdc34352f5a5ea30da97dc3df14054b2e36092caa5f30f7458752f788b604dc2c752f58c1e29da978d2f11506183455152f18c2a183c6394a7fa5e218343078a7ea5e74bcc5fc861514d94bce306860f14c94bc663586151539325e64b860718a54bbe5c4860317154bb61508aeca5d70dfc20252df8b9e4b7a974c6cf11113c6678c8894a5cf181495752e58aa24b8e2a78cb4a5c34aac52352bd88224af295dc61325753bd63108ef4a5bf189c737887110d2229c1da85a4a50f4a1c3a352dd8c0a184463052db881e0a8475952d98d9a118488c52d7826e0e6a96ac6050c16308a969c55122314b4623090a2a55f103c95752cf88c24ad695a885f0af5317e30286110c16317a91dc46124754b3608280b0a5971b1456852c9912242ea963c2e320c14b1646188c1112620341cd87090d0516062c08894a5870f6c55852c186de1cec3ce4b138e662c4a95fc0e504e5446639491189c471ca471188daa57b103c51d52bb8c1629b295cc743031616fa711c8611c454ade76891dca56b224c89d52b380a602e222bc45508ad4ac62e585d5196d4abe150928c9d071b0474152ad88c22662955c41315594aa64608891133131d62078ac895c731d436786cd15c531d658086d118e93a0e36286c315c12a1e741831894fb30243078a6694f329f49548a790c1a2a1a954c60f0c2a313a53ec6110c16184c53e52a580a602ca53dca7b25494a9e547861518ad4a965f9861514cd4a8e6099265a4ca2c82950c80f073548969128a46a53f1b045fd529d8d861b0463c529b8d861b0453f458190c21602408c811102621843ae87030afd4a6621887410f0d42a68548580a52f339c2e48cc2a52b232c949c5cb0e8d477e8ef8786a523154c7444cb98b9632e2947c3fd048e07ba946c7490ce61b04945ceaf0d0524463a486730d822442944c73f0e414a1e465886f1cdd4a162589172a5070f7c500521ba43644ba940c89121d149fe26b85190a01484e9098a6e8ca31944765cecb0e8d49f601884d6a4f7)))) (q (q (ReplayFast.packedGroup 6 0x12fe61f8311862212fc1bf932b097e0de41888b26a4e718145cc4311897e0c4493992b706fe47da95bc311188d395e0ab8e56a4e70c4425f837916594796150840f254243a2588d1e524e50c4658892b7097e0dfc1888ee907b20dfc1bc8b0f1dd20de41ee89da96230c4430f92b70ce61b043a484bf06fe0de41b6871f1622498430192c30e4e4bf2588c311256e12fc1bf837924c24c3458845fd8d3e23ec2fe52b795b24adc98783110c3e19cc3608749097e0db438f872705424bdc460860318594ade25f8379166131be3038c6e9dab1d243039332897f3b5425f9353265546ae8d583a49dab0c4425f936d164d392e236858e897f392c76a84bf07b64d4c5ba4e4b8622392c7748ed5097e4b9c9854e4b86223b5472584bf25f2180c3a58419256e4d3496152b78ce61b0439382a1081e230444892b70d0d4be676a84bf26b24c2a76ac4bf1daa176c9e392f9261a3ba44ed530d8b9e2c8a97cc4bf1daa17549e38b209dab4f1c5968ed5062212fc9e392e71dd24b7e97c89da9dab10649a68e4b097e4f1c1888b11961e2c44339874b0e4e2c8c313855325be12ec58f874711924f0c4328ed513b54b9e8b2913d0aba3ba430f872d0e8610649ba9325261a4b9c99b82970b5205842c4844d26b9392e9a984bf278e498225fc4bf0832392c3a188689c970c4425f8ee9278e1b7e1ec8b30897f4d4c61683110c3e4f1c59884bf03b2392a25fd30f0c061d2c8ca8727097e4f6c1508aef0aa61b7a25fd1950e0e19cc25f8ccaa7b7180c3a5930f232a1c9c4608b7927be3082725d3c7185a106420182e31662180c3a583110c3e4c3c8ca8ad90832392c1b78b78a78f4db418853a58d824e429d1c5df21254b9e30f8419261a4d642ae90930b524cda95bc45b265949e615682b50069472e10683a6a3570a6c9c84ef78e863bda8cac6cf0d822c2a188d195062246ac20c8b2907b64d345b851ab88324d341bc8b7107ba42cc5015195862230fa25ecf1121750c461888acf062212f48ca872718664b9c61144bda35612f4188927908321cfc95b91caa4f310c48e5c37916de0f749d251ab986e0c4625e8419232a472c93c831123562ab439f92b7258546ae218919ba5862ab2188d19524f212f49d1873f08320c4495b86cf23550c4620c873f256e472c59684190c1617549e38551267e1cfc58787370ce61b3c3938f610e8e4e444658311117a4f6c8cd53c78e7e4adc93053a3a32a49e421886cf2356465425e91cb24f210c45978b2d0c1649843a593999c621b745955261a4c22c9293ccad9097a46548e58b31188e182c9da51cba4f24e8c9cc841923962b329ccd27927464e6420c91cb18554e6620c91cb278e30a28e5d1cb03b2475c2ea83790c16154475c828906020d5c9cc905ca7a71bf434153c7a67e1b3c8e581d90c1638c436d86dd20ba189461393871d7221c414d93c6a7474e8c56b86c7086217549f793d315614e8e21893eb06f22dd41ee93a2a7d74fac36784310baa3ae414d93910e6e2dda9ccc62527314fae21893eb27df10c42ea8b750e6e3ae43a3829b1196223c8758c40a7d71b3c2ea860b0e9238c436e8eb905364e449f3c73716e54f4e39b92c727214e8643a894aa4f349e456c53558c7e1e0a93ccc472682182c62492199c621b746214e318d9e1c9c7188889118a4a3445988990de60c2c9e85195897a1064609919524f138c690c88b3111e228c718831127a149e693c873f256e499293cc43124c9497693c93d0a32b304c25e873f083221a48ca519b90de228c2fd93d10c4a1b6c3c5519586f22aee5b483dd274121a621892b6897f4d0439384bf0ce62c2c670840f27a512fe36f840f26aa12fc55d46df9182236c9ee88751ed22e7225fd3dd10e112f643484bd186e2b3c6198c1723362c9a25ec4bd0d9e4b2c56a44bda7ce4fac4348419269a12f48d592c2897b4cfc2ea860b0e4e2ab44948b2d165e2c3c5888b23164a19cc2a7862725be4e443a38f61097a12fc18882a3053a0c5446588d1119221bc451879f10ca22bc9e886f70b4a1b7c29a9194a2ff45fc3a351ab8c161c9c150840f23564abc92e53eba7ce182c4348727083230846238ad91662153c3a486c10ce6103c46d88c110ea4f745bc932703b23da461653e790d2304c6028b211592303c8cdd19b0e6a0a8436793918e8e3a14718486988320de4434939116024fac9f353ed8bb2172c50e53eb9866305c611919b0e6a153c30293e98e8e232c9ecc88f10b638c49ec857ca7cf21a461b53a787ba27fa9c8c37921664d646098b0993f60f745b4486986f242cc434837908324d649c881d9161217549f393a6961307645848b78a74f2db49d38b6aa7cf17541ee89ff274e27f2584c60b185a282c61086270aa2175c39e8b0890d30de485993592722076443449ef8baa175c4f74b0982ea2c2245dc73d06de22ea584cb090bf54b9e9738b26a56f0dfc95b535b883200bc9ad53e58f3a2234718536d88324db29f1c0ab23254f8644890eaa7bf0dbc39393dd0a9a4bda9eec36f0e7a229a9edc1d906da0ffa887c6030ba2443c73753d9826e0a6c1d550d38a66434a9ebc1d9115d4f5614d83a4a43319cc379830d062a48649e84b01a5962c029e9ce8b1ed1392e1508e4aa7a319cc35053cf881e2b429e6c7491d5e44ea9e5c60b0c0632529e4d27b08da) (q (ReplayFast.packedGroup 6 0x2c2e136866480e701940394aef8322427a093c12702521c82576c0d701ce09ea49ec26b24ad200e31090348a7f0a142fb44f58d923d821ecc53f0b9614fc2ec89fc85ef009c2e383d905ed13262648ea487b310641bf937506221e34992843122a6272c1ab83d8899341442648eaa85ef009c17b85c706224b7c27a85c70622186c20c88030c6e403c21390e3086a10cc136917f124b00a49ae48038f1a186c40189250a7f14fc60249258bb24dea29fc5d313f513d62e3837913961064188878d0c36150c331866d0c7609bc8e59194865b1544302922c85ef009c2e383110c3613d44928927065a0bdc97c871f0b110cb649389250f1a171c30d84190a7e0cb431b8f73084e408c585851f20e914fe30d880315d913d65778b01004e311c2e3893d06221e3420c91e50a8e14fc4c184f5065a18dc80789cb1616439a27ac3110b8e24f48f28c1327061e3430d84191d160db43898b5b0ee630b415084f526b2181436f826d0cce0884112862503b204dc2fd922707353a2e18885c7127a1d248f289830a7e151c60993830f1a10649ba89cb232a4bf461681d916164d6430286251d1617ea8f2c3110f1a171c30d927b0cd93a2e3938e8aa32b0ffc52592af080524f6188861b05ee1c7c1b6858b0b12260c09b845b25f227248f2893c85ef465417b530ba18a073a577c3110a86009c2e3861b0f1a408c336826d26152bb65768aef0b9a2762985d36f004e47de6098c210b9a282a80ec5c1200e16ea013c0270e5a0c4430d8419203a47dc013831125bf186c23785431df616442af878d0c3619b433182151d5613e2961d30b25bd1a8e17186a2a55f0094868527b84da1b7a8fbc0270bd20c42351c4b90d4546ae58382a116b1466e136866c85ef0c443c6861b08324dd44e583fd07b20bdc1ab87850e2e162493d846d26d50f661ec917ea32b10d4219831108324dd44c1917f8f1a186c97e91398cc619b431d90749e3b11649a849c38ce61a7a1ecc0250601009e01383d906f20dfc43489c307b20dfc1bc836d004e466c39392610c0a154495786730e921c9c587873722fd270e01383d906f20dfc9324869a3ee2cb21ecc3d9004e21a459783db26a62dda434c02707b22c0420c8f1d138618145928c29159a0a841ed939110d22db24e1d33f16021c9c4e18b2d15aa103c15088c11ec222449e949c393862ab49a992c293874cfc39392af13853c765908c0f15920a841ed939116d221a6398886887b32c0401383110c36106439783d920392aee93c83a486eb0dd478e43d9957644e41ec89c78c0a30a21ecd13907b2272c55d841926ea0c446148b7512f2154439b938b0e8e21c4465885b0afa04dc1d58ec903b2252c4e3513987b22aec89c860508322db439b91aaa2730f6455d841926ea0c4420c930f19c24d249f44ce18aa24eaa55dcabb07b30c44218900f19c1009e01387130622186c20c83d9203b1b647dd4ed98bc640721ecc311268246541bf83790e261c9c30d84192706304c5988c2d0c0a154496988db08b6218443a857d026e0f6410f919303b217ec82f862509723b643b0854309ed3b6630d877309ea44e2196c37f06f20e1c38c871f0c36106431b8f73201e10cc21a83f71db20cb49c6c5e526db09b4213432d8c364d740c985c513060cb25add3410e4e2d3c5a28b5b16962c5c9ac86050ce64eda9aec01b02da4d3a999c5530f394c3e30d8419261d408e3c69022804f4ccc013535b961a0a845ae5237911e48da999c41926ea0c4430d930f8f1a18dc4e58b0b228948b69c688c4a43319cc39382a106de4f92711ce230c0a181c62b4e23993218446344027804e30b43028c1295eb3c4487549cb883210d40f483fe938f1e3420c8b0b25fa472c89c4907a1d6310a3bfc89321d5009e6238c2d004e1064609922d1805009e483802715ea4d6456c87272682465498788c510da2bd4188878d08324dd4150877f03b207a42fd85ff0c4a12e44e3845b13962c2e21983fd06ae1e224e3c7271186224c88c90e9195d1dfe3a083110f1a10649ba83ff149610cc21a877f004a4bf489c83d984da0f62013c90706221e3430d89c70e964654987802715da2bbc71189d9100709b418cc5431f59009e3a591950e4e4c3c462886d1186200c449935906221e349ad841926ea0a8418c81d903d217ec2ff862509721e1c21980270ece2c2c4c192fc9617186c89c820f09f9009e0f480270e4219bc343845b1397260c999431986221e3420c937507fe292c2018ed9275e10cc21a802505c643443b392fd063218ec04b87830a4a3a924e3c90718524ed45664907985a241c59849c3a7322cb2483c74b26b2241c4e3892513964cec4e14907a71e07a40ec83110f1a241c35e841926ea48645768b0b161a2c1c33986dd256a4efc22d84b9266610cc1fe82e306ae4f443c493a1115148663a59218a6b315442a98c90a433312490c8c4699c33bc49ac4af5a68233846718af519be4cee36e8e30804f07a43c684190e2e159c013844d08aa4ccc99bc43326760ff2999c78d0c364bf427c820f014a44e431d80eaa5fb151c29f80eaa5f31c7c9e452f78c3e162a65bca290ba632da47dc8fb1cf932262e78c88a56f4bec5944c898bb6287a25fc5cf19110c4695b8311097e0dfc1bc92e7a40e2ca295bc419269a4adc25f8311240d4ade18893c71651) (ReplayFast.packedGroup 6 0x5292a54c70d0e2201a403685c0a94f16d40e954a5a68e0212a51c549142709c433649d38e5a1cbc4ef89d30282284a023c04713255286396872f180a2c8c0a08a688bfb1b0c25d86070bf9527e2ef85bea85f1b74a17912ea93b0da4199506786c2419a814c72d083e40a222ac45509ad526e0938034a9331cb41e783d3049649ec89e8194a92f428c90a549585e23b02a49c6db0de1524602880b8a7bf4f7c01a53eb8a564faaa47c73f0c821e1a715c2491c553a7619d8e9ca91b1db43b78220804b00cc0158025003e10649bc548ba8be3de2a44c55d290f1d0c0c585c09d9b1cd43138ecca85b1db43b8832e8207187ca16404b8096040a840c55d2101521671a86170bba520e02c8588a9030bd420083fd026247baa3fc61f0b1d51f6049835727e951ee3b58769043d51e639787209d171c5c74554778a2a47aaa3ac0ef00e951ce376852b0f0d51c61ab8306a8df18742c8546d8cc6044c333546b8e52184c44454698a2a0a0421f8f1a9bdf068c0db81bb1bdd519e14a82fea8cb148c8aa5463852a3b4aa30cf7128bf3dd41b1545d88861434240545b8bd246d2a2cc12f0335515e1b983ee8ffb0a0c18587fc9f03382c7028f811c1107ee1158f6302f1010e0fd80430139390e1dd8e429e3b3c741fe4327864e0c7c14c5343a68608fc10f538b82564e2aa2ac521089e123aa29d05b0902514600780151cf5513e28b850b0c9d1b9e28b86e6a89b048c0cb544b96ce0f6c58f544983160752a23c15d0759429e31390a6a88b016c7ac82b8a887141429c544180b60ae2a1fd1f7006a05241d3543d882a0eaaa1dc6c728731c9c88b86fd0df64a2aa1bc15d0bda1632a1ac163218550ce29184d0a8631c7c38c85bea85f136c378542d9ce61622a15c2e309e550a62b285c0a84f1dc43344b0b8bde2c2aa12c40d1111419e33988931142419c3415239a4721a7aa11c05b1c5d42c627690b0a3a70ce48e9526599ee1b346414eeda4c249949df85510baa3bb27d1c1011f453dfe02f8f7ea8430eec7cd541f8a263fbaa0ec59b1fdd3e9e0878067049e3e9aa0dc09306a603aaa0cc50d088611fa12fc649045e097aa0bc12b23dd3f7e11c8fde932710fc2bb846492d7260c495896512d6505ca08806b00d20f6c49f83d30e3e50624b5c92b12d6264c4c1895f07b624fc8b2895108121d34305873512fa3d84363896ea83317b4034806703aa41c413e5417a82e23bca06893aa82f23d41ef8982a82b03e403a54138f523dc27a1c6c91e855046a088982a3b347644b2541192560f6c3a0893ea81f0af4349540d87be24aaa05c51505023c6a838c61f20e1478e30691e2a81307747b44e578c3e395aa03c37108120fba730c6970dd9392614d836105c1195622d90b9096e04dc2978655039d390e1dc8e609c7701b403580691c9238ec3468e42a55319c436692a8a80b01ac03494038e3a1c541e954018e9a0dc43ce4fe9807a1e3c7f453d186da1e72970d0bb1d0a44fa865d0cb00e94af62a787a18f421d1a835c5a1119d419e95d829b05c60caa4dec41720cd268e36a906a9327164c4c989a30b9226f23ccc2810f3246b28c1c0412305431e19e90c69e0f0eec7834803815e200a81ac41d2069270e36089c2a5771b049e852ab88224aaa53ed2bb14f949de95e92e0a4a31abc928513b8d8244ea8cbc417232d027e079809ea1431054850517d8e5649da248c617092117ce3a585f29e5b01847965043845a410a81ec35106d53b3e19c8ece89f701848be44f989f61db427c4f8b876e46b278dc68d1e36456a467c1a11f163aec4678013000a40f2974c72725d144563939114a7ff181c46053fd8e6a174c3a353fb88360ac41d253f98bca109a9fbc19b06fa0e9a9fac1131eb94fce14d8688a7e317ac8da53ef85623ae2772c6090aa204f42be8ee51de54fae1a890f2a7d3020c0c585e703a53976048808f1cb94f96047809509fd4f7e8e5922ea7b7060c1e9494387b6250a9e9c18b25721c7c84d53658e2e1c6409a4103820602d259bd365166d4e669cc8bf70c22301a9e4c6050c22262a9e3c08503a94efe9958b268dbf4b0c36f52d38c0a4b4a9dbc2cb05314abe9a892aea75f06240ea497f8c3e4d3c0ab897ea55f187c73992af00694eae11e8efc82db01640b65363806a07ac9b145638ac611629cac74327294e860ab826d0bd6199c10d91a30b154e66302860717e54d769ae8bd90c0e2f2a9aec6030c1a2f229a3c0910126100a934c7650449399e7338ca30c1a315a733c60b0c2231ca72fd26905fd397606780d9268d38be04a935c9c57093c1ff4e279c4e399c71783131cbd389e713830b062e38aa713ce27061e39729c8cac90c162b3a9c7c34b06a21ad29c5c245032937a66f481b1033e37ba9bac2450256064a9b5c2471df94d76224803489e71024279535388aa1342987c71f074d4be61e983cf0496065278ec71f0e3a3c72910c72b24414b8e9ac92e319314abe871814f083207ac09a821f038e4d9a71fc4bb1c7d49ee1e99257825e1c82917c743245d489e0a68034a3ef0dec1be8034a3970e048e54f8d80aa3e328f2c24d03a9472e1c18034a32b0f648fb517f8e8615941c18720a1c7187c7398035029e162a84fc2250446099477e5069815e396a828c18b079940d60aa83ac9d171c7c1e74b618e5641a25adc5d516c1))) (q (ReplayFast.packedGroup 6 0x3d148838d9e8adf1c34389872f0dbe09ec120823f07a10b0e120909a828b0b0c0a2856f072e1c3438982db05aa35841e98d8109de0eec5cb456f8e5e2c8a0a2c2c3028a1cbc0e38b2300020e5c16d8d9089df0f6c5b5414580021cbc16d89fd036205141cb8b228587000438687130e5e0b7c16d82d509de0b0c2b783cf0dbd15be08882411f490b0e0888dd71b3e34bc6c881b1058513be16a82db05be0444000819d0bce375c6cf8d2f1b220b0e07d8f79072e1e8c3d28f230fd63e2c8808dbf0612409a133c4611671051668e84b51b2104e607d80f91b5d027614082c28003171c09b87690e1a1d7c388800111da02740a285770ade15d4277813f027217543d78267143e28a42dd849b0cc5099e3d78145026e0004476809d0aee15bc2ba84ef027e04e42ea85c70ed21c343af87b3143a23fc333866323821e0c133835d1cf11ece2e387690e1a1d7c39187110b76126c6868663145a28ac363820e8f5f051409b800111da02742bb856f0aea13bc09f81390baa1ebc31b8a008f5f00044768145013a15dc277813f026e15bc2ba81391446287c3d789f30d8e1d3420483971d651ebe3af876b0e1a1c4c99b8e2b0baa171c3b48a1d11fe18ec83a413989de171c3b4870d0e261dac3af8a33120a289409c8a350ce228e43638681111a224c43691e113ee1ecca5a87af0c4a4cdc31f9059144e4f5c11147af946619c43638681111a171c386875f0e461c442dd8d0d25821eba3d9c86d146619c43af872328f60764513874b115e4b0431287afa53227ba09cc5c7144a241409c8a2e89df171c39791f109de24ec5a5813916a913be39791f10b8e176447789df02722782107c395072e4b244604145800206d40a241ffa96652d413781ce82731da48078f732046109c1ae94b527e902760da813900020274396872f11d623b42e3876903fe27748f889e1201e408c21c84371cf107fe00089cf0282051639689fa827300040a2813883cb3c443404145828a1cbc9bd41cf8ed21d7c8a280ea828b1cbc2ec813f027a293a09cc0010e5a1cbc0a28139036a27720a2c72d036a274209cc00129621cb409d9202813b1cb439789d329721764542813b167500062e38137010600040eb409b9f3e01da020c99322da01da01dc4ef08ed000609b872d0e5e52f49f492a3294e531409b85c7010652f40e794a10aee026c00080030012001c01d8041008a34a46938d131a3a129c08282d305b634b413c8d1f1a46141c10783391e36040423f8d191a6a3d143c08f470466349204dc5750aee171ca5e87110e1a529c2e08185026e4fa4a5294c50106073ca5494a1033a1cb404d8d291a4e129c696850703ca09e406a80ed020a04446898d231baa1f1c224941708ee346426c811d03fe02743d987af0f6e3d147a787c90faa215c0a28fa302721e0469a47c79a2634b43b487670e5e34ac27e84dd1a06512c0a08b3883cb01946938d010c4a094c0ce81370e1e1cb439187670e5e07dc0f2820f1a32022408e8d071a56110ca0c8eed107230fc3e38793202a051413f8d1d072a51041928eb3251a1ae48fa4d078a46455a0f2c1f71a26340c695852303ca24f2681c0f52832137482741e58ed61da438687130ebe4cdc84f409b8aee529ca6294a1010606742e380770f461e9441b87b1013612dc6e081130a3a3fec2a5941903ee13646e190b11a9a03bc04e409ba97a531431f85c701065284a5e94a70aee067403b84a70f4a1f1c3d885750e221c342e08137039e4fa439181e51a1e372c07d809b04f207dc6818d51041e35b408e814526560e542ea8c43187e48f46244d0383ee027426c84dd22aa372204dc19d0e5a1cbc082826b1aa2491c6b681ff202a027404d8d8b09b20c24a2241e58b8e020ca5094bd294e067403b87a3106e129c3d688570f4a1ec43ea87110e1a17040c2813727d25294a6281cf29521cb46c680d501da0414088826b1baa374423b84d9282e07946a98d6f03fe02720f2c5750aee1c8c39790dd0a0e14dc29c847f0baa004c9278feb247a1d2c3a68d071a0607fc0f24feb8e5e2d5c0a08aa69ba3506421e844908fe141c6e84dd5803e016c6cdc2cf05c136363d1883728321e943e381370e5a09e407581f71b3645546e8850708fe10f400984771fd6016c6c64d9b8ed21c34389876b0ebe11c4234803504fe0b246cd84ef04464cdc0fa4d9b866a20dca0c8f231b36441c15f8dd5076e0d746dd54a7a98a04dca5e85c70106529aa62c137297a4fa42e394a10e1a1cb439787110b764a8c39785770aea53142ea93bea98b3434391872f188630fc6248b31072a48f2a61c6711bf5343624a8d0ca9831c8c461874b196952f63968c052942305c2ea8c20a9731cbca5c4139828204e40a180771a52346469283972832078468e8d2b1a420a24a1154a18b8e52f432e826d0ed2408ca5054bf8d8e1b2462d54bd8ed2171c3af866304da1c34388849b0b765282a5dc6390ccd4f3636093cca9732d2c3968c9102822a4aa5bc141154552d63868711048608fc2df51458c6a4512a59d4a90ed21d7c333866d0c7239e283ad0751cf219b2a58c72d0e5e2d1450d813b151d52be547813f149d23b609b87690ed61cb4397934f11d952b60c994ab805e0b3a0e7c70d0e2206242df8243039d449e09b87690ed61cb4397934f224e269aa52c7130ed6) (q (ReplayFast.packedGroup 6 0x382c080803d00ea1e8c41b8f231e22381c19c8281251a0afc70d83af0a56149470c8e13220a506411c82350b2637fc8628e009e23382c080803d00ea1e8c41b85030f4e386c29585251c32384c04694190b2616842cb8dff1c2e071ca56938b078e380470682331e213e9e0cd8dfe9b97144c7d38e188027372c70381ab002620f44208ebb0f5a05f40bf800501763dc48d7c2d71bbd004e6e58e0703560b5c6ef80f91ef21e8c3e5817d02fe004c064847e9b9706ac19c83bb050237f48d787f50ff23aec4208dcb02f94f5e16b8e06a2af1a5c1748e08a287455c257843f1c1d3c3e16f8e0a8217164c9eb8f0f1bfe08fc0854f0f8b364f22085c10b038a4e2c0cc91431c020ebc1a8835d06ae0d6c2598e0b1c1a38247038e1502020a1478753d78a5638642cb93c9896a385a9dec0fb00e911562918454a6f7061c1e84df7811637da983d0c7260b12cc70a50c7a5fe202486352ff8d1a14547a28f5309024b2600a915aa51b04041a394769f4f14342838e131c2a02547d352479e0e37fa901c0791bbd3e4e6ff81a91f2545b61138253045608a46ff8e010256505c77e841923251e9e705833d020251dc70386ef05a6381401e87a700e9455e16b82dd1c0e502c70251458d1a10fc28a848687e70fcc20f8ed2a24f142c07d86ef201201e25eec74917b9434e1d28eeb00ae05a278dc9f9163e0f7c6014df39e3637cc55650a58aba527a842c5d90bb6326a728c5e71ca141d661f8e39985e17546054df39e36102c58c45ad8b5a16cc1484deb9bd637cc0d38e389bd706f46f546958ce21a526e4c4171b91413e2ea8b270baa05045365015982629dc0a08b309ff72b2456785d515b13e962dc87209f3f472c84d4f758312074a7acc7430b7d3c6e207840915792f763a5874d17b938de31084f689bf3c6c71b84df1c293c6e27184db1c253c4619d8f7e9e1303ec7848dd69e0b46c46794eed8b92304a76ac22b0b3605fa29dc5070a753b0610a8e849d23016c23b4e8580a205ba01dc0550e5a00ea714c70d0ebe1e0a70ec05902dd00ee224803a9baf136ca214dd58e5a007c7ac4d698b36165c6b44dd18f7a13ec6e5c01308fd3726760824707f9370e13486649b1b09a43334d818536465a6b7c6c31da9252e2a9894a9adb058c6b6490f921e247a6b6c41d0c3e4d3a4d5c155269d266e30690d2932b26542e585d5135526564ca85cf1335358606c80cf04f1195e29986569aa7153c2e5857c9a1b154409e857c921f243c4bd896912b6254c4abc2e512ad246e0478093123526ce4b4890f123e27cc4d9895305ca25ea4d9c9f312b6255e04a808f0126024404c8e291c3a12ec0ee89569207240c2ec899e932f24042ec899c931b186c7dd49558e961d344aa498b932e2634301898a932f181c30689b2931f23e41ef892e9247263c4918ac693134f244cb86071311341e04780931f11340e22d933099a712ec36193bd0bf131be38d86b898cb023c04987610eca0cc2488c72712212c5636b8e909543154c2fd4a97812602441bf8ec0950b1dbc9a74a6381260244530c43125d528ae7a28480943f024c04884170801287640c940693e7024c048841521490e260198031071127be158903493bf1b0c3a4872b0aa612ec9ee88a50d3d274e0a581850bc2074a4e8c7490d8618544444993a60e44ea49dca8f0c162a8a482c90517b2183c53049058c12180c53148ffa5fe4c12477cc6518de334a476c2f5082e465c475c331020e02ca457ca9715421824669483988360ac419541458826183c4444143828620e44578397072a051400081370e5a1f5460c8c050106075c60f85ef2876182c60b48af828a050c09b87d5184120e63978b230286051409b87d58bce425a0d8c18b03611ece0c490848adf118489d42678d8e1bca0d8c5e703a105160a1800104ce06c40d7814484cf099c000872d0faa1ecc1ca83970add1ece39789da8af3192c117826284cf1cbc2bc826713c515e60a181b1035e00040a2cd7d096a346a0a1c1430f66050c0a282678e5a282c09f8c12828b050c62482670bce00040a2814304ce1ecc1cb91270e26375c6d994b5295236443778ddd107215e48468dbf16f20edc1698d9e90731cb41358c13028229da3d9c72f166115e61ae8ea901d614a43d9426782861cbc5a5872d192204fca5c8a2504da32f43058397072a330c66686c7199243ac44994c0833f099c5a241438286067c0a28001026e1cbc5918b290bce375c6d9808327d22cbc58786ef0e6e1d1c46588d1111e227c595867121d61a4c14d857585760b820a1c19f026e0f6c0a18c1f27d22dda0a1c3db033e04dc0a18c1927d22dc20a1c3db033e04dc3968143180a4fa45b4414380020e541cb943b0d8e067c0a1860b0af21a2444988d1227e15d42f385ef182d15d66eb8dc5092a12bc6e690dd1a5d067e000872d0faa067c1ca839707be15be50489fb287618144ff419f828a1cbc00088390dbe0ebc47687690e1a1c4c3af872d13b624ac5978b21033e06c409e8a470ade178c0ff826f0cc6359c1668575079d15be3b3872f0ade2c9c0858d2f1a5a14cc2559373163d20e639789fd07be2c8a3eaca030e5e0f7c59447c98d8e3d823e3c4cb0d651ede7ba90c68f671c343888f048f5f3a14875457580d236cc6eb872f1d5216d46ee8dcd0dde431c58a8809078e) (ReplayFast.packedGroup 6 0x385c46e8e0301fe233c2d08e19049e09247068e0102360d141df80891e5a0684a5e48cf9e4a385446e8e030a0e03fc4678ddf1daa4f2246ecf251c2a141c4048e07002e08f412182411bbe380470c8e0d01f6168446e4ed59e4a385428388091c0e166c76a8e03002e08f41208ddf1c02383407d88dc9dab3c9470a822701fe19340d28f63034a20247038ed5230a53fa792cf250966377a792cf251c1a093c70c9501049637fc123811b0482380c07b84a70936383c708803f23a2461a792c8091c0e089c1a28f251bfe0914126823f1c023864701808901ee45dca8287e529cd54164048e0700c6089c42185131f2d539e13186490962385a8bbd4e71e4b53ac4048e07077e0d1411391771e4a380c07b8fb4a2ef1f4478688091c0e0efc1139177235a03e470282db1c155406120824b1c0606846ff54eda9da20247038063044e3c9c0448e01048a091ca805503852a0c1aa80cf931c1953fe1df8e0c90132024a7f8e03002e08fca748ddea9ff46bc0db8809a9ae2024a7ec0fd01f23e0e70180171bbd20267c188091e9e53fa7c1d4fd05a638147388e09066e3e0a8c2c2270496091c1278dff0236461470c54ffa35e0b541698e0b1c0a03e47bc54fd85a63814a7e94d69e4b08fc11e8dff1e4a3802a7ec2d71bbe00f41d7822701f23dc43d188230f965394a7d8e0ca9cb090412582471c0653946ff54fb81f20ceca45842906120c2c70483e51d0d53e675d87a900f153de1698e04a9eb069c6ef54f38a123dfaa78c23f0376380aa77c597283e18c441ec87b107953b670b81a9037208fc70154eb836e380c11f94e9834e37faa73cdff047e06dc70154e59e723802a71c829085d538612981731c1a07341dc89e4a9bf1684a6ec7811c31536e294848ea9b3092c0cd457982223eba080c35b0a5e0b5c16a82d31bbe382c7168e05007a535470893bd0f461ea43d58f57104620dc3e587e91016004c07381010a56380c70c81b70af1004e6ef8e2d1c160d6c376869705d2382473891c5075e384ca0c80131bfe0f1c706833b08560d8c1f283091d0d004e2c98e0b1bbe01ac0d380130b423c9470b8e191c020924a0d86430cb6045aa6ac03d0a5e1254a6a8e0f0d2e4ef43d18f57105a0ba470491c51c26137c28284410985535e16a8e0aa9ab0d6c29486eca287110c2405037877237fa009c59b0025042e2508e10802f128c70880171c1a3c3c9eb82d71c0e450c70d82dd1c0a12cc25783b71bfa385470787f90a0e10fc420810b08fd005e16b824105be0b747038e050502005c70583391bfa1fe442091431c360d746e5810b1fde12bc707421d893238520e2c4a11c2d005e70283af1c0e018c1dd8dff206e08740e28e010232066425784a3096602242c98e0f1c2238540248507087e408400b54d3846e01841df90bd1e8e3d347a98011058d42f6005800d217953461ac90c71c0d533e19a834d069e381c7068285077e453616387cf22995336115822d299737fc1e38e0ca4af04b492b48e780be239c4218dff045208b47008e0d078e4312a64c1151c2a141428385091c26384470c94c78b6a51527d5c19d0342064c6ff4f67866e0c2c7d58f66a98b0b5416b94c18f4e377a7d3c5930b423e9aa5ec4b51bbd52e63e58e71075e0f1c6ff81a702fd52ce2da8e18a9633ed470354ad8d2e0c1aa54c0951c2612cc70a9417894614ec708504180ce0434075442d875e0f94218842d1c193e46a0b9041083207d2252ce19094a165c70b81c71c0608bc79181c9075e067402f80ed1f2238341e38e0700f21ea43f494a91086003415f54a9845e03b406b80d301a21fcca548e149f2308bc41181c903060ebc0ce805f01da034ca56949f1c16045470a864b04c63e443f354ad8112030c0018e01085201c41f294a183ee07b2252ce190316072441b94a11c0601bc0eb819d01da11fc004843f1ee2383c3d487e9295a129470a54ad845e0674a54c64b04c5528686f8271038e385c3238597182d527e116833b10853b3e04583411e8d127637682d30d2e3e020e4c18700d206741d785030392377c24e94a1293e384428685151d9e384c70d8e07012a0d6c075549f8316527ca53c49b1c2912760c5849d293e385224ec5030316061c24c8e110a26196470c41c9839212727cbc49b1c211fce19c833f1c163e5c704449d838a529c70a87f31c1a127470885151b960d7470d54a78316527aa50c18b2942529603f81d6a943437ca4fc5071fa3141470894551c251fce3f9810f03ad1fce3f981d69d9f02fc06585030a1a14547098e1b012a03ac1ab8e09050a3f4415f47f39c06060c0c38069033a0ebc0648503093a384428685130a2a384c70c8e1b012a03ac1ad835706a2381c7048e0b050a3b3c3f981f723de3802864c44d219151ee0358d391ef23dc47028037050e00fc01a844d1c1d3c460ce81bd1eda385a29dc0ff00ca141404682df1c164f5c78888551e8e08b4117822b0452383470c8dff1c0204aca21853b1c2e07247b654438dde3fc2882c3c71c0d3c4628280ff00ca02349eb8f111c3208bc325884310a64412788c50508863d1424094190b263c44116822b045238346ff8e01218a0f1c70394418d1a3fc63c08e1a9e234f5c032808d0a0a03fc4218853096a03fc2828e171e223fc29ebc33927ad441628385371e2312bc872410180ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3470894550936384c24a8e150bea46a47074429817a1b9c34b84288fe7046c70380630256380404480bd04661f747a38f450f823c3401890131c221a341db82c79fca0b1a3eec12d0256145c28a85111c3238447098ec728a910a60958e010846046c703812d005e11f470483b7085111f6183915f060110a68a487f5104e3ef208dd4ab078e0f2c01180290022046c07680ff01d6385428f851d0f15046e08d8e1100ca04ac70094ab078e3834119812d025e34e41e58721075e022405e87dd1c3611f470a85070f8220a411980bd005e3ef42148e0907ca1ab4a38447d82563804a5583af078e383408d8e110fba386c03282330306063c04480bd004600a400893f50a3e380c075810f1bbe06dc50289fd08fa3c023eec0650466022405e85150f8220a411980bd085d046ea5583c70796063c01894db091e149c3c540c3898e0f94a5640bd866a00bc06182cf075e030c06380bd02320b54705833b1c1a0f1c6ff91af034e046a3ecc031005e47b43558383245e536a325c3f91c0113162188e0c818b457c768840481870cd470383471c36030c3768e07068a38341a38e1b29ba381c19f8e09068e386c3578e130d2e0d1470680c507f238041f283391c1600440148335018641046ef802321ee380c3f98e15019604642fa914f0fb21f747a78849098e1314004844321ca384424988cf1c2d031670383391c1600440148335018641046ef83451c1a008c87b8e030fe6385419f8e09068e386c06580bd006200bc69c83070d5a10ec1c1922f0f0252a470c812f29b637fc8358e108187381c1a38e1b0a4a384c2948e11088614ac70c80230fe6385419f8e090672382c1a28e0d0196031c06280c3066a046401786e906020c1c18d83e507f2381470082810bea453c3ec87dd0f2a20ac01e862f1bbe192c76a47f3868e386c008851f0fe552a63be86ad0e41528629292338d56135a8e8c6470a1203fc42b91050a6d23966ef86470a1203fc24a88e51c1d470e8e28e08a30f191c07f81bd1ede1eb442b8f390c8e142407f88e59ede1eb442b910511c9453602f86470a1203fc421885311ca3ce4882c4d90b8540fe0ce81949f070d1c2d0868d22993d760308063220a37fa79dc50b0a2a144470a8e111c26025446a40059c0603b40d0822b075e004479d8829085a001408dd4f902f100160d0822b0232001408d94a100e10d2628583491e8d3d2e7048e0d0f463c8c7ff4a2b8c9608bc7088507096a53bc70b410d9c1e384421f850700ca025407f80110a463d2c70d8f5d1c063e0c033810d20823e54798834f1c0e3824706868d045a28ac7674f83812a148c7a58e1b1eba380c7088e0f1bbe3e0c817c68d0f713e0e28380ff036e40fa7aece110a0e03fc00880170222377c7ca8e070d1a0d1c3c84f4b8a463844707801106a241046ef8f4b1c0604442bc8f9509f637fc8e18e069e97004429183512082377c01f850701fe47143c08e091c1a022c11683411efd3ce607f852f1c26137c28285369e4b0d447ae48cf81ee06e47b848098ff23c8c42087a30902002403b47d3838e3d2a27dc4fb0f730b5470344fb89f6377c28380ff00ca00443468e1b0a560d4437687810d2e38343dc8f3101d6382404882850bee38023dcc34500d237fc11b8fb489f7004400b8e03295214ec70985231f2a410470383510d1a386a15ec4fb08fd042e786914880233c9470a80ff119e38444048e070022142470c824d049e09241218dff1c1a380470183bf0216377c0d08f3903f73aec3d49176838b3dbc707410b919e38440e288091c0e3c9470a80110a1238641278e0d049a37fc1df82431c06092408d80ff0c9a06940fd40119e4a38541138f831c060044706824b048e093c6ff811b1c32068c0858e170b3205ec3e9882b21f9042e3dc8ddf119e042a008cf251c2a03fc15e87b91bbe40bc7c18e03119e38444048e0700c6089c1a280cd0fd200446ff824d1c32192c13184a129e2385a008c8091c0e018c7928e1501fe40bc11383451e8e3d4c4678e11077e0b1c00884a11e5a46160d28e16a05f3c9470a80ff119e38444048e070112030c7008245048e09246ff8e0d1c32534c2cc81c48f733e0c7018f251c2a03fc4048e070f720224001800b1c0209141238dff1c1a06848e8902e9f0b01e43d187cb1fc51ee67c18e031e4a385407f88cf1c22202470391851c36125470787b9068a0cfc7068e09049e54048e28e191ede137c3258f848f733c9470a80ff057a202470382270f7146167928e1501fe233c70888091c0e018c11394eb068e3d1c7a791779ede3d8a7c1cf251c2a03fc4048e07044e005c11f82411bbe37fc9198e0c81ff03ec07f8f829dab005c70142bd919e384415e88dd8946377a15ec8dd1012381c1a282bd1c1a5404a7c94e491bb233c70888dd1daa3d8e24a8e0e9dab00fca7648dd919e127c70848cf9e4a38544048e07044e141c4678dff04960914126823f1c1a380470c8e03068a022407f88dd1bbe3b542cb8e170956383c01f8f7e9dab202470388cf1bfe092c7068345044e091470080891e4a385411f8e0301fe093470c80630a0e033443d86318c9618c246ecf251c2a141c4678dff048a380404482271012381c031823f1c0603fc1258e0d068a033443d824d1c3212d470b859721f9233e7928e150a0e202470382271daa) (ReplayFast.packedGroup 6 0x4be75d8003282504b62828e1b1c261f64376412b818640da08dcf351faa0602061c0bd023200c469c812b025a04bc70080890186046c0cc8e1b06a20d741ab835b1c1638347048e0729fa0fa403181e31c2220ac70c883d1c26453c2878f2083c7030c0cc8e1b06b6381c1ae8e0d06ae38247ff80c30332386c1ad8e0700c604ac700835d1c1a0d5c70483e9050a0d4470594fd023603a404480bd00621fc47a98f2f1e8e0bac286869703cd06660f187f101860664705834d1c0e0d3c706834b1c120f0470883b711b10f0606181991c160d347038063023604ac7008089017a078c3ee87bb077b03fca5341e38256380406181991c160d3c706834b1c120fa41a68e07050a03a405e80311e5e0bac34b869d03cd06660cc8e070256380406183591c1a0d4c70483e929fa1ff4a7b4199a9fa078c70c85170332377c9838275894638420ccc11b00c604ac7008089017a3d1c7a287c11e1a004413a8e110d1a456c73a8015000e0ebc2438f270b2606740cc4275823604ac7008089017a3dfc01f8f6283c7078c28585150dcd078e03194fd0236030c0958e01011202f401887c11e1a078c706811b0256380404480c301d200c413a8e110d1a46920f1c0e906aa3824142915b04ea384208dc0c301d203540958e01017a00c40118029017608d411482331c32380c7068ea9002e0d6470d8ddf1c0e09d4a3b8e10818704ac70080310186046c70881e3046a386413ac5b5091d078e08d8e1104ea384c0958e01011204b405e94550b563b1c24a849b0946385c70c8e0f1c2a45346ef411b83c6386c01480230022030c07580ed0236381c0958e01017a1a3428a83bc84eb078c70d80290046004406180eb01da046c703812b1c0202f428882751c221a341dec3bd1c0608a4a2943bd81da0b9e00b94771bbd09d60618031091e078c70d85110052008c00880c301d603b408d8e0700c604ac7008089025a02f42c98ec71c3208d42fa80cd10f618ca0f3c4d71c25078e01480230022030c07580ed03ce383408d8e0700c604ac7008089025e04b405e8119006200bc69c877d0f021c8470c82352466384c28785f5019a1f043e187db10f63c34424914f0c660f942c981e3060e38247ed8f9a83c71a5c26394db08863842061c11b1c0e0b9c0618e090a06018c0958e01011202f40f18e110a4e14842948e191c26386c11a85f50d3a1f0c424827483c7046c70382e701863824142850300c604ac7008089017a046469b8d3b077a386c29585251c32384c11a85f5088603347a387c31cf61f6c7a288490d161a3c8a781e32832131c26083e707d6167434d8f98877b0a14281812b1c0202f48ad868d0ff237dc4208235077a386422185231c250b9e08d8e070256380400880ff0852385470d851b0a3a14647088e191c261a342fa82e71bbe03e407b8e0b1c061f4c70b8597196606142a0902a85cf03fc98240c38a06046c703812b1c0202f4061823504523864701852b0a4e005c70d8e1123d6377a061c5030236381c031812b1c02022405e80cd0f823d1c3e187db1e1a3d1442480c31c360b9c2908e110d1a4b241dec50309010b9e0958e01011202f4281811b1c0e018c06687db0f8621240618e1b1e8e3d1408c802f1c260ef418383e5229e0b9a1dece131c36140c04480bd00c61f0c4248f471e8a1a5c13a85f505cf38642938e110d1a450a13ac503098e110c2208f631c21030e2818119005e14a429585251c22386470985f5229e110c06141e78236381c031812b1c02022409680bd023200bc211823304ea10a43fa87db03ce140c294852b0a4a1f0c7088e191c2621242fa914f08860fa431784c683cf09d4214812b1c02046c703812f025a00c43f9887d03ce384c4238eaa83cf00c413a887d085204ac7008089017a08cc08d8e0700c604b409787f30f8220043fa88270fb6108c08c802f1a6e34e429f847d1c121dec14283e91e3e3ef417387210bee079c20983c1077a19bc36285f28a7f018c69c86970ef61c84356853e90fb09d4214812b1c02022405e82330236381c0318031025a04bc3f987c310921fd43ed8423023200bc69c8e1910fa384c2fa914f07d2382423e86ad0d2e1c8426384431c2216e4a6d487d9c02135c423c0630d2e1abc29fc53f1c111fce69c87f31c32144c2878e111c2620f6a6d94a11f491fce69c87f3105716d4a6d47f584ea10a40958e010466046c7038063011202f406687bf1c321fd428385051c22531c70947f5825a04bc13a812b1c0208cc04480bd0236381c0318429019a140c3df8e191a72529c3f9ce110a1a384c37686ab8d561dec39047bf8a12144c373d4a71c2110a60118029002203b407f80eb0a3e385213ac12b1c0208cc211811b1c0e04b405e8119004600a401780111c3610a407680ff01d6385428d851d0a32384470c8e130d1a17d43df85971c2e09d445588470dce2384317c69708fa382213ac0ff1c2a147470c85191c2617d405f87db10f6078c31781f70c8a096c13a8e028f7f442441e88de8853386c0958e010466046c7038063011202f43ee87c1019a3d1c786887b1e8a10a42c987f31c221a3424380150f7d1fce2c9812b1c0208cc0118029002216d42d58e191c2e237c87e85f51c2a384c7c785c2885304ac7008089017a08cc08d8e0700c61f743e188490f8221f43f98e190852)) (q (ReplayFast.packedGroup 6 0xfae08d8e11018637fc2cd8e17021e381c03080bd077e0b1c70d83e91e8e3d3c7a983e7833252f2163c10f1c0e046c70880c31bfe018405e868d07ce3d1c7a28f53058d0f9e08d8e11021e381c3468974821f04ac70c810f06a6382404580bd069a382ca7e80c31bfe01841ac8e0d046e210c3f287c1105203a408c801107ce380c0d182370b26190c322826302ea10ba1f3c10f018637fc074812b1c32046c70883e70b26166c70b865b1d3d0f9e00b8ddf021e0d3470594fd018637fc1ac8e0d046e0d4c704808b01aa04ac70c80bd023200443de81fb833a07ec0d443c1846e1e0470641e3834e01e2087c10f023638440f194c51c35078e061812b1c3203347008131005e0b3c3c081e283cf148c74f410f825638640f0811b1c22030c6ff80230052004470a90470a3a380c075822b021e377c0d081e70b26166c32c8e1683cf046c70880bd00e507860118029002203b407f80eb0a3a3852095c12b03ce0ebc01781e11c0e0ef61ac82ce83cf0784703812b06b2030c6ff8239023638442d080cd1c0204cc09880bd023200bc69c83bd1e9a022c0468e091c260fe490282cf0d620f24390412b83c2381c1de8e0d0236384408c80c31bfe04ac7ef8f3503c2381c11c80cd1c0204c4030802f1d9e38241a982cf03c71d041e841e183ce0784705811b1c220f9c70d868d03c6030c6ff82390b4202f408c83c1217a3d320f1c11b1c22030c6ff811906960d3c7048e0d077e078c7ef43e783c2382c0618dff0472046c70885a1019a380405e811900220d4421483e90f7a3d341f3819d075e0efc7018e0d022210ec0f5827287d300c4045808d1c12469c70943e783c2382c1a88429018637fc11c811b1c22168405e8119034507860618dff0472046c70885a1017a0464a7e81e11bbe005c70183e91c360f9c0d1c1a30f790f9e017808b011a382470983e70d5e51c21f4d4fd018637fc11c811b1c22168405e868d02f50f9e0668e01023638440618dff02320f941fc8e0d077e3f7c412904483c353f40618dff017a08e47da417ba0b6514424340cd83c205ec70d80cd1c0e030c6ff8231017a00a4008835108520f9c8208fb51bbd0f9e0bd8e1b018637fc11880890236384403080bd0a06149429587c31c26386442084430b4211fa0f0c0c31bfe033470383bb1c1607840668e07023638440618dff004600a400883e71c1a0fa428185071b9603ac86f8ddf118e380a1f4ce0b07ce3834a7e817b1c36030c6ff82310112046c70880bd0232537c7a643e783c253f40668e07018637fc118808900c202f41f394e30f810f9e08d8e11018637fc01180290022140c28380eb1c2a043c86f8ddf2302380a0f0d4fd02f6386c0668e07018637fc08d8e11006203a41ae83571c1a38241df81e10a1a384c37584d682f7033470380c31bfe08c408d8e11017a1a3428a83e907d6382ca7e83e7077e05ec70643eb87d203a408d8e11019a381c34680c31bfe00441a5834f1c12383414294cf077e3e0c2c9859b07ce386470b80ff0cb238521f4c11b1c220334703868d018637fc1f483bb07810fa60618dff019a381c1dd83e78236384428a80c31bfe08c405e808900c21f0c42087c11e1a0334703868d058d0f0608d8e11018637fc08c80230052004407680ff01d6385428e85191c323af470940cd819a0ef6a7e94d6819b0ef40618dff019a0d4c1ac834d1c12383470583b903c103361e08e1b0112030c6ff8231017a01841de80cd1d76046c7088119005e004416783af298a3d347ef8e150b26166c70c8e170a3a19621e0c089018637fc11880bd00c207641de80cd1d764d9408d8e11023200bc1ad82cf075e0e0c7ef8e190f020f421dec11b1c22030c6ff8023005200bc00885030a2a141c70d8e1506b64fd416780eb021e00146ef41fb8cb609ea0f0c11b1c22030c6ff80890462046405e8f4d0b36385c2d08e191e5a067403087bb0fae07841f481f720863ddc70141e781860eec6ff417b869e0d547058e0929fa37da097c0c31bfe008c0148011025d046e08d94a6825f3fdc08a8e0d1f2a0efc703411b8062046c24780c31bfe008c014852f01fe04bc70c85a70946377c0d4817b019208ac11b8e031c1a43dc70584951c1e3dbc3d68857288614e426c85c309bd071601f80ff1e1214e48828e1282f700c408d848f025e38642d380c30946377c0d480ff0b2637fc08c81fb02f504be07f80c31bfe08e428488dd0062046c2478593018637fc05e8119038a05ec09787bc838b030ca74411b82360ebc0618dff005e03a416783bb1c0d046e0618dff017a046408d85030a4e148428d8e191c26385411c808d01fe3d342cc817d893e385a08dc0c302fa3aec3d484a31bbe0714703811b1c16079c096d4fd22ed046e01480111a72046c1a688d51e7604b470a41c58946377c0be8ebb0f521f4478680bd05d6071470580bf02350716061849f092a06a40e24199833201d2175d4150333001c15f417d818637fc0cc82390456386470180171bbe0bac0618dff0232164c2d381a902f90bae018848e8333030c6ff811902f20664a7a41e7893e06a20ccc01709424614701411b818637fc03080bd023200c40cc834f0696383470482370116046c1de8f4683c71f3c8a44199818637fc05e8119004600a400880eb208203b40888ddf1c06068411581791e5a) (q (ReplayFast.packedGroup 6 0xcc441b8f31238a01a47098dff0b4250621f3c2d5034a381a1e0cfab1c050ba611782391c0637fc32f8f9c85af191c80493bc8553149c13ace19092a383c24f8e17001e461c6ef41ed850200f49de82a90fda1eaa0d2c0051c361a347cb409d813a00f47954199a96637fa086c035088e113c7078dd71c25005e17481ec801f09d40868e0b27ae0b5c6ff84b31c2a005c70180ff2792141c11581a50b3606640078dd0833306940cc410d895e383c2598e15002e380c2518e11145614ec70c810d1c250b5e16b9304869353f413142d78692005c7018061002234e416b822f045a08a470c8e0d1c0216d42db8e110a76384c291916d09a23bf41fb914a85af0d2416b8e0b095e0f9c1e08e190b6a04321f3c0171c06505c70943c1894612bc70780171456380a1a4c0171c06128c2598e111c2a14ec709834905ae3c3a1a4ce03002208bc1148e191c02148c7c8864285af09d425a80171c0614ec709850700ca4f5c07f8e170c9a06ec16b82631c0e1f9c3f292ff1086386c04591c2857b07b470041998456166c15e417f9c22381c19c806501fe140c0308011218e386c292852b1c263864046844302fe1f044218f471e1a1e8c7a2847f1f4e165c1d783e71c2d05fe0308011045e08e47018dff002e046c6ef9419107e210478687ad00f206640ce82c6825f08e411d94ca825b0b5424f852700be34e4705812f091e164c2da85ad1bfe06a409687a30f5a3d3c3e5885706920b3c1d7817f019208dc7069443038a3d8a1a4c0ff06b20d4c1ad8e0d1c12386c11b808b069104be2238e0f007e113c709852701fe01d478486ef1c360d6c09742e987ca411213fd02d1c3101be13f8f671c11004e1698e0507821e8c41b82d31c0a0f043d5880b0f461f2c4118f57000a01bc06b80cf07d60ba400943eb85a638141e087a31eae506470982d507d3381406b80d51c161bb48e29156878300f41b2c0ed00e90ba61ad85c700d6018400885930b36165c6ff8e19032a14ac87981d685cf0ce4a7e806100223d3c7a9807905d606740d482c7875e064a0f0ce0f007e510c7848e1303471eb442b85c7067253f4a2a84951c1e474470c85b51bfe04cc70694431e0e03240e241339bfe08dc7c9412f8f5a215c3d1882d0a0a125470790e508823e8c2618e611c3504ae01e833d29fa51dc03a8e070f4601ac7ab8011067a0ba4a3b8e092836381a066c41311d100160958e0b29fa147c00884b3093612c42538ddf1c22385c70781bd00f210fc0d187a31eae20dc7918005022604bc70380cd1c12024ca3e8faf026637fc064941c819b044c28f806100223e6ca1083af1bfe066c7d78593019a11fa097c01100d6506c16986ed1c12381434b82e8800b12cc6ef812b0a3e07847038005025d078625884b303ae380c0958e0b1bbe53f470b81bd00f21e8c79188370346129c707849b1c2210fc2978061002207846ff8069032606541d785931f3611fc70480c9019a0ebc19c81b729fa1b6c69b8d3b058e383c01f91a100e21ea43d587e9102e202c13183e106c60d9430784110d9623a2163c339036e53f41d78f131c0a0a2402f806100b638bc01a8e13088e0234708850d1e061f041848829085a0bfa0f0c3bb118d00167058e03036e0354a7e82d30dda381434b8f791f021e8c7388823075e533400294fb2995068ea7e835d06ae0d6c7068e091c0e0edc7cd8f230f4612cc6ef8181837a01e2099c06700d2491c6ef412f9c1653f4008806b06b6506c24e412b896204ac03380691bbe074c0d488f48257147c70b90390d2e0d4408a8011017a3cc40488e091c0212cc25382d51bbe383c70381bd007e3cf403b8e0d1f6e1e8a08dc0610022164c2cb8195038e385a087c05f1ce246647048e0501160d0401e8f2681973d5c08780cb1c11043e28894d7051e0d64046806106c253f41698e71078e3d746ff88430462380487c83f9217e0fcc183810b8daa0cca065c69d29ae0ba4a7b40bf8886144441b84810d1a381ca0c859300ca023481782d31c161e9c70294fd1c2a210c4738e03106e08ec70c94190b263a8205ec1151e4902ee6ef80bf0192032c05e80cd002202ec1a88fa8819b0254709850d1f2d02f603594b08177380c6ef8e0b0176140c00880eb0f02001405e40c38fce3d3c46740bd9bbe0684a7040bb86b60d7470391811c19018669c8031023638440668e01026204cc03085030a2a144c2868e1b1c32384c35584d680c302ec0958e190216386c1f481e1058e030c6ff80bd02320184701822b0345018608d8e110216386c0958e19002e377c0618dff017a018416380bb03c20fa41e08fe0821702ec0958e19023638440878e070d1a078416380c31bfe02f40bd822b05ce380a05dc2c7021e381c08d8e11018637fc05e80bb07d6386c34694d31c1a0d3c1aa8e0b1c1253443f78e150ff2210488491451c2613ac70740bb81d20b1c0878e070256386408d8e11018637fc08c80bb01fe53f470a8e0b025e0d441a581811c3638243e8868d02150fae163810f1c0e030c6ff80bd02320d741ab8e0d1c1208dc1df8fa0858f04ac70c811b1c22030c6ff80110b26166c70b82c701fe078470a80e90cb10b1e08d8e11018637fc0878e070256386405e82c7045608dc7018e0d002e1e046ef94771c350b1e0618dff021e381c1dd83eb1c1a04ac70c82c71fe1) (ReplayFast.packedGroup 6 0xde0bf800f1bbe00440908dff047208ac70c8e0303f6032c70880371c0e05fc0908dff046e3834008806d21a238240d287a31e465082090c1990256385409080cb1c2201b404e80371c0e0ce40078ddf00c200440cd8195075e06740d287a31e463e6c15f82c51c12001c04994551fae03ac7098e0f06ae0ba470d41a5801e377c04e94fd00f106060c08e1683330664706817f025638540658e11001e377c04e80371c0e53f40d28dff047238642d38e17035201e424a81e0834b04ac70a81210196384401b8e07013a53f40078ddf0b5616d470b8e19037a191c47282e71c26215429b849521c906660bf80cb1c2208dc11d819882ff04ac70a812101963844036809d006e381c19c800f1bbe53f4008817f1c120694707803f02fa3dfc3d1808d001a3c8c70982bf0a4243441db8e0c834b032c24a8e1082ff048404e80371c0e0ce40078ddf29fa017c0458f47001e377c04e80371c0e04ac70a8f4f02fa383c0658e1109260b9a0bec03f277904ce1158e028257032c7cb412181963844a53817d1c32027401b8e07067253f40078ddf024204ac0998e0d01963844036850b0a0a386c70980951d5105f604e80371c0e0ce4a7e800f1bbe048409581331c1a032c708806d0022142428b850f1c2a386c709835d1e6d04ae0658e1102563864284821c8257032c70885a7043a032c7e84121819638440308011025604840ca412b8196384403080110392066c090c5b50f7e386208dc1c7032903fe34680048197032c70a809d006e381c19c800f1bbe53f4a3b8005800a386a065c479013a00dc7038339001e377ca7e8011251a05fc2838e1b01963824049835701d601a46ff80ff023602348e28e128237017c4218f471efe3f843d18f53000e01e40ba82be81ff08dc08d8e0c819700dc703800f1bbe02749468e1b08f205fc0658e0d06ba03fc08d8dff20220244700823529b9046e11c94dc81ff00dc70382850116141c0078ddf013a0ce4a7e805f00c200444218f471fc21e8c7a9859300f20afc0ce817501fd032e01b8e07050a022c283800f1bbe027419c94fd00be018400880cb10863d1c7f087a31ea6164c03c82bf033a0efc07fc1951bfd032e283800f1bbe027401b8e07067253f40308011046e37fc06582bf0ff23c8c3d1941500f200240ce81950b264082065c037076e381a05fc00f0236377a01bc0cb06b6386c04e80bf1c2a1bbc28583531c12022c1ac8e0d066a036c03594fd001e377c07f8e05050e04847088037021b04b470c4037801e377c02f8061047653cc421803710a60432090c361001e530208dc7b7277902fe065809d06a6382404583591c1a0d6c70d833529fa003c6ef849b094e38447078515087e00fc03a8f7f0f4608ec1168837017e3864701847f1c2619742c981e681ff00f4185945f00e9032e035801101fe385479b8e130236032c708411b81fe529a065c0ff1c2a01ac04e800f1bbe00440658e190a3a506c70480051c361a7409594f68197143404680ff1c2a0274a7e800f1bbe001470d833d01963dfc080c03d29ed032e0078ddf00c20044097823b047238346ff80cb03261e8c1ea40ff81fe384404e8361001e377c3d381011c3503fe04e94fd001e377c169812d1c0a386401e850901fe386c37782d702f903fe04e800f1bbe0b4ca6a8e04813b03fc70a8e0b04ea027207fce0b093602763dc8e11013a129c707843f000a386ca0580e385b6381204ec0e30022385407f811b1c12024c7ca809d1c0d046e08d8e131c2238543dc8121001e377c79f883f1e1a1fba08dce111c2a141c0078ddf01fe038c0908011012a3e54703809d0236382204ec121001e377c008834b1e620dac034831b1bfe38141dd809c82370cfc3c840e39c22048407480e301ba003c6ef801105b60b547028e07007a069470d915d0ff23c8c42087a32342380c9de8e151f52146470c8e1311ae442408d8dfe834b003c6ef803d00c20044002852b1c2a386407f90dd1f4e0ebc04e4121801e377c03080111a6e34ec16a8e0705b6381401e81a505523844346868f0d16386c002903d1c2a0c2407f850709f607b49de8e190f461e9441b8f23105a1fac7c591011c1a0e3c1f385251c26023422194191fd216742d08fa70f8a1c2c1d788a102423e6c1f543e78d1a386c1a880111a721bb43bc86970daa3edc3b9831d1c110aa6a538275855209d2174c52f09be3c2422093bd0dba1e8c41684c284eb01b40078ddf05b6381401e82d51c0e0a0403080111e62382419f93bd0f463c8c15f9421075e37fc0cd85b504e906963b8876d001e377c16d8e05007a0b547038d371a760f9c0748503034a385407f836b06120cc417182e91c221a34347868b09f6386c9de81ed1c3214943d187a51c2620dc41687eb011a110ca0c91011fd216742d0838f0f8a1c2c450812107d74aec2fa84c685d3385407f85030c02003c6ef803d1a6e34ec29385210a52386470d834707e6385c17483eb1f6a37fa1f9c03d0c8e0b5c9de81ed22b21e9426f923d0fd60e4c88043eb8a42384c04685271c32140c0078ddf00be018400882e90b5640fc79343e787ce38543b8876d001e377c16d8e05007a0b54703801107d638440368f3106620dac9de834f1e950fae1f38e150ee21db40078ddf05b6381401e82d51c0e004434684fb1c364ef470c903d0f46)))) (q (q (ReplayFast.packedGroup 6 0x510c0e240cb80b6111c01a8ead0b663f5a05fc03701da003c9014013802600da04ec0091bfe00dc076800f1bbe022c04480c11c1238048c48f1680df00246ff803701da003c6ef81111c0608ac7da4017801237fc01b81111c0608ac009c0ed001e377c02f8f00801b00246ff803701da003c6ef8e0d001a382c0888e030342004c70383bf0195003601b80ed001e377c02f80091bfe383411b800d1e8e3d4c42187a30026381c1df82ea8027003c6ef8101001237fc7068237001e377c02f803701da1f34006c00d1c1a00246ff803701a2003c6ef806101160234001800b1c12384c0098e050512508c70780170f461f2c0d39032802f00dc076800f1bbe0184008817d1ee2437c1e040139c1a003c6ef80091bfe069c0078ddf001600246ff8237006e03b41dc806e801b00246ff8e0d046e00dc07680d1001e377c03083af001a381c009808b011a002c7048e13051e005c70794231c0a027486f8e03034201ba04ec06101163824147808d1c2600dc06894231c0a002c00183af001237fc11b80ed001e377c29782d5022e01bc0d4809d0f461f2c8a38593092638447ef8e190cb6079a04ec00f1bbe01ce1b2803680df05e478a8f78802f004c0058003075e00246ff8237006e03b40078ddf002e382c0888e03034244447b8401780260224700800b075e00246ff8237006e003c6ef8061002201bc86f8e03034205e47b287d103ee20a400b406f875e00246ff800f1bbe01bc3e581a702f101be0078ddf0f4605f2009c0091bfe08dc0078ddf075e0b543cb8e0a801b002415d83cc801300dc0078ddf0012044470181b700de01cc70380bf001a0d14262400d80e6381c0098f2300de0ebc7cd8e09006e002405f809d0e86038c0888e0301da003c6ef805f057e003442191dd0452192a071c0372992002205fc0731c0e004c791806f075e3e6c7048879006e00240888e03022a385404e859301da003c6ef90ef1c0a3c4c8d694c9018e0d1c7068e1b0f0218c470c407385aa0022037c0090f7200440308193006e0024088809d001e01bc0098837006e00240888e03022a385404e859301da003c6ef80610a0e441ca0c8e1b1c264714704833f00e608bc13f406f83ae16ac70840138f4600dc00481111c0603b40078ddf036e01e2004c09d001238442da8e190b56385c0078ddf1c16004c703803701da0b9c3f3885500de385428486470a6e12548728e0f1c26068c0be406f813a002470885b51c3216ac70b8e0b001e377c01b81131c0606e411786490691002670580131c0e0ce404e859300de1e8c41b8f23001203fc16080150905002605f8e17013a164c03787a3106e50647098e0b0026381c19c800f1bbe00dc07694771c363c8c7ab80d501a201840088d371a7638542838fef23a611fc707868f0d16002400a8445057e0fa4a1182891c120ecc1db87c51c1a22843c08fb71c3244bc16b40bf80de1e8c79188371c16004c7038339001e02742c9803700c200442d48e190a2604ac23f80ff002a045c15f81c7058d01be0078ddf006e03b4030801100de0f540c9406f801e377c70580131c0e02742c9803701da0ebc0378e190b520602037c339001e377c01b851300de08bc70190df277a0bac00490210ff101be01b80ed001e377c02f817b01fe02fc70a40139c1602742c9803701da033c0078ddf00be0184008806f03261d0c1e383c51c1a0cec0718e1100261e8ca3d8f11036e38647018513025e437c05fcfe100064ef2009c0e31c22382c0378823002201840c983c71c1a0cec1d782d31c0a004c70b8f6d1c3204bc2174013801e377c01e83af006e06f400994fb1c36533405f90df1c05038e0078ddf1c160044030806f03260f1c70683c5013a1d0c1d7803701da033c2d585b51c2e38640de812f28f61e8c41194fb29ed01be04e803701aa34e40c5806f1c2216c42dc80e280df067401b80ed001e377c03787a300f101be04e818b033a046c70c8e0b1eae00dc06a8011021e38341698e71059e01bc702412b8a2620dc242410f8a2600dc07680d5001e377c11d810e8237027401b80d51a7216bc2db80e385220b3a04ec03701da033c0078ddf00c200440cd8195033a038c705809d1c0e0f1c1e583c51c1a0ceca3d87a30f56208c405836329ee0c2419d83af006e03541858e09051e0bfc1f2842a813b038c705809d1c220184008819b032a07240ce83af006e03b40078ddf00be0aec19c812b0d1a03fc70d8117023609ac03c82e70f463c8c25282bf001a1e043a08f471c1a477411982bc8257038c7058339001e377c04e8e1100c200440cd8195039200dc076879081c7027470880610022066c0ca81c9033a0ebc01b80ed001e377c0718e0d078e381c03c87a31e461294a20904c81c70184008819b032a06741d782d51c0e00dc076800f1bbe0d14065cf1301c5027624f80610022065401b800f013a437c0eb409d80c200440ca8037001e032c04e8e0a8197003c6ef8e170a5e01840088195033a00dc0768361022e09c403c87ad10ae032c3238ebf1c3104862e785d51809032e24a8e0f28aa3ce204ec11103ad00de0078ddf00c2004404e80cb1c2204ac70a817f006e149c2948e191c3608bc11c8e031bfe04840cc811b1c2e191c893412182fe032c70880370a4e386411c8dff001e377c0308011033a06f40ca85ab1c2d) (q (ReplayFast.packedGroup 6 0x2f2a3c8c4b109ed1c2e52389cf07be29da373cba90d822eba358cc3d0d823112356c0ad02cd1aae50686c7141d1a76a258c028d2b50448b3468b893616f232fcf7d0b89196e38c87130e3e540a32cc63f21c104c609881f28caf052c0ad803488871b34221442f822610ba1f6c41107d9192e3028d0c8883186422044c7868a131a061c03f0185191e20b948081e31ccc34a404381e2010a322cd6d12fd18ce2f492de894b17b425241bd8a9206f2318c61d1c9518be01c94748bf31784a4445198a3242c2115c597283d085610a822a845f083411742458aba52120fac24503e913d639984f48bef1b3c90c45f58e523f9a2f9c72f1ab516e620c93628b6f0e0c93d45b58d824b3a2d9c7491c6116c636093b88b5f183c99145ad8e5220422d5c6c1256916a630d93a08b4f1d2499d45a18e564f722cec01d1f81166e4c789868633186418c45998c323b6229fc60d20f914ee360925c8a531acc35c852923cd14de08290528a4f49846164521820a463a28dc0571ddd145e803905d032d0d361a690f284270924092821303dd144638b91ce885319c42e584288a1f183423085d5292d142e0ae811a8a0f193c2fc85038a5e12e471b44fb8c1a195a275c3610a5e1bda26fc671060a494c95644c786221b5c8a844c58e6613063678f60885310a48b441fd9ed207f485344b39ec21d1c3809140894b056c239858c83db1b240f644a38e5241fa250c72922351276a2c8fed0b15124e2398590890f11ac2c4448582ae075a241c5eb20e111fe1bf8431079e0f4492480c488fb1d04993837f0862492a227c60903ba48b2221c61125a1069639481a4888317bc921442f8a3e003a216d00f001e3dca215c5e50b7910a6929868087e70ef473883fc87db0504309820487d70a8485d43e98d06203c1a543e7965e2ddc1ed8c4887ab29bc3638a7487971d0497c43c98c3a1622045c08b1eb50f062e0812320390efe36d869286cb0bf414c434b86e210241cd43498c4a4ae20bac1751abd0d1e25d88fb0d3d0d163699150867f19147fd43378ada3a22196c74d06e622f218dc29b20690c162e480c885d716a49c542e9827604fc53342e78ce21ce438542d79476102c52f42c788262b3a162c72921510b0604b8df51bc10afe00f802f02d10af606a92be85531d34a1242919f9a1e1a12fc5c3096e146426840c38186097a142c0e701a6152a140d3bd0a0e45aa13fc22100a2087a13ac05700a6088a11ed04b283108ee172810c847311849dc42378252496a11ac61702ba162c38f855f0ac249e41d44233881a42247794231824a07ba117c125047a07ba115c1050167014405942298daa0daa10ec03305fe0c141ab919e840317547b041fb8daa0bd420b833083db14cc37841e782be002a0f1c475232107861bb81590751072617183ec838f1bfc37d861320fd013e02b804f03a507161bb8ef6837b09c433541b78a5e19920d2c613034906ae1bb93fa83531ccc61341a78bc616f20d2c13d20fd068e3208aee82fb26a40be85d90bb6321a0d0c51909da134a0ccc0950a4643c20c0c627221d05f64d4817d197905fe2a18e9882fb26a42eb8c9082f705ec5178a1b0b9228920bdc17b27da28520bdc5d523fd05e638b871f07a104ce69e8d41248104be36386710de244ac340412d9bde37aa095c45b1325046e2f09092821f104c36880990c2a2a1a086c6bf26e10406237946e81ff107483940e38b960322065c45b27e503262a784610c2215ea063c6d505ea1ae2060c93b0c26183c65140bf81a24dcc089942309f902ee36986d7062102769be9377194501ce3b1876100df13dc27f8061821202c201bc23d1cbe42840929320802f1d2c394832c80271b5c83440119bd206ac0de8de6801f0d7487a400d84023a72004c76324d10016047841901564d8a001c00f001a000c01b80091c16045c19e800480131ee4001806100220d1419f8e0d1c12002470083f91df900260048dff006e003c6ef800d1c0606840768f84801b000c01b81111c160cec70683371c120cf470d83391c0e031c0048dff001e377c0068e1100261e8ca6f94b8802700dc0078ddf001237fc07681e2801b000c19d8e0d066e382419c8e07018e00246ff803701da035c067800f1bbe018469c8e7107860f249d881a70b2651eca5c87a2800700246ff803701da003c6ef80030192003400990de801b000c0078017006e045c0068f96802f000c06480091bfe00dc076800f1bbe045470a8013a9620034708800f1bbe1424086400d801237fc01b800f0a0e14542898e1521be386c05d8e18800700246ff800f1bbe069c001400b86f250f2001c0091bfe002c099800b001237fc11c8e19001a004c7038003002e01bc708803721be003c6ef87a71fe101be01b90df001237fc11c8e19001e04b46ef400b801a004c7038003006e03b40078ddf00be04047934003801237fc01b80ed01aa003c6ef8011011602240608003001638247008f7107f21e8c3e58fdb02f1004e0048dff00263814140806f0f463c8c1dd82be80df004c702800f1bbe00f40394013801e377c0048dff034e01bc705800d001237fc01b800f1bbe027400982390456386470190df017e1eb442b80cb1c224a347f840cb806e00246ff822b1c06437c11c8e190462380400680d701a2033c0078ddf00c234e482480cb1c1e) (ReplayFast.packedGroup 6 0x32c241ece7105c120ae16582e090531b5433c82f30d69209e20b82f51f11209620d82b107590c0e7438303079d208e04991e8903f03e402f833d0a2a3c9a34fc6770cf2195a270c4e109b61a7a40ec72d1ff1204689f8e450219203e033804d293520061e383bc8ffb4a9c309861115051fee3b686b88ff31e149f587868fdf1db43b0919a8fbf3fbc01f809a8fb71cac3ef820a8b031844230858125591f0e27e8e3309ed1ede05786d724fd1ab63568c790da22c0a356c6cf0d9a2b9234dc6cf0d9a2b1a345c2f30cf24eda314c2f305310fb638b8782869315840b343418ac21ab20c4c5ed020104ee17986790531022e2e381d0803300643458c37003230b400c8c490032022c6098c430ee2107c3a5868b11fe0d243958407187e340c91e408b8116175c2b483490032107c20d876506123a5c53b9015141607740c4940708460d043a181b1270e21dc3f1813b07d90d0600c83091d2e0d2420f8a7703ba15a420d90150312501c211868b18861544395876516f21cec39f81b11dbe19c483a408b86920064345841f08360c240458e9703ba29da045c8ff0aa215a439584071d2e29dc4c09015031223c409f940720ca2164431834110da1f8c40985fb20be0fb41a586290c561a6c12d828301151a6636391248d2b09642eb8ee4888f1d2c3a68b1a87df1c9c36382a887ab1c9c9e643498836006459841b18c4a1e1a0c4c81d103e21743f0887511e20fb43249386827f15440ee874d002e41fc3248232820b15443d0402396e21b345b340198d16107c47f818900461d3400c81050e4a106c3b8876b080e0f6c0d885df26624e8c2358ff30d2a04fc36f852712862dc45288b670296077436687cf0552236c5b088b30fc20b8c104809706520d841f382058a661bda09fc5df0d2a3fcc998846b274611cc1ef88ff0e9a1c9409f870b0b364bec4ff81671e3607748e581230d9a426c3db88c4827f177c34a9331027e17e46b08497289106c60c4801907be1a2c20f88ff00461d340828725083606c41028a67254627ec605813104a608cc3638c10840b06c400c83db0d16107c47f80230e9a0414392841b080e15442ea81af20fe2164431886d10321f8c1028253069204c45b886c716ed0d263b2840707de1c2a149c0832891081620f8ef307a906c600c83df0d16107c47f80230e9a0414392841b080e49846128c0713fe175404185e72892094c0d886c7185506c683f911d0a9a0d220c4c68b185e1a2c0c486c71869062600c8023020a1a2c20f88ff0e9a1c941ef932b184629b450082330277179c04182532891008e34584171776105c5df8417020a008c5da85d5177206bc43088d3227d008e20b841f0032106c3b8876b07b60f7c5af895112a604fc4f840198276106c3458105083e105c3b28019033a09dc36f8b19164e2c943a185db04b2077477987c30fc6222c77c86250f0e10e40f885df1c99006620d89db0d16106c20f8019125e062200cc0190046019c034827d039a07542f0816e8313106c20b8b1902761a2c20d841f149204143b8876b080e179c5938b2503ba062409f8b21035e2164431886d0fc64e1c102862504a6421c2b287da831304ec20d8b2503ba1a2c593874d083e292408287250ede101c587873706e6062495185510baa06bc83f885910da20643ce905f07e219bc34c84b905c61fe20c4c41b01062c3c1b9813b164a07742f3874d0d16107c52481050e4a105c3b88765080e046c0a593311fe611ac58f8b290f9e1b34119875d04a61f8c41081d50412515c1f88189012e108c171873f06520a443c2835106d218fc07541af8baa23c209fc55d02364cc4252846b088e195c8e582931ded04ee20d841f148d04c60c58e50820b1a2c20f841b027e1fbc082813b0262291a09dc137036a06bc2ea93e913b904c609d8130835f4fa44f0413b835e094c082841b027e04dc0d889da826304143f7841b0d1604fc09d8137083e105c3b28b250f8607740c581310bce074c726807f0f7a09e2098c13103e2091c84647f98d722cb2082c41b027e041458747f5a39600d433c913c8fa31894843413f820a107c3e8814114a2050409f87e5139d1f463e887ef8ee204dc9d147d1883e041409b82e916d24fa44fd413b882e107c3b8841b027504163b884170836107c082813b826e297c58c814102762ed408d89f0820b04dc345841f0836105c18487ef209e0ebc36f852707b60f742f380830faa291c7ba8279020a077406a81110fa11fce53685d514cd1fbe1d7813708361dc43f747f1a4c62c923f7c6df02364a8a3f5c73f0c6e1e1c213824105211f9e04783288fcb04dc9f447dd8e3a1c6c0c7813482f31d0c0bc47db83160744a24804d02dd111e8bf913d02ce111c8e547bf8c1227fa223c4470bf11a2e3df85e50d161dc481147d98b864d4c2e041798b8205e41ac85108faf17943e084950bf11f3606d91cb0f991f4e31b8fce8fa307c421d8e531c4a37c472a80f300720ceca30468b8f7e1d942f287710c6e51b420b900f0d16062c04287fb1ee51f3e15582b300691f363a18f0b1f3d1f0e59289db1dca2c823e0c55d02e11efe31b85e3083e1dc43b286670f721ef6120948e8f7351b4139866687df0dc40ee83ef0bf6108c31291128f6f108c50e47a78f4e52bc09e813b16891e9e50d89d50282278a3cbcbc70baa))) (q (ReplayFast.packedGroup 6 0x3aa74ac361232d3a3622d8eb29cf71db4199487990f21e0a73cd33522a539d60ae90909ce70d9c1b480ea856f106ca2383a7056e0abc38f86311c41398606a8e949cbf035c07382729bcb18fc0754de38c3e162c2b0895089c7379426d84e31bc525464a882229cab4daca478efc9ca7189c3294e5182ae187c3c6826d0bd608943368f8d142913ae27591729c9b180c7664e4b83ae074c132819a9c93107c057909e9a77107c69d4e43849617122d4d375268513c620e8163261d120e16580348453187c2d4848302ae17ac1368a150cda199c02a84f1234608a26ebc6d71a71146e30d8dd680cf019c28d48e780ce239a411c067104525fe033897e90f3019c43c48e580ce2392470c06711c11a7e033869e8feb019c3fa47f980ce1fe21a6c06706991f3e03387ce8caf019c32b47cd80ce1f32294c0670a5110b6033842c885f019c217423580ce08d20ccc067033108de03382369263019c498400580ce001271ec0671e6d38ee03390c89c67019ca1140bd80ce02f2007c067001d073e03381ce83ff019c0ff410380ce040a718c06726f138be0338f1c9c4b019c9fa4e2180ce50fa2dcc0670b7124f6033893c9c37019c9574e1980ce38ba70bc06721c5385603391f69c27019c97e4e1180ce472a707c0671f1d383603392789c17019c9a84e0980ce44da703c06721e5381603390d09c07019c8734e0180ce43da6ffc06720b137de03390469beb019c7ee4df180ce3ec2075c06701d537be0338e78806b019c01a4ded80ce39ca6f5c431201d37a633b939e9bcf10c49938de1a7160f426efc37f086242324d1c9731345375e033878d2271374614d917a9b970db41d44af58ce21ce457a4dc38eb611846c086fd0dfe3c648ea4d9782aa3a3a4ccc61108c2034437e86ff1e3226626c0c4432429358e14d8d5f826e42426adc30728e20d543c24d41883e02bc401822309724ca269ec5d9034919f6196867d231934ee36b80af066134e63cf86c720ce1bca69bc29b075134361b98737114d32ce65989e189762782659c6db1ee5323e01793ba990f026410449758e2e4d4c4ba9002963719c49484aef8b961e8255dc2f52602031a4c1c90d12fb0a6c09b800a92f31c844b9c0671f7125be0a4896b80ce2aea4b2c4330dd61e123b9c6d50ee5257e01f80f722dd25469d58224929f1d2c746493f88da0f22495c06702be489a0cac1230329247692b8194922710fc232490d8df61c0c3d048f58a9e128a44fc6c31225167e206844e87570ec41d5450f8aa20692222c72d076b185c7dd43b18e3e46d21a5c6ed0f050a0679187a3282909f638f858e8453087c886821a83931d2c9ff40e1883e02bc36b833280d7217c363806a81bf1d249c040d18d9a143a036c61315dd01ae338894e80d3058c20e930f28fd019e4c181c9190e25bc0e4897d01c2037c0368069127e0f7447a8067087642841bc8eb91dce05549fd829b12be243448e8613082650ec13e85cb0f024762033c3dd11ea25cc4b7867112fa072406f80d100d2019c11486db00d644fc2e38e6b03aa05740aa895f04f2172c807896480d71b1c035806711962344447879f0d063924379422984520f7447a897312de19c4399872500da01ac13e8e3b227e390c1da83bb1196365c73288bd0bce167c4b2422987ba23d44b9896f0ce21ccc4be872500da01ac034806707620ee41db8d631bda38f411486db04fa44fc72088cb0bda179c45e895f0a9e259213ec1c900d2019c2e38e6b03aa05740aa827d12be3dcc2e58964845319c436387330e4a415434984451136227c44e888f11a222d43408683227e1bc40248595050107264c1897312fa24ac07080d100d6019c4b786c706960a6c17083610392171c89f88cb11a2206c3cf86f30db61b744bc822924ea01ac03483cd280a459421186b5285625420e4c96f12fa25cc363867112560d2c033806b05360b840e4868108b60d840368069096e14bc37b88b50f3e0f6c466893f0a2245943a089510b8247844b5908f12be15cc89f41c986c225f407080d100d601a4446888f103222cc37983db07260e3c36d86dd127e25e41e6940522ca08a421186b5039225421a5c97d125601a403390eb112e224c1ed940d1026234449f88f5227e171c0e9813706962c6a643c74122c52f2e30b906c978f185c3314baf8d824f625d4c6bf0dba1bc25b0c60905512c6e8b2895095df172c8b44a8785fa100a51dc727247928ae3078f60943b1acc35c835728cd196e1aa865a942b187c2c844e18dba13843784a0f8c2604f46a9451b8e5a049c2c2851a941b0e0c84649e1a27642bc4e1410b86520064085920493bb17946e149a98c323dea4c7c1dd16c125fe048921e810f021c0468e2092eb148c9a947298e4e1ca4653493b8bd2185c2c848e79ce6163a472d39527bd05ee0be817a91c3195c2c6413583e204d246fc553180d231e3c588c70c85237609281f723dd236660b85cb181104fe206813e91af182460348d58dae05fa463c78d0f0922ae2998c02911719b4121866290fb1614753487b8c0e19d436e8cd290f31e348e08667085e198a220cefb08de150c220855f202612da43bc74b0c0e48f2431c6110b9613d242ac0c70a4a268a429c3611b01212658f841114c9211e5aa834b17c5210e1388116908328241ef8b2e907f323c6778ccd0b92) (q (ReplayFast.packedGroup 6 0xcc2842cd3b01c241fe1b3830691df23bc89d9319261111de226805908ed41f606780db06d541ee38f85610abe38341d45075929a423a7adcf5b1821032e0658068a0e730d42ea8c10a0df05444b54a958c06183c54a4b9b9ada3e8c236806894b7296c3048b9aa0db29bc3048c24a0d73bbc70683ac83c70dec77781e31c2941a62e3866d02f5419e0138b70a0cb0f74503505ba5de41663059272a0ab1e342f187eaa0a70f744fd504f8f1a1faa81bd03713f541365c6946b14b5412e602946b14d1380e21a84331c0538867b086ff0e6e412a46fc8df180934f670a8e2093db4d247b049e78e4a2304448888911961d1c37e86ff0e6e27b45b492ad20fe279c09e8a5293db1cdc37f8b8d13da34f452d504b874a0e9c14d81372876128c5c64fbd9ada3ef24a6c47308d63bbc6f6945a9217242c307894ca09318044c585890b22157c7775047a6362caa63acc75164141161888df2a0874f3c5944d4188b6350265bccb71779288e5de84091651286650c8d531445410660c8d53181540fe1888f2ca0734fbc73b4cb7881a29ba644cc89196d3f4630f8fd0a06f17549ce4b5196a2182c5a04e219c4200bc4b550338ec21d94195502f82ba38d275dc5e91d7525fe1118aed12fd2e4e2f18ef88ccb178c31b901d193a19924b7c41512de42825c5d1c9049607524f5c36d1d1127a64f585d50bb627a25c3cb8717262e2a5c3c5d50b9e2e1a815cb230b962c8264ec54120392a7e64e860b0c262a7a64ecc9d0c1e2a2a810c1411aa52d1e2ea85cb168d2a465cf860f14b52a265448d5315214076807906f1ee540465c685cb1729330665285cb19814026595841114e1401e0eb812303a9400e76c8a6e9fff177c84c4ff99dde0e9a7fbc46f0a013fc623980570b213fa66f6848702ce00d423588e6890f17b42c585ed090e195a7f3c24d04961e1a7e5c6411f953f96738832a991b17542e78c8c9727172c5c94499893211627f0c73f01d6404432085be9fbf4b74628860719293dee7bd8b8c9fbb4f2c6174fd58dfe1cdc399937f1faa2e0a7edc46118193f5e2f387bd275d12fe95884be96271cdc5894fd5a5b22e924f5c9eb0bb22e2a7e8c163274524262a889089f1b3e345374fcd9e7a2dca5d0cb7307b62caa5c7cba10baa2e3a50bd085142d3f062058bba9f7b058c20e80691f730e9c7dbc47308d638527dad2c301063ba47d8c1570bda395c2b08e4a9f473e9c15a82ad1f452dee5b7860d0c162dea7d7d2a30c164efa7d5c4610be93ea638f837d20393e9e20e901f075a057c70a4fa3883a3e8a7d2c93d0fa916f6127824b0b793e8e70a892b074d3e865af840b15613e7e7ce83dd139e184c4fd4f9d94a2184c5b44f9b87ba294255bc08302ba17b40eb81d3047e09e255acf9b156a1b0455b4f9b8d8a1b3c5d34f998c2a291a7cbc04f05713e565fd861514dd2fae3a6874917d5000e04c80029e7b0f745024cd18c0e18346684c679e7a0caa54cc37305ca07741f84a0994122dda540cc671502181c54c4c678c2a18246334a0987ba28227c9c10925493e462f0855d0c3a24fc08dc65702352df630a860916f93e3e7c18b709f1b104c5684003827a000a7c5cad708162f0a793c6131e4d3e26381857a8bff0dcc2ff4f8588264b4a7c1c3dd14053e061ed8b289efb18146124f7b8c0a2e6a7bcc0e52671199672f8664831b06341e84f77809608927b8d0ab29193dbe21c937a9edb1ba42684f6780a6015c1124f65942618ec43c43d78e823a743c2835b07ad10ae0c5842a8cd318dc3344f639bda16227aecc010da22b5a7adc5cb183d314e6298c6d0c2232727abceeb0ee2239a7a9c0d501d2152a7a6ce5f0cd13d2e9338b2098b317542e58c5895bf2b342098a6a91b3048446c4adb95be175456d4f3fa8aa13e279ed2a5065d3cee06b80e704f13ce676d81269e6f1d0421c863d0f0d3cd650283df16553cc62a792d89e5f11841624f2d95a2102c5de4c538c1618346294f2b95a6102c5df4f27882205042514a218bb6173c5104a299db645fa50bca290baa285a792c46b1c2d3c8e9298686957b30c42e78c1a85af0b5c206841315792f963a68be49adf06441284c9b83ba35ba25fc4bf19353c860c383cc9e3f10dc0754eef82ca3bba78ec61d1e2f3c542c5858908da195a78ac61d0abe37b432b84750b213c4e05280ea818b0dfc8ee8de101893c4649590c29e1f09a40ea4f0da906162a785d01103a93c260a98e109e0f093c075448584da12120f9c12503e53af63a68ebc9977187c38f8e1108e641ea516cf071976174c5164f078bb6173c5114f018bc6020c13694489df318dc43c4eef82a200d20d2c54f0349284e2f7878d1b1a37bc5094ee587064f6a43cc78d10f1146e3c6861b0bde146c6c68dee9dc7053c4734edf8d92266a76cc41116512f963a48be49dab16dc97c41e1856a0782768c76d0b113b3609281689d8f37b449f47c1899a01ca11ac5eb046917762ee87c09d7f104c974467d8aa219f275ec40b25d13aee0b184f123693ab620f80af0c4208826a0c6211a813aa630d826d043e07d40e845ff85ca17fa099c099026537ee3938dfa9cc7107473148fb83ba154c47d45ff8976154c0ee8ee30bfd363631e8d8c9ca310647284ea19c760ea20c0c4bb030123ee47d8e1e9d3b51cc3c24e97911a226495d4a139426) (ReplayFast.packedGroup 6 0x30c45808c2f0cea12f2221c7bf11b21cdc01387471196223c42d844315721d2439b84e104021b0427892ca89c34a8c605841d1ba20eb2221c7370f7e23643a388cb1146223c013844316ee19948bd8a07053640d479b44438e6e1efc46c8747119613842218c1889c3009c3df8c870eb6101c39b88d90e8e232c42d88c907b61d2439290b9026e19945d784e0990f4a8c0aa90a1104a44025e3cfc1159d2dde42d8ab9826e05541ed8b2121722c8a221cbf5088630123dfc02702ae1efc2e390710ac2020c72549cf8c4e141a4c9d215265a116c447886f2276273a3dfc02702ae1cdc3a388cb10de1efc50a845b1326273e9e18bfb185e30647348c248f7f17b40134665a07e13c64128f80804f009c85541718f1a185c0808efb08de150c2af8bc7111619b47948eab09f1009e0b889e502e2009c2ec8b69004e176c2e9817116d612445b7417189e20f740b88027206e199401344f187ba05c4013919511f244e481b417187ba280c0b883dd13ae009c2e392c309e2273c50287bf0b4e28220b8c02715720f740b890370ccb19948ca417187ba23e45bb92c3004e171c9fd871f1f6e05c25bbc3dd2586009c47c8a010b9e27f49fd912b10492dce72689f320a92ae601385c7258613c48ca83dd11f24fec412815f223527ee1b791448197032c7314811853645ec5b842e9a4520ba44fd46e79f1a29bc5688f95190e2fea362d1731c32004a270cb23163e038c5904027804e13845ba44eb89d60382270c02709c220443a48ab116e229448798b73098a18245b644e1804e1b14373801916e22dcc5bb86730e6644fc36e89931196234469c88a30f3e1b5c2708b669023009c408906715622ddc5b9914316bd204636292c310220ac487b48118e92009c832881106222ae47d08b6f16d22dcc39982009023419401392c305622ddc5b987331022451c1718d3aa2932ac45b78b6916e62dc430584c4a28f2dbc5b48b7101a22d9a832d2c31fa21b12013c02720c9450676d92889e733ce40b446699ee6407428f8e5f0cd143de39f878d0c6e40740738eb905213e7e5648c11181a08ec5da412b93ae0f7c55640278e6e1d1c46580271f3e2c0409586c521ee1d248a04027804e3e0a8a2c3731631009e7cf802707ba3cf450489d713e2450e1728810a10b08045fc4ac7958e102c5d94f9f9f0604ac96182b1210a1b042b487370e4a1d1c46583dd1f3e41e475c82a913e14506a3582010cca29b2842d2c302560ac439b83dd27f63ae41bd90851b0227e2829c5e3226d04ae0959052a273186c5c951379c9a037480e4a2b89c23042095d2c3226e1d2439b86c516020f747c1913920f243d4515812b0bb928ae5158a00a27304ac0344a9998462a645dd51378d8a0f749fd882511f244ae0b291278bbe446e38c8fa9091638526f2c6411bc9281e3608a068d8b1b145ba86c520c9444e1b082e310712d861b683a4940f4e9433989930536116c35146c5a692281c3a386c51195283e878904a8d8b216c44793490e921c9496186c516d227945b58b730a9e283c33a88bd20f20db480f93fb05362ad485d8b708d8b223c3a487251e7a0f7433a89fb13fa153c45e832d06da27c49fd8eb913ae0a6c36290bb1f0515d61b085748d631d243928c11186a1ac45b0840704012d8646488cb0e92304461a860b175e30f2503d3490e8e232c5038b7525863ef483c8725111e2dc48bd86c105363ae45af8b6116d92df62a1908f0eca415c22a8bca94a72df452981c914ad281e9a48747119a232c39292c307ba3cf450386751f061d247de89cf111e45ec360913b0536116c75c90e513e22304196860f0a9a423c5004145959629a460b86c502891b9633a86e5281d432e6f682f122c141e67cd89cea08b484c61741e38e3e078a79bd04524ed2e4e39f8b9292df0de44b746698f1a19a26c6c78d1b193be63959400890b17ac2424e4d8e7e3be24ccc5d513312aee2e78e4c93bb1b1c8bc487d882e2aea31cc63913b9112e225887c8e530d3c74946598e7e1962044c78d1e6d021e04480868cb71c9439443f587ea196a318c55f0c61141e3018506841f1cac10747998c1641e2227c74d089d08ce3a68232817f029405f406380c61e6237cc05f219508e63668238838f1be40e342018c160802869c37721a538be9b08e2e8bef1afc91c45f38e9217da0efc1df0be50d1e3618346847b00fc11e42e78e4e0b9a888c0fd293d334e3038cd291db1b5447641ff8bc607fa887c0f9291538c639592c08da32e8462145b58c2216d22d7c6d10b5d2e9e9b08e308dcf1b9c36386bf174d44262078ab08d4734ec3518802a20f014493f510580b23fd2298d3a5112a1bfc29851019592102c5da44f182c613c497b50fd975e434287cd0f10ba643d287bc3dd21eb273c20989d6a1e729442098ab0858f0b1c53650f19596104c5344baf8ce62eba877d0e507ba439e5af840d14a143964e7840d13e1438e536840d177543868dd8bb6a1bf30cc60790b918392ebe2a793d1175d437656a840b17814346564841314cd43265328413158d431e56a841314e542f68588d81237942c65d9840d14c942be5e0840d14e542ae50383dd16e942a61b382e0a13f17943c6900f0c6e1f4c1259430a11b1b5c053949ca11302b402c927ea10f1b5c158841b104a4fec1bd90851fea02b483fc33320fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199406f81db0bca11842b7888f11663dcc5b986db0eda14ec88982669457428409b82389093229c27081db1092400c90580df08c232cc93049c3982230f42b78c00914f076c01380df0f7f179430d936c8c9b18543038a6a89cf0f6ca258f81148e18541ea44e183b6124406f4203a46a2cba0edc0270406076c27088a725e63a0c273864d17f21efc604464d8406139c0ed8e8309c24bcc01388a70e921c942ea888911862fcc45988a11c7219cc51583d489cf076c74184e125e6009c06f8203114e139c5368acf0e921c943ae93bf10423b9c54c44e79d06171c3a4872507b61d7446187e3109e139c0ae850b21321dc44d98fb889cf3a0c5238b1f155a0264273845b07aa2ca2273c5c7213204dc592820b0976193427348a785ae49dc16385d51dce4342270c20303b60c4401380df1dd219ac56d84e118122fe4308866b0f7f1d2439288c1112215bc71c44e18e921c942ea88df17e6055430688c111221382335d1010baa2f1a0edc7bf03b6270c06f801904061d2439b872525e62cec3f98e390cd61b0433983d5275a22cc46188c1053622841d2836d114e15b45f98a2b9456303259dc537004d1efe0ed89c30406009c29b86650baa4fbc8714665a7de46f229bc15d1049076e4e192f303b60f6ca258f81164a12ec4888b2b0dba0f9a0edc9c32006270c1a182030f7e175490588490eb2037c00c83090b8e009c1ed892f0106274c0ed88b30cca424c84c87d503a61db42358f3b1cc215e429b87cf066519960418343163224bc2ae84a50032199424380350b0e122c25b90090a5e2ea459741db8ce6223c340917b009211740ed43438812483a0edc8a310de291c4948b2509760d0c2ad81db1cf9270e01389ef004e037c774820311bf4efc2ea92a286373d8418d8c4c8f7f4874593431b8e4a2224100861117f1080e3a48737004e080c3df8b01063630bc5fd860d1ec240fc7c6431b8e6e0c6c97988df21920b5c16393a513320a6c868815d00150c6e39b831b27491efe39b89c325e6237c4e180df0406009c3df8a9da7de32da3dfc7370e8e232c9d2829b0f7e3ae485e47bf8bc21efa4e1c20313de009a101c2031385297e9058d811091270e39b93bf1f024a8c068944a8407037c39b80271dd24bcc10188df8e921c943a38f61119619ac94d4203804e037c774873710921d1c46588d31096221c1ed93bf24c2291c59784bb09f6080c29f41cb8a861e3418c88b70396237c27c47ff84da365a3dfc41b0e4a05745b087be8687418c4e1906106861ffa1fac71928e20fd43c2404b8c2e17ac0ae8d6d04da1074112821f055e012c9854a0f999e182454e45b59ada057431881e3216516ae62785cf189516562a98e308aeb2d1c59d85cf167d110e2a185eb0c2e16440ad8157010612dc220945500e50cde0ab8417268e199432b41458c0a29aa06fc4430e921cdc2d585b5028a30645378c0b0a9e172c3098c39187a1afc06f8f6106da4fec7c6432d90b61c942a78d53117a04dc6e541458b6a16ac0a284430e6e009c39283370aea0cb446587470b9629a45658c1f0c26169c60d432d8ce61b043a48a0f16ee153c2038415065a51ac52f45758ce61b0439b8725180a30445648c0d0b4e1b7453d85ef0106150c2ba889b11961a44349874708f216541d984b708b607f22bac88f114645ec9638f9e866f19cc3608749004e1c9420d857516ee232c3a385cb14d24fbc9fd861321c20db419b83d496ef1b043a4888f157245ec2a7829b20963ae48704575883619cc360872518220ac460686dd01062ddc44d88b30d2615d43794b778d622ae63398749111e22f48bd836d27a927eea2a84b691bf3b1425b46b199c2237a2dac5ab028a1cdc01387250bd6185c0ae858b0b22153438f845b074e106c58085b506e607f44b882348b6b3b9c4a982348b57051422180270d620f6c7c092a3148e2c8c2a786130b9616ac2da845b0bde020c34e86190a8612dca2a83e7174213dc2d386d715591ac67c083db0886291c0a28027010627443588aad24c20f9c30485a7174127462f591b503ae074c2b0826903351ac601386730d820f6c2218a47028a185c2f587490d62274422d846f07aa1854a2549d187b624bc0ad814b1fd2291c39b87250b1249842a686091d1227ec20b86648d6324bc0ad861702963fa45238407081a199458c41fd8e9219cc0f24145888607f439b8749004e1c944a688d914fa1d1c46588c90d622c044e881448d6323643a388cb14fa1ac460c8c1f14d24fbc1f78bb68d631d1c465885b14fa1d2439286b10d7e222441293ef026e354c8de49d19112101c87e8f8c929b05742f68825156e39ac069849d03361dc42ce91308cd71d2444489d1253d07f622183db277e291c33583e707b62c8c39b8747119621bc46988870e92183c35f8f6103fa49823dfc6730e92223c45e913b0a9a44a2335d30d164d19961c282f1080637241184443804e110c136861b0cca055420e821f218a17bc0e8466587b6009c2218737164613c613685ef09e23ed40418137254607548e485cb0a9e09343d0866b0c22150c34e43ab8eca106411442af9276253415783aa89e3186c13685ef03a2431410f821b0eca0c64333866d049a443400e819a897b0a6c27544438e6e1efc2218749004e1c946048c17277e153c0aa841d074e0eb4412836d0536) (ReplayFast.packedGroup 6 0x14da2b1d2e708c215bc1ea88950a6e2184136861b01c64fe45b5444396ce15bc5b442b78046009c15b815d205e020c4e842b781964b9c15b944b0196009c0118fb50a6e185c2f583d508b617742a18443010614c625b86d728aa13da15bd2e71f6a14dc36087490e4a230c450926109760f9c8978ba08047008c06580270a620adc1038638856f0adc065856320b21a8a2b1c531056e008c065802709c205749a486310b6a2a4448593a503c634da298c2b70046032c0138faf277e183c9e18a50856f1d2415b85310196158c31c91488d47032c5b4453181962dbc01380cb00461a8c15b853116d2106c2ea8b710e921b049d68f6105361bfc1d68137094514c65b48b6f0baa2dc43ac90e71d72428414d8811026e14c23acc41b015e05543108e8f2166088c850826521990ade35182b70045158e2b190f28d471d643a492e7277e4a8c36086650eb2237c01180cb0d46232c89f8ba08eb3008c06593bf1092173c3ac4849a5ce1b0401180cb0e92009c43483d51ec2116c39a884916d521a601180cb0d46232c3a387350eb33fcc5b546a39146223c3ac8b711e6e19cc89d917b08b60a6c35185368ccb08043998ba08c732dbc2ea8b688c6b116c8994537961e104452840238196008c99e8b7e8047032c011863481bf3f547b040238196009c01180df0c723b9c29b87490e4a0abc46188a116ce2dc45588b5f1c3e2db231cc6351dce439a31acb6f16ce2dc44cc8b6881bf032c06f80268ac70c447d040df96ce037c5b842af8d821b0c5c0402381961d24013872516ce008c5b88b0f01be294420888c311422db425d934a81bf2dbc4cc8b691dd22dac9a485cf1325032e06f8c3b055e2c04065856312f61cdc01386350c32081c6078639218e29cc309866517ba3d842e385cb1c9a3072332c737040e303c309861912f6199460e867d8bca3932332c54f0b961e844be91168c73037c01382af0ac6032c1038c0f05ee055420e89c701be2f7415790dd0e6e009c7b085cb074e427c60e463581be30ec2b182af16022b5439b8c330c6a303c30585d50e8e232c75e8bc10622431c332463581be30ec1578b010196158c15bc027040f05740c440cb81be2ffc2b182af0e6e009c39280cb040e303c30884611b02172c60e87bf218e310415b917917ba3aba15bceb905364cfc759420781be25ec11a802681972b5439b8725186618340688c0f02ba3b9c86e8bdd17821d744618f610fc6224c2e780cb183a29cc3ea8c290132077410342af855e1b5c2b1841b0e5e39fc06f8563055e18d439b80270e4a30ec619863910d22f745e082b7181e17541008747119630a442d867c856f25ec0ae82b690d34fbc2b146658baa08044c191148c734fbc85742af8c6a037c5398bff0c2a009c61d8639055e158c8178c0f08c24fbc6208bdd215e28ec62244298d021c1c2bf42af8c72037c5ff8c3b0d9a18d4539861512f6009c60e8563055e303c230842918810abe20d85eb02ba0aba31cc0df17fe30ec39b80271866034460785370ac518d601389ef0ac7037c43444e78b963602101c54f0f31076e478918d026e35020d0c093011e0cc206fc4e7004e037c0ed820309c21cdc0d086650bca18642b188a70c6a25c472646358c32009c2f282d7160218e43b787650a8619b433182710c6a13243e180b10042135a453c9631c9918e60a286730e921c949d68f61053618e44f583a48ccb06842738b01004e037c0ed820309c21d2439b8a7d0ac60b5c3328f611ff641cc2d386bf9862175460646659816080461745638342009c06f81db0406139c20a8379074a428439f815906f2105476489f309c21cbc4b7914b1cda01cc99b8e9d086a08c20d0c20301be009c0aa841d034217949cb8ea88343080c20e81db0c42009c0aa934f09ce037c18890b30e3a0df47d186210bce020c234848b096e158c0d0895089cf037c0ed82030dae00643978e7f09cd051630981448c7315442b68bb914d610341ea44e7804e037c0ed820313de13843a4873714fa139c61e8e39153a1afc7b044e7804e037c0ed820309c21b5c4f78a7d0c721d24360867309ce1c942ea8c3527de30c48718bbb147623042b68d0c89cf1b0400c87370e4a1d1c9d288cb05362ae446585511d72139a31cc0190e921c946058c1123f6199446192711a71139e53582a91771138630e850a897b116c25e420383b6037c013820309c2139c2f2861922423932270c0df09c2076c310938d004d138601380df1dd2080c96587490e6e3cdc9df82012545080e0ed80df004e18e410185e50c320f6c4978e4c84071b5c00c873709c2400c1018ff311be1d1c4688d390dba4022424c5e10aba0f2231cc1db01be009c310938d004e037c77481db0e6e237c7c087471c8a281a273d27709c33fcc3a48737277e4a8c7c086c10401076e01380df03b6138427387bf1092229c7b986db0f1a18dc39f89b315c640bc39785e50e921c9446188930f3e270c378852f203a18e432c8291249a0de49cf896e914f40bc16b90d121922b7c2a88a2b1f19139e27088a709ce29ec93b8a6c89cf138445380df03b649dc2ee845b09cd2126013902f14f5138627081db01be009c9f7909f27f513862708849273229b663b87490e4a0f6c4608b21163e2ca4448856e909321244538a9d14da4fbc8584a6d804e229c424903909c2)) (q (ReplayFast.packedGroup 6 0x39a604185e70faa3dd413c4e65a7ca374272ec72f1d412bee36786c715f5392e2f787710eca528a723c2bd06f60afc1d442bd895212ac15e8e45894e19b2254c081095a12a44454e43810a41ec255858a9117222c139866c9c8305945d74e3da71e0daa710c1651ec5387e22b80349c2b47948e4427d84fa0ea26e8d07b0b1d372e0a28f6085cb2fa41728b0294871b1c3678a429b372d341b581150a01365e0cd81cc9a83114c75a93b09a730ad4158861b06fa0e849c280b5816a25425b3c3dd16cd19863308f7093ab40f44ea835b05c134de1d082b116ef0df44a88b77270a02d605a80d31df933462058bc48d2319c434890b70d05245638f891497bf2f7c62d8cf8935726ac72e457191860b1488c88930ae1333e7d18677043b087454c407d80fa09c40ea4cb385f62a6264aceb3187d321e01b8241171531de8de85cb21c131b660d85cb1819316e36386cd190923ae475832a98a340ec41e4c4d8d8e1b34600499391824a04626490b989e26d47278a071a7a0ab433b89928eb3242c64c8609151d05160a28758876317ac0ae83b0989f0ad487f4a07875a0e940ac871f0e321c745034c4d995e320c7988cca989729e406f49938da640144c986b2940f1cbc4da86d31439271e1d3871d0e321c7c397858b138e1db45038a1c915b22b47c690c91b86434215ec2bd1d26366a622c5430da63a62620c41314ed30a62308c1284b3096461b4c0f827a2f6a5ffc6cf0d8e2b5a5efc6c90d8e31e25edc90d038d2f0607280d313a92ebe6f69074974b19c440e4b8da07612bc16f8e7b0b1128c62ce81928d571aac36486cd14612dfe6e190b087630ec41d341e388da078a5bec0d5059d2dde1bc8e15043a2c4240ec72725151f0623687c1103927de9ba8fc907fd27667cd8a7693ab0dac6cd48fb946e27545128a2713ee28cc50888fb13b12dd697284a296e7123c25b4a53967e1c9c52988c3112642ec6648ceb0c4e337a5b0c73f0dd24d525a3ce1525112cfe3a5874d17c1294e461911d14a6224c8758ce696773884a1d874b121a3252588c71d15323852570c74b0e9a2f6a56fc74b0e9a2f7a56ec72f0bbe27ac88d8de8955729e441f8cb119f232147978b0d08262aaa56dd3ad1d6646cc85d846119512b562308876806f0de41fe83ff05f6431401b81d4957326544d389bf0b9226c255acfe505c12a9638c871f049e390a54ec4691c1e2a6ca2a84891e2613e254dc2dd096d23f62ed85d511f92a662669004952328d465685d719d512863a584a08a1f2aa451a8cad19be104c2874a67990a299c67c8a6d88c232c2535cf5d0d961b243638ae08d2b2aac6588ce317e228e434a8cee94cf2aac6588f8519c5296e36586cf19f1294e6758bed160e102c88e44598e3a1c7c25b8459050b0a1471e4a3f8e3212c424d8fa8947b114c2e041c38b8a070c2dd44d5962200c426a4a2b86220bf48eb4a0780b2025422489ea93f31b4c4e149eb9c2a3fe24e3d30f0b19270e30e84fe936b02542668d3c936703ec03c499386ae0bfa1ddc6b50d6e02544b943b793260eec1db8e46932739047324983a7ee074a4bec031004205a24bdcff50759016602c805b0759078e0f1896a922b1c7422c490b8c26181454d48f18226152a46fc3a5074e015c74d48d7a20a0eb22c0c6710b01229e6688c630c0631b2408c811181514c604185430a6121a65fa85d313f118e64ff85d31829072e60a85cb180d05c63c6846f0c723bec0b881011d02072a424cc5b0b963142408c5cb18311ffe3ff86150c0e28fa3ffca3d0c122b72326c64d17ee1824532475991ae299a351cf7d181518e62378b7c8ac7245430489b48a6f2a940ee8cd889e329bc0ee8c2488871ccc39a8c1a865b0384896917300260a24049805b089238cc2dc926e838f071c7b041f597f2118460440cb8e6a173c7b0408ba06e176c2ec8c088047032c0118b74809704dc3d04027a2122c3a011c023065a07d4013808b0196012c3df8f9c8117009c065802303ea0cb40258f9d004e032c01181f5065a012c7bd832d083a008c01393490115012e30087570eb61c942f5815d0b22116c0258a5b227622440c48a52809740bc319804a865b07d40658027065a110c951860524c1110e7748a510c2a3fcca25432d83ea008c065802716d61cd419692a30c2613c4528432d9f6a0ade528860924c10abe45b80b10a8e19b211cc35b0f09087e5b3861514a107d60658b710046009c11c85e50a6e087c0fa4217874a0ea43b7876502b205fc10b831883eb07d439286c10e92230c44982b70196110a0fac023004e08e42f28537056e07d410fc61916e507d601180cb004e101c5b48b6703ea439c515855116d907d62f2826d0c3605540e8821f214207d211cc537056e1d2406580270e4a4d2411c8b95171a40442a78747174a232c33a88bd065a0db415890b3156a43cc8264239847214dc9a482b70e92032c36082af1ec22da42e58b6a855f4d2401180cb004e1c94203856316d22dac5bb92948473032c5b880cb055e14dc9a482b700461d2401387250472230c44984428473101c04590e716d242845b58b67026e153c11c408b84da186c0aa9035043e0a6c862808b2749158e3ff82f71f4114de97382b72546008c06580270ac6512c30c85370b6b17942b7c543204514de360874916d61cd42e58f6109e2) (q (ReplayFast.packedGroup 6 0x2c121eeca7d06ee1c9411a88cb227e1d1c37e86fb0dfe1cd4460889110ba0ec409b83a905361a0c9f48cbe876329f42be8c0c846b223c42d88890e021d3457086831ac629c20e5c29b0d0630e20dbc725111e2224380874d0e922f943418bd10536357c486416994861b1c36781dd15e501663978023036e27cc1bc805926de3e8c8598de907b2008c39781b706f227cc02c8fa31bd23ae49a490b326de428409b829b16e229ac3a388cb273205a444790bb0d123cf47ed8b8282d3302c0828c2480b306dc75c82ad214227cc02c8e41046a06dc20a83791d72008c02c82b521423a3c39781cb1d9a05a41ff812929523dcc1ec41cb846a06dc1bc8eb9004627cc850813705362dc453587250e5e25bc6f48a7b18da072c3a583b1118643247c690d10ce2338454843b1912642ec4084235836e3ae4156805913e6428472081b71d72428409b829b16e229ac1bc8415115a08d453d8b3b141108d60db8b71115a3ae401189f3214204dc14d8a6b06f21054397896f1bd24d2453d8b3b263a30aa0dbc0590f1a008c39781b7083a186c1db81f51f7a2c24535872f158e2f549cc80de83eb10748598d39206906de01180590e4a0b5c56b82350e8a06dc5ea8491024241e431c8fcd0c1223141d883dd1f0607d44fe867126650ec65b585d313c907d61ee837313e106de02c82350b8e2b5c16b878d0e4a2f540a281f514120f6439f86371ee60a4436d87bd036e23a20fac2350b8e016401181f5076220420fac78d0e5e07d21d8c2d7046a2b5c392805917aa051446088910e8a31b4041867121760a6c1d843f393f613da1d8c7251182171c0e586b11d120db41d483a5026e1dc46c691c904a60ec4686823314a10ec65da85cb176d08d656b802300b20b5c11a8491024241e45ea89ed0c124e9c5b6423580b2008c5ea8ad705ae051406f89ed0c32393c5c941f5a01e427c3f58de91f0e1dc46278d3c82430ec411a815d0ede024c04a8c6f27e10166011812100b20fcc2cf8a6b146206d45108e3915d21c944608891011607d481a85d5053642ec60641b5836a037c5bd8c530e6e44fc18dc31b1195167e20e86211356333a1f9c023024201643cb8bd515ae0fcc46c8e390e8a1c9453e82d71182224426c859f1ff6251c1b98949040230d46188c230aa21a624a4cc0712ba25846069179217644940248b5a928f2ed41008bba8b3f008c39f84d905ae1c944f48b8f010645e485d829b140e1d947eb82910c4a2bdc4a382010ada2e642cf8a58928f01245c48a55156625244a3844f16b70a742ac4af796b62d921f9cad705ae29f41f94ad58d963292561c6c715f61b3c2ea8aea95832b0436386cf15852b0656086cb17cd1e5e011812105ae01645358a791442312c3a287f31c723fec3cb8ad503ea175457b837316d107d661a8c3103ea28ea57bc7250eba208446088910baa301c6068c1103ba42ec29983f1061642b256ad08517e51e5e3928bb90f2e2efc5e18ad5176928863a5874d0df62b845e78bc901a22f620dac74d0df62ed45d98d81177901a65df8bb5176e2ecc5de84df177501660118121036a107430f81631cc601a46b683a700b234da434cce50d962bda0dac1b50046048410382d720f223fc56b8ff317aa1c944f688c110d2171c6448efb020218e47e6854d026e19c4686844f046619245b741b5804604840da894d0a1705742f0850b13af1dc41d682ad138d21a65db80cb177506d60118121036a1cfc43485c70aba29ac16b80230e4a28249798bc70e9a230c4498f8f1f9a277422d90990b120f042e1872f0eda1dc450e866f0e3a4f5440e486994d60b5c50492f303761d341f9cf610e664f9a0ddcbb9177e0fcc5d941b594d6008c09082d70e4a309c2e38a2d191227d483c92f3178e28843ae845b0fc618e443481bb026e06d42c688f920f506ee0ee8233041206ec04c89d6984f29ac16b92f313da2f563a5874d177128869798bc70e9a28ec5108c30978f2eec2ed89f093eb1d2c3a689f50ba62f525b8c0230e5e10541db812094e31d2c381857d179d28166138c0d140a192c5384ac78f1a008c2038f8b05ae3cb488083b70c362b1c6e18b098b8e1fac1ec4a31978e3cb48808999158d13d63a589fe87e71d2c27a43b78da639fa090c379082a27cc3978121139642cc9b78eb921423e8c1568a31026e37a40bd85f1076e4d2435887a116110ede574905b068a467c3bc83f3076d28060f593668f830ad415689f300d211ac70d42c7882a27cc0b28eef0da61f02090ca0121e6428409b87370eb60de44f9872f058e0f7487a896f1dce37a48688121257a43c2500d0a1026e3ae415a82ad05360de44f9872f15ae23fc500896f1dce37a49a488d9222e4d2460c92bd1815280675c829b141228041ee8b6f1d362dc2500ceb9053610544f98a01140650ec2e7808b15ba27f274dc5db28752b5e56b86cb0d9e30f256bcad70d8e2b42620c55d127e3bbc8ba4a4b98822b6214bce8f052e08c6525830104613a3e2018cb704610966505825914ed0c060728301196d3a0e62385a715b13a06275845b13b92a4623092552559069e24581a68a1f2a442878b069cfb310c6018461247939ee30892d89cef02bc23488d496ff2dfc73b4cb787fa091c20148398daa20e25bfd1bd16fe32da52dca5b161a1b1c5814e6d8c3a3f12668ccd115b1) (ReplayFast.packedGroup 6 0xc40a8858b0ee227aa06cc06f052601640d1943521f21d042e383770e4a1cbc84890171d7205940a8876f0eca1dc43518093012a03644aa86b70d72065438d866f07a23bec2c4878114d6116c3dc8a2d1912262c75791d4852701640d1943500de171c1bb81e11dce057477583a90ede1dc414d82ad0b22162c2b0907b1c3225c42e3858b0e36024c35c8b0112aa164422d82d71d66062432641918f72199c0c882c284e7150c2348f3f153507067578ada81c731f466380e31955068e1398059034610549a641a3838201643a0827300de171c1bb872f0346007c00d801d004219ec4b587210ee2159c89b808a834707041398b0100de0a4c1ec8bdd0346037447e901d12d9068e02c806f06ee407c156829b2186053418187410b8e1cbc7d18e3b11ca08dc229866f249a068c31b863f0cd6285c0758a9b103a15145744293838201643a0827300de171c3978f391dd61dc4045913707b1070602c806f0b8e1d042138ef106ee09cc39781c1005600b406e867b0e42159c80e8d610525070602c81e11de20ddc181874104e601bc2e3846d00660ab41658d3d21223bdc1e983cf0eca1dc40e081bf04960dac08a80d70cda1e5e321834a88db016403785c70e82109c0f0837706061cbc01a844d08a611b41698ef707a60f3c46c824b0b0b37bc54d446d80b21d04397837700de171c21381e1006a114c1819091202e1dc47b288d9046e521a213c377029216141d443038e8210dc7af427380b209cc75c874108620b4c8ee427380de01641bb872f060611b414d87971bd209cc2cf8fa314d626244818955132e19c440e91010bb223e2139c05900de171c4248029019e036486982730ee2109c045484980b201bc15682b50e82171c1bb872f11ca383438d818f0b7e18dc045479780de0c0c8ca446d860601bc2e3805906ee405c80f87650ee20f6404580890c6e1ee2181c06f00b211b418182d303890c0e02c806f03c211b4156879702920e8c14d8ef105ae1d041bb872f122e00b44aa89950606159c485872114d62624337881d198221244ce88631359245e3a085c7046a00d44b9876d08ae0b4c1e78ed30d761e0443c88d88f2f0a6c77882d70e82171c1bb872f1dd61dbc2c28235012602544aa83bb0d7219bc3cb871b213a1e0495c4797932a393c5358989103a20422c2c1831dca0b440e9446d83c23bc43a085c706ee1cbc848901702921dbc236909d038a062c1658e87046a0eec04a87811d461ae2236c7410ac626542368e4f1311158e4b982350e4200cc753446d85ae1c940498095019e036c4aa899507761ae41b58e4f0db619bc0e082bb06061ccc349892310fe2312181c99f0b9626ba0e0c3d303820b8211ac973006a115c35986b90dd60bfa0d4c7710ede11b433d80350e4216149f2406f80de01641bb872f035227cc20a90a11dce06dc83741a980b21d04037943506ee1cbc0d4830305360ab415a85631bda1c843378b01046a41b4456849111fd158e580802d0cf608d489e8563122e19c445646fda0f6239ca3c8edb1cb90c0e02c874106ee06a4181806f0e5e424437e802b005a023c06780db0cf60dac39085831c4e247a37ec1a900b201bca1a901716020b5c4a486fd1f2a1e5a37ec2d70c9a1bf24a4d09102ba05440b290170e8250d41bb872f08da3bbc1658ff3079511b63b7846d08ae270c03090568dfb2f743b88b010e4a23047b088910dfa110c681868083532b5c0d4829b00b201bca1a82351292158c9708917922e18244db494980b206a414d8949046a180415a82ad00de50d43a083770e5e1a8c6f6815128f219bc9d1906d115b22b4341494983520ad4156805900de50d41bb872f02ba04847758771107720ec0678ab690771d046f688e71c76060c41d83d1087207c24a3c7350e6632fa456c89311a2110c3a347eb88863d820d4c05900de50d41bb872f2122405c0b2815102ba1dbc3b886a30126025435c81a90cde158c3f5913f12ed1fae465888f0d02116c9f2864c8d471d044b987210a6f52641658dec83530b5c0d4913f0e8e110c6f489770fe906a639288cb17aa2222037c05906ee01bc80f82ad083a3bc439781a913e63c440dbc741269a4c9c2188de91bc106a603781a91602167c53541a980b20ddc037901f053614dc2cf81b70d461fac39981a90c0a30323f5c747274a232c44790bb19ba18146544537846a14dc9708fde846b08d4796879795c23d843998c38846b08d437e86fb0e663cac40e42358e8e445c465888f0469167e20e872f076e167a29bcc970c0a184463141b7836e232c89f874718723cac5f586fd103906de44781b7046b3e2c79690eb1e5501be02c816915ae01bc02c82d7028a1c9411a88cb227e1d1c37d88c110ba28121eecba91dfe486a0e5c6710d2501be02c806f02d3105423e406f80b207841ee81cb14d62b0430c806f11961e5a037ca6b0d7a216c437816900de1b2c6528cd90a6e1faa037cae715e229048c681dd08b6417c25c806e82d321bc42d86bd0d8e1b3c0b48aeb15e61fae82f918d0972116c03747bd80c213da0e5c7bd07ba0b5c02c8725227e1d1c37e86fb0dfe1cd40d481cb0c12181454541cb9182224442e81cb2122405c09b87710afa322c4cf867c8f7b0b5c02c87251196051411a43dd85ae016456b83dc8f2f44fc3cb8cf10d962bfa3cbc6c70d9e)))) (q (q (ReplayFast.packedGroup 6 0x16409b898710471ab4a488e41026508ee02c80cf026e261c9fd86ad292204cc1d287710eca1dbc0a8816512e64fec397823b046a1c84019844b0b0625d441c88790d660be431e9013104637bc04084b690730eec40dcf6d0d7108ee38b87650ede05440b289731c82423c01984a704762f2a067d3fb0752033c3ffd2b300b2000a067c3a9074e1dc43b282b5055a0a6c9fd82d7019e29ac02c8b3f262e016461f8c95103a116c33889c51ba1033e49d84a709562ebc067888a8acf1e342b347b3857e08c2373ca6716190c0618083111d921b9c0f74791967e399c61f8a0b16f2310c6018c13178a30b461b84610ce21cec1b985510bae17d2373c56522810ec632d83b11891000e0018a0a89e3388c27846ab8d0e43a43388cfa8cf71cec338854f1f550a4674f8290877b28e45088a35144a289c5178a370aa6189c43d42cf8aa6449211cc2cf077a08e22ffca4b15b229dc5bc8c0318422f143268c2d0bfe311a001cad914ee300c0018c12826709dc9788a4b026506066238c031842096461b8181185919ae3a6874917dd16fe6248c3f1d06310a148c29104821e1a2b3d01d201e18dc0738fce8a2f30b4609813f186d04ce0998ad889e31d2c380870318d2336c5488c98896b282c5bc8c21185a127e62f8c3682eb09dc3938cc3208a28cc0ba8baa88b30bfc76980e501d21bac46343c9a69e2dda1d8cc3f1cfa304a149c2ff1da63b5c07280e9118d091ea3192510f09087661f91951886300c2c08c12826729dc6018259026507c6010801f0dd61ba417f84d10d71078e35a86b70cee1342034c1f1048e09243c3405980b206ac01186d51236106c1588069074a20940f181591a7a26d4588821d063e11a448a849b09f108760f180830525078e02c83c906ce01a422c841b05620e941be87190e3e209475c872f0356008c36a8e7f211a246c16f81e312f6235c0568331043a127c6f285bf147e3f1c7e483b10a01127e53e8277026e4d240bd944d0e8e2f5409688cb21ca280c42d87eb0d8e286210ec5f10962127c6f284f90b8a49447e4851683c701a402c841b05620e941be837b104a06ac01186d512361874835821d03c613343c843c980d2116402c841b05620e9438f88250356008c36a8333052602b425784b507923fd222cc72f00b206ac01186d5083639fc158908d1236037e05780e11a760d9c17980df12561334234880281bf18844bf919280d3037c02c81ab0e5e008c36a841b00d2263415883a50e3a246c7d3846d104a057c7319035026e122c88d85c7096a2ba414983611ce61904552905d0db6282422c86f3116622d442d88cd0e8e1bfc2be937e852701640d58023056220f441c40df80b206ac39780230daa106c034898d0562398c81a817b26920e94412813706da3ae439287471196232442d8a2115d21ac482090b51f9901a6278805908360ac41d2871d0e321c7c41281ab00461b5448d806901be056469e846d1ce619043d940df80b206ac15880230daa246c278836706d201a40da8eb90526022c5108a7916fe037c22cc56714110a4e02c841b05620e941bd88250356008c36a891b0377059456e41b588360e9438f82c280d301640d580230daa0ac420d882509e20da4059833105c604dc1d2836d1d7219ac0da815d11b228849a48b7f0e8e372c465881b10b621bc03483f1037630ac14981af03ba2a320ddca790d921b1ca5f8c6b1512502463041b58cd609dc02c88250356513427882b11d720b7c0dd85f102f604b45bf86ab036906ee27882df0cd609dc02c88250356513401186d50562106c1b4836706c20e941bd871d1d72246c392816513d63edc0dd85c7145a27d46449049025a116436390e528aa222435988b30db6099a0ddd3490e8e232c877907914122f5497981bb1ec20fbc3648f83170119ae02c84f108360ac41d2871d0e3220940d580230daa246c33581591a7a11b4739863d04d2470416f85ef171519ae39780590356008c36a841b1f7618041da82b11d7246545bf8a0917aa279c2b3c6ab0d922d9a278c0590356008c36a841b05620ccc628883888db133c37486b28797035c5b943b18ec6523a1b5c6d511d61ae435a80211ed90b0e3c6900f0bc62d847f0429399ca1b34638423b8ef650cc359421d82ca3b1c77740c98e8e232c42d888f274a42ec6628c7b019232a20d4c74107963b6c76a41a38e4a236c7b088610dfe1ccc1d840d98cf648c2037c973043a00d202cc29300b2068ca1a806f0b8e0ddc392872f0e820364248913d0cde08ec14d82ad056a06a462082c314d628a40b48e3b05ae2f747ab9049026e1d7440e846c83531244531895505ae3fcc535898b103a06a211dc1a300b20ddc06c913d0cde15742488293286a01bc2e387250e5e424480b8eb9026e05940a884070ee2162422d836b12921a8c5358bdd047623bc340875d08db1f8c5de84f10dcd08ee5ee888d112622644618905114e22bc540823b0ffd0dae39289551fe629ac4c588c111221a040d4c9010bb626ea06cc05906ee1d0414981a301b206a41b582d329310dae3a08edb06d506a606c806f052601640d1943506ee1d042e3872f2122405c75c816502a21dc497c82cb0352243c0a881650e5e00d42268e2081b301bc149805903461d042e3837701b20ab415a82c300520dae16992f885870ddc39786a31bda) (q (ReplayFast.packedGroup 6 0x4dc06c800303ea2122087c41d074e0eb415a83c881b33ef40014037867e2bf2001c0031d720ab44f990a1056a00dc11b837927f610541188e8f026e4acc02c872f1bd24a2469e8ed71ee606a201bc10f01b2188c3b680031d720ab41bc93fb214210541188e8f13e6016423e81f112de020c2f78c870cee00dc7f691c908da01f4704410f81b2000c1bc93fb00b2292c20a90a11d1e0b8c75c8137053604cc278865b0ffa1ab408788c311b62aac782889310c243ac14841338e5e000c75c82ad06f24fec85084150462036474782fb13e601647dd86a90d4e07c44b78a130912150431d852c81b30164001837927f63ae435690a1055a04dc95982b513e63b9c06c410f8cb61ab413e8c79154e043c58140d9975e04ca018c7271f85000e018800303564fec1bd871f104a106c158873f00b2261c06c808302b234f424581c30c7e190473982e11ce208e43b088ea81b3016401881ab000603642b38791034f20949fd841b056206ac02c944702ca261c89340d980624fec38e871f104a106c15881ab00061cfc36a836b123639c417780d90106056469e82e10916069a06cc0310daa246c0d5841b27f61c74158836b1ce20bbc001873f104a036402c837b0e5e25f440782e106d206d43c841a786d237940e140d986f6511c0dd403180b2036401892f10b7d036601880030e5e03641bb8de9034e06f40ac81491dee04c41658d61006906f606c803100b2069ca488137035329ac09941a780061cbc1bb8de906061cfc02c90911dd60ab415a83230ede1d945b0806909a2261c35c87dd0069036601882d700b2036453c829282531c0441e40d980061cfc02c872f0a1615742ef80d902a205941e0898712e6122c5a340d98bbe275c9d1403180061e3424886370062159c80e8c9d0cb210ac9158e5f284e434a018c003092201648078f7306ba18dc3c68b6100620ddc04485e3130e03ac5c981bd0ee23bac86988df02523d62018c003201e3dcc1ae86370f1a3e1c3e980d304962e4c2f181a705861dc4a18856512d5000e0d48003006205740ac805901b206ac158841b27f60dec4c382bd0e321e341fa823911d61db404190a90741036602c80030062057415e80310352000c0ae815900b21cbc06c83770e820c0c0448011010617bc1d08def08ee12dc3b884531a79036606c81a9800600c40ae8059057a06a436a93fb0e3a0dec00180310292056448d803508da06ac158841b11d639c438c80830bde0b8473982690c7a2e2c8e042919986329c85c8ce68353000c018815d00b205240ac872f03520ddc3a08303130e158c3b683a1057906a60d480030062057409041a9800600c40ae865b00b21ab459f87fd05ae04dc61f81a905360a445d28f04869729b46424291967e1ff416b827d91b6230c43088930d0e1c1c338857f195906a62f7878d010605240ac81a9074a1c641bd8bc104723fb48e482e100fa43b481e87848353020c3b787711c9606a41dd86eb0dd227540158a128353024c738897304f9065e32d866b15c6231446188991126065c3558f0521d633fc64291b91961065e67b8cf919e60a4408640318006065c3a0837706063bac3b880590062209400883a103c24244156839f0eca0a6c16b81a90b8e425c79d8e9f06950e862f78f64873f209402c80110df90e764c982e59852300a148c2e519ed08d62928782832f00c40cb412180b20af2018c003006220940908eeb0ede4244156829b05221cbc3a0800303c20ddc16b80590352171c55c8427046906a659f865b14f229ac0d4839d19ce336c3138cc285231cbc41280310e823bac001876f21220ab40f0837700b217bc2138987046904860908eeb0ee2424415681e106ee1cbc41d41819e760a42018c059030200c415e439d98f22fa467c8ce70e9a447a15ecc3f1886300c6108c3709be304a149cb3f076108ee6648cad0b9233aa0d4c6ad0cb6230c449823b035243ac782427d9c7a0b8211dc6ad0dcd06a632d8eb08063000c0c088250352020c84b8e6b04e209a4042898303361dbc3b8802f00620df47d983a904be08ec38a829310f21adc31d86eb142508ee29486b30dd616120d4c5ef000506060018121129900464e4891912b2249c4c889571371000e008800300b206041de4197904a036602c85fe80230044001872f032e0ddc3a081a9059608ec4be80d88477065c0d5801100b208ec848419780b200440cb81f1826e08720cbc059000620942ff401180b200449fd871f06f6261c83a40118006016439786d900220ed40b2839f130e17fc0d482cb175d004630b800300b200441bb90910e820ab415a89870df9004602c800311f6185c3c6893b0bd2390c2548010819f185c3c683a904fa0dec15e40038006065c4314003904a065c3ff80cf06f61c644128459032e1c7402c83ad0ede1ad40f880b90005065e067872f073a0e841cf88230daa0ed402c837706fa065c0ba8277167e1c7c6248bdf1116171c5058b8d0259222e53b8c03178a096461b840d1335208e1ce8059019e04dc4c3837b10450e7602c80cf06f61c7438c871f104a0b5c22c86ad11160a6c1ce89c70b8e516c98b8c3f18920964529488b8e5e0eb43b78771143a1ad413e86e922a908ee9598002819f033c11d8863826e212602c821c907b1d2c3a6870315c22f245488bce8477033c9fd823b055a) (ReplayFast.packedGroup 6 0x6ac02c944d04ee312461f86c700de03044bd85f102f601340968b3f21ca289447a8a1a80df01640d58c49187e51340ba80030dae246c18484d9071615a4777843d178a01bc505840d13b101be97a8b3f0d8e049c461875d11b6224c4108875038627740248465106a1fb4153828307e229dc0ee8c2c80d3000c02c872f00d201bc39f84e1021e0ddc0e281e103160b2c9f481370292296c32d8151027e08dc01a85e7147904fe3ac8919134e25644dc813f137d054630c85b4821f0164034800300de1384067810f14b6196c09b815102ab030428b8a7682a301645e2410f80d2000c03784e100b2033c06082d714b6196c087829b024f2cfc0a8410f8e7e0ea41d6837b0eca08e473480830faa044417040cf8bca049a037c0cf06ee0c0c3a0806905ae000c02c8b3f032204dc0ae875914b6196c46188db112621d4037829b021e03640aa81bd038643ac41f41558c3206ea037c059167e01a40c8815d019e1d040a4865b05ae1d6452d88db10ea230442e813703c20ddc181872f202e1dbc0aa806f037a070c0c0816302fe2dd409f8ab9107e2bf42b1816480df405c3b8805902ba1d6409b837706061d040d4845b00de269c1d041a9842e000a0aac771026e25641d081548323016459f80cf06ee0c0c3a0806905ae3bac84887710536296c0d4865b0eb2230c46d889310ea043c0dd81bd0322070e5548cc919be502467541bd954e336c661940919cd06ee0dd90bb138a0e820ddc9c1074106a6034818900050546461889302a106468758c48821f2fb45f490eb17e1033e02c80cf021e04dc62487590cb62cfc16b8ad914ee30fc5bc8c4318422f146098ce1185a0dcc17381dd15ea1f8c4108425041106065478a9321722a8a0bfccb5217233520b1cc9119325024651415597a62f5c85c8be2821f016406787590cb62cfc52d82d71186224c087829b02a331244838c3e821f043c03483ad07521d9438c837b06fa06040418bc11b2d043e02c80cf0eb22cfc52d806905ae000c30c878d021e0a6c15a85430bde0c6433192cd0c7609cc2478a9b08b63252087c0030c320eb41d4876f06f60df42a181631c961f0c2388e18819f01a4103800280df4b942bf406982a2043c067874106ee000c02c872f02aa0a6c15682b5035218643c6866900d20edc727806f07461f74472415580b205443ac8b3f0cb6296c08780cf06ee0c0c3a082d700061cbc848901703e625f43b787650ee2055434a850f187e236c91e87e108b64f946cd817f220e3ce20bfc277026e1d641818b6102fe15140408117012e29dc12c820a82ff03ac6f284391add055631b85e3032105460c9810f85ae0164087829b14b605fc001861d021e0ad415680cf0e820ddc397846f037605440aa876100e64f9470f4155821e033c001805902aa11bc0dd872f07464bd473685be82ab043c15a8155000506ee30e8eeb0ede3992087c0cf06ee0c0c00180590e5e424480b876f0eca1dc40dd897d14b604dc3a082d7167e3a9c390866f189206f40bd810e837b30fc16b865b0eb22cfc75791d508b64f940448e130eb230fc59f865b026e0b5c75791d508b63a6445b9069021f1d6408741bb80b2033c0018987129106d630482328353196c52d82d7167e1d6434a8c3f0a1e065e9f088c0819f065c02c8003019e06a432d8a5b05ae06d45058c370bae304a0dac0c1167e236c4308a771416304c3258c2c8353178c0934197819e064e7f9800282cb169c67640cf819e016461f8ad905ae2cfc97a92e910ce12d2067c05914b60b5c0678165053605fe32d8b3f187e1d646248eaf120d059600180cf0f1a18642a18e4702c60afc4be8165188a13e426b8eab1e9905963cd8b4d00a20b845be80b082c71e3400183ad07521dbc38c837b02fe08e43cd82e1020e40f48138784819f000c06782b502ab17a40aa8100819f000c067815982ca05563c6861908de17a40b882af188904ce97a85be824f1864827412194ee282c09e8c1281b3196c5ba88c3195a329c3bf8cb08007000c06c90a1029a3ae415a82ad06f242cc9fd89f31f46107439789cb036e064c090873f046e37a422983110c6e1712090c00301b20de485990a100b204dc9b7821c821f2dd460940d98006043c41282b11cc627bc0d580d900b21e4409b85670439043e06c8003083a0164668810f024250d480b8e670536065a090c10f00b2334406c8121053604cc0938fd10005049e090829b021e016406c8cd10006049c859871f1cae04ce7338196824f016406c866b19a24cbc0018c3f0e4e3ef4733817b0739048608780d9000610741d683a5206a057c38f8719024e04847d1911b091612ac26a8914824f01640018e631cce10741d2836d206a0364335817b187e2de46218c03184219ec609412180b2261a087c0d90006107439786d91319036600180d903560ac44f780031cc6048206cc00301b2107402c872f021e0ddc80b8de9055a261c788410f824e000c0878155024301640908790821f000c20e80d9074e0df41d682b5021e1db4397873f0ec61c7c38e8a1d048e0eec37590c3024e048402c8791130e3e8c2368fa4824f000c0b1861f021d0486001861b083a1cbc06c80590f1a263439f8f730c6e2d8436a86eb0d4a261c0878931024e39340af8e550cc1036609980d9024104ce001861b0e5e10744c686d5021e))) (q (ReplayFast.packedGroup 6 0x157499887630ee239e210fc0030046087c93b801d23f10f060018a46843f000c34e86cd043e4efc97986df00461c9420a83db01060f9c29983c10daa007420d8b5e8783000c34e83db07ce14cc528894313324a8c3668ab105420f5c6c780b707811056001821f277e1a7497986cd0dbe008c392808307ce14cc20a8aad0daa007458c841b8e9a032c856840d06c2006455a441580064efc1f38a47125e266495186cd082a0f5e29980030dbe17b404180230e4a236c06590ad226a2144206836108b616bc84c82e1266212e434f8e710ff50c065ea801d15990af66088bb5057a2b2210fc00300460f9c36f869d0d8e0f5c30b85eb0836250c1ed821f14a212446c6849d00fa060404189d1239204dc0ad814b04a63fa44148ab105420264180441b80061a747cc80030dbe0f5c2f5861707ce1a742488d8d093a01f404189d1239204dc0ad814b04a61b7c30b85eb1b1a1b1c0118725125e291c0c08fe910522ab404c820b0fc61d7420ac74b16490f5e001869d254629ec1eb440d89de2c8a1ebc00307ae0fd63a5926087af000c392814d17410f261ed8b8687830a846a243bd84aa3cca1dac2a128710ec63928edf09f61bec76543a58ce205340a083a4875b11840f942c78aa60b1a1d4c2a122e2207422d870925ae24ea1d3c41111d10e963818a9087470d64170439f8c2e1cb4001908f0b221c5c38f85612762059c03d84b686cb19e41b2439d8e761b921bec75112190dee396935e86ef19dc236436b8cee2a621abc55f127d0d1e02f895e867f1d2c80d43238d9250ba18dc5eb08810c1e3938876860310443ed41e58e4e079217bc6211c9106962e681a485cf000c7e942d78e4e2bd2163c40d089d02fe31080be844f089c32142c385ea191c8ef42bf8aa6334a0d5c6d520523194102860d03da14cc1b086db066620a404b80a90a7e13a46f684b908b61acca3f814f12e5007617a88ed003a008415f871d0356422a15fc0c710aa134215ece95040901fe2a4807f10850ad620c93248563497c59642ad86361d1a153c437059a4142114c78d1ca208a214bd33f1ec20a4e203847d23f10a463a0837f0862454c1eb8e9d03060d5c6fc40b380a202ca13bc55d0bc2238213ac2cb0c5109ce640844304d247e453d933f1ec109a620b847c83e71c940f988cb0e8e1bec57c41f390b607ca124cf610e8e1d244658b2d10b629cc7a090de848f1e3480e86370cb210aa119c5e902a908c60b781d6843b0f1c170421789563912109c74b0e9a2d8a104c2fd1c35081e25784ab03ae401c70e41f5849203aa0cdc1d703a608fc0cd41f39f122222059c8eb0166035418341918322254402980b483e3383c28041e78f3622dca24400b94b6002c56181e70baa2b520f3ca5b00162b0c2ea8ae683c32f3425d8be0838b071439041c383861e0a072c74101ca10e474e41c5853237b20e1c0d326ad06f63b887650ede024c27f850124a2383c21c9152837731e466d84bb19ed06de74b917a835737240f741a99806311c25d8c2c834f457c109878683272f8c5e985c917ad064613a938483031bac37480ea82ff09b418c4175a53a49920b8cc7d0d9a33c2068cbb3176a2eec0688bbc82d31b243638bfa82cb17a40b8416383ba154c1a341598aae20ba0aacdef0cd904860908c7282a34a5c653414d88c24aa20a4cb6b28122d7a09fc13f172e1ce45d6413f8e761cf466441338042404a096ccb9193d049e6658ced0b9232ba090c5c918b903fe3a5874d157d036654a8a0e80b3328c2308c72809b18843db400b95f621a2001c04d082a000c0d5837913e61cbc00590b3036e3e8a005c04d02d2000e026837927f6000c02c862101b2013400590530621002e1bc90b30c4210544f9872f0da60edc6f48345001638346fa8a00801727cc00581e7029a24ac51582fd0ef20eea02cc04d27de03640268379082a27cc397805912de0e9c6f48297273d016602c8a5b14960364026841500061cbc07f8127076e03045058c37182630b409085d70941049e1bc841500061cbc093812d055a0c02096c379082a1ecc00541278c3219a207fc19301b301341bc93fb009a03fc02c80d900060bdc61f40ff809a0de49fd80fe821f47d4360921681ff03640268379082a27cc07f896f074e00cc11840ff81fe03640268379082a1ecc09340ff80b2036409980d9009a0de420a80ff055a08c409340ff809a000c0ac800a81b301341bc80d921661cbc0018415076e03fc2f889cb13e6043c15a8127029a37d44b98cb31539049e850804c821f0de485980ff02f601640058137013a304c61692e50afa21644328a0b16f2127c61040ff86f21f0407f40d9809a4fbc001804d06f210541d2829b074e04dc02c8a5b14961cbc1db810f0182196c616874b01b2236c461883f10c2224c4838290821f000c026841506f211bc093810f05ea3a3a093c9f3001618c48c885611c19043e20a8379058e037e17e8e8e809b043c026800301be049c4f79086824f016406f810f182630b430285be81bf013420e80030e5e0edc2cf8621083a26ac15889ef211a037a087c00317360132037c7411edd01a622b84fe809b000c02c872f00d2106c41286d7026e39fc02681a700dd01360018825026e0164026820700df196c61f806f02aa2f12037c6c718910136412813727f60dec1b6841b0562) (q (ReplayFast.packedGroup 6 0x84c39b83db0e8e232c44783f507de0dce0fd86d105360dca1f7c3c10006033c9df860b16320fbc1f343f58006033c9df82130e6e1d1c46583db07824a8c30582c3955a0fd475f421380064a8c01180cb04260b0c209c1fb0da20a6c89f88cb111e0dce87583e68587000c06793bf0c160ade93b8ab10d9e50e4150926116260dca109c003019e4efc95191f907ce1b1c1098664819f000c96180230196186406785c71b1a0adc248849d00fa18642378189188a14c498f42b78c32000c96180232546393c2e5867d0819033e00192c30196186415b83db125e008c93083c10c121cdc067874b0f1a1b4c161800324ee130455642b78196008c00182b7019e49843c6861925861b4c727867d081a1cd41b982c3882e0b0c83b84330e1a0e821b9c74b000649dc20940cf8006498420a83db07822c6430483730006032c93092c3019e10342a9873523f21d2c368869907cd105600180cb2586033c206873523f249843a582b70f920f9a209c4c115610fc636981810f8d0efe7f9840c8493092489243bd8bd619b21d2c61d0bda3c5a0fdc6d3082e0bd40fd80ad014e0dac0478e0b174e32dc701818109961ada0a4cb6d0292294219ec6711c61096e17e8ba684ab150c30c846f179617a4847893b0cda115445b84f881ff1c9c4449115088e0a8407f41c78c1e180c52b40cb8006512c91280cb00c60f6c20886150d9a0a6c5d08671103a1d2c5b640cba586008c91286150d9a018c14d8929125a2c3c497873704aa096c9df83e70a66071c95591f901960acc2e78ba1081a42ec041888f13a622cca4989a284ab2c3c39b8023244a1b34031829b04aa101c95586d5088a2e84930920b0ce242ec2a88267111a1d54206887f07660efc7b94255a44a185403181c78d9a0a6c5d08671103a1d2c29340cb882618543a388d111a61e7c44381ed040a13eca27833d0779018e0318bfb00060e940e3806304aa29fc5378c19185e3b6420a80ca86cb0e141b24255838e018c5378c191db2095495b83f118761d046128553085611fc5de442b8e4a326a1f8c1c700c6306439a8f95074a0fc4213cf61082b1d2c61243f192e2204430b843c874b1b240318c3c84ab018c97341c78006071c2ae806312e2095401192b70bf24fa4252848b0296384401a830185963bda12ac063038e25c412a92e70bf215749f484a50916052c3fa425580c64ada0e3c00300c62ca47ca8a6f1db2095461d86c300464adc3a48c0b0282071c1238e3884ab018c59483df140609546ef92e684ab018c5948a6f1db23e5460583df140605044b88bbd0e9a4b9c10f8e39038e1b2461e421f8316179403e878d0849018e0318407043e405c12a40b3816641fa133c73509cd09560318293043d018e001864d00c506d644788b304cd018e12a8063088606d45fc8bf50b9e30043638f610e962fda12ac1b500c6256c78d821f010604c49f48e611e76095409b810597e62fe45fe8bf70baa1ccc08241b580c6256c78d821f036a185c04187410f1a113a0dac1b500c6110c14b42bd8b964c7214bca6517e62c7c5fa86b102822bba0dac0631e36087c3eb80631e36087c0c585e500fa04c40da93e884930e3c40e41b5a78210b400d802902dd018e20a92f30006087c20a81b50492018c3668725052e1d1415e85cf1646306c180874b18290c063388a690bda530c40e845b05420e3c5659125182a153425285890eda1dc4475847d05c6263c5db42bd964e305c61882bd0e96308a15ec671103a0e3c892855318450a5e10f8415036a018c04182490bda067436683af28720af415087eb0e961bec1808296857b0f8459181c9102e1cd469887a9096600fc03b42498d9a236412d83ad2872302460282a10e6a032c3a382490e9a23443cf82bc836b087c20a80630262020c9f48e611e7635840da82558bf242044e9815b0916381c117c82b006906d610f8063082a4fa409b813104a61b3439282550e8a1fcc117825b074a26646068c070ce21d2c0da881d01a20a841bf843122be3fea1d2cc09074a30c212dcb2713322c8212ac21f00c6105409882530d9a0eb460483b11821072659380cb1645018e001841508a6018c9a2842700c7087c20a84531e6a19c439989991e961c2c36683af0e4a177c22b842b0bb623dc47989ff0e9607243ae94c3103a083c44e882108b6118c22e838f053e069c89289f10ab60774a0381b507e21e54031884104aa096c76786e10d25115e20d8f6088a74a0c593442b93b6176c59344158c9a087c20a842b1cea1f5c30b878d0e821b342218083059e113e1d08441886e0b348a9835105c10b3e4b38a6312ee254c4b4892f17aa0dc4167443d8f1a1d041d080d5084910ae20a821f00061e3424887410b36185c3668725084e171c31c88790e9618ec44488c51e6a22cc44c94c310820c8c22d82b1073e152421244278d9a1fac20dc74b0fe1105620a841b043d1096044874103021e0c8a9863b1e3d106e392841b083b000c3668443083a2c84606867118221ac4603874b103a0e3c34c441d8d9a1c941d685cb164629a41d28c1a8837062c2f2807d048e109420e814d083510966f58bd4883725dc20d441d92c6106e04481811ee510560018f4b0e161b3439283ad0bb2276c1d28f3487af11842bf41a788621d041bf933107ae42643b181a687af1cb4218874106fe) (ReplayFast.packedGroup 6 0x116410b80e908820c0c269849b122a1f3a036c443009a00b439388d90e8e232c447885b029201b436b80af019204ec1c983952176354c60d413b9ec250e41cb837c819318846068963176a45e41bf89cb08b60c0c0f8406d888623643a387271196052406884430e8e233420f8727264a0bd4064933f07262302026c04d005a000c036813b0d8e2104053c269014d04ee036804d027609a630c85e30add04ee0368019009a00b4001872714fa029c7a5870b1e6a114c39985d50e8e232c15480e308fa2c62071c2e908222f6a053c0190dae000c09893e91ac23cec02e82d505a60ccc195908d1d0a3824506405d8262020c02e90511c020b82036c04d005a000c22180e30c32029c3ab86c7108217bc298845b1eb61d1c465885b02762d24526806d1685071e36b81c7059a09ca053c0e3000601340168269059a186422186d70f1a029c139c78d0e82150c30c85ef0742198c0478e4f099109a6071804d005a186400184430dae1e340e380a79e96166c38588411e6a0f64309874711962344851879f08b623541ee80a7084a0ac20e3c0890f1a1d042a186190dae17bc0418ee5063214c4331827108d218ec0d58441033237fc75241ab8dae0aac71987cf011e3a92071c003005a236422187471196216c0718a7d0d8e04ec59740e38006110c01688d90e8e232c44780e304d229f40d541c1886247720d5d1f911b21d1c465885b1ec21d342238397176e2eec85c8bb4827729d460f90211821038e85d9009153e50e2026c02d00c60b6c16982dd00c60a6c0018c4d14f60134071805d1e6a19c46f5829281c7000c22180e31e963c6c1ec8d8081c701340018a7b00c60aac0718a9712b647e420e40e38bde018c09d8a7b189a018c14d878d011210f41398291267e31dc393881d11820704338885d01c504ee3b887630eda1d0423e8ee5237e075c13884251ab6319a026c003189a018c026805d015b3d2c78d899908a501763a1800327d23b948df404d94f6018c14d844311b2297ca1c402d815a187c01686d7056e11bc1ab93e507ea0132016c0ad005a017203dc0930fcd01760e1841f0006191462688411e6a3c6c338873308a614cc02e85c70bbe1d1c45688cb11a20a6c425879f03562ea4158405d80ba187c001810307020b2c155813b05621b7403d812f038e071203dc7170e2a162414c845b05c614ea02ec0a9056601ec239816100b90716017838105964be2081cf250205070e30f841f01064cb42f68e5702ae11cc235871b0e3e15849a78e170f9e0b2c14c82e1219643ec22a41bd9df60d2408041718d0a1a2433886c702e106d66f68486815b02b40da418d8dae187423793e5010617b40c4858906ae052c38d871f1e2a1f3c165827505c20c9c93f40ad8dae187423793e50e5a000c3a081c310823cd40de85c7096213dc28084b9014e02b490d82b10996133470883030d4603ac21c818c837b070c3a086d70c3a11bc9f28ff30e5a000c2c4835702021c6c38f85611daa0c0c0b387cf05aa02b484481fb065206f419941c38e821b5c30e846f27ca1cb404185ed031216241ab814b02b61c6c38f8f150f9e09d416581c524fe0c7c17041b58006313403182d305660a6c01692f3036a00640e18f350ce211f4149d1f917aa20720e1c5f902623bdc2458d611c2106d6001829300063134031829b005a4bcca1c81b51e6a4da433883df09ea20720dac02d00c60a6c97993ad189a50e416786d50b8e1d040da82d305b60acc155872d1dca119423184a71f261624a168763012625e47088377122a152c8e281c288cb018c14d92f3275a1d042f682b305561cb4a1c82cf0daa118c54d845b08d63acc01a826912a9118e22184790b86350438e86b30db61a4455e42cf983a173c61941b58ac2157c167402d8bd2000c01681950b36210479a834108b612bc239846b1976385c16582ab05c204ec1b082b10dba1b1c0da917886830654847893b0e2e1c6c38f85610abe05842419498832b020c242402d805a17a430b80031fe611bc77d810111aa14c41a0402d88c6018c169806305660aac001864d0bd212443c68bcb0c76065454b91f90059065604484910e82185c3968fe91bda16dc772945b032a500a016c29b005a2a5c4ad8955091e1b347468a9a88c7185c00184a70a864cc4847893b0e2e1c6c38f85610abe0b3c99681610b3614da167c0030886018c32687cf152e256c8fc86cd059d116630d826d1f5911562f681571bc5113e36984cd08d238da222c621015647f2216c2b905123f62215c2b9191e0b9a20ac1eb0805104e266803487eb0d5c310846f1df604041fa81611a760bcc6f643f585560acc77187ce8783301c3018c08825b323409643bf8a8a3bd21b9cdc307590b0e29285230f0508d60cc823482db49ac0b6927e856f12ac942425ba33e433c17e80348427054c9f141c788b6476a0a4c74d08122222067c25b0b71032e0658003019e4efc0a485d50b9e0efc95141498006008c06581490e6e1d1c465888f038e0dcc00180cf277e052439b8747119621bc1ed83c10426032c7f98b19081a502493041c78006033c9df81490e6e1d1c1ed83c10c1e0b0c46541498196084c00180cf0046071c15b841302910fbe3d7913e8293000c9df8ff3081a1cd43a388cb10de05220e3c1c7277d0ade00182b68427000c01180cb2546))))) (q (q (q (ReplayFast.packedGroup 6 0x476c9d1845b08d611cc0a783d50fea0ac2078c02108a600b410180f124ee1c2c307812b0d9e0476a1c82a116461cd422b40f1805a00840278df30406114c09586cf17aa1fc4301943905420722027c74106fe10646f340218006013c01080f10c3219f2078c02d023a49dc0108117008a164c0ce872714fa04c404193e90bce094c7308f3b026e017415d817917fe377c5ea82ff01fe068c46188db11361d1435f87f31ff6224c3f080f10396530c85d820b0a2a1f7c14d82c0826b4b541e0413383161d0c9f485e7028e054c01a823709161702027c02d0d360084022818b022e047493b806314f60a6c15c94390b8e013a08ec021010f062c043411787020c02043c2a70262179c9e0893c808b3fcc2ae85e11dd21cb40c5874300c6013c17340218006021c010819d005a0ebc04180450173186403680b588e211a470880b18e820c0c1d0406d8a8617bc30c83f3096e1d843f794550632198c27c81332599011622188d90e8e232c447885b10de01b45958b27125a2c8c556892907c22c8433890b90d9e20540588683008a117c14e8793023a3da4592406d888623643a388cb10b61c9c036874f0d9e2b245678ad3159642e4338854f072222f2036c7471196223c03690bb0d06411c6068c310e020802036c06d05424e42058c88f22f22d448514087805a2ffc0439277004218742f6818908de020c78e83571df6056c1c082cb0a9a1c6c7458511030e110c056902701620b8414d8289016a49fc3b0876f1d1e0c6c05c82cf0ce645ec9d6888d14923be448240b9a8724e9445740b58da6433c1ae81f0815b035c2a28b72810f4f0c010c003005a1a6c010808724ee018c53d829b28721d1420e8296810f0084043802d04da17bc04181d702a61d043c6851b08820c0c389842a810f000c221802d0d36236404387471196223c09a806d015a09cc63a40ad810e2364016869b055a12cc3a5821708c22cf2036c393054204ec564402180060084016806d015a018c30b85eb1fe206ac1c08287038502b630b826d02ae3ddc242406d804200b41d5842100c6185c2f58ff103560a1c1bf81c28043000c0108771005a01b4031932d08e606d4033c5ed01060b2c03382e080db17b401087710ede101c0168a6b0e4e0a6c7f8808308860ae401782cb051a0a240368157265a395c20c81d708b61534745826b02e2224c4688747001e2f741678eb303fa2cdc1b8935c801f0eec35c8525001d01b601682b905120a34019802f053620e40e8406782ae41c40eb87291d150086016806705360082033c06302ae187c9968e57271211ac239871b0e3e15846f680b505960a6410483108043020c2f6802d05b60b4c033806d03a6075c2ce80210c3e395c0c884311d1500860168a6b24ee4bcc0f78f3b04f2044c056802100b6123c54d40ad857200cc145848f096e116c5ea8eb280cf055c979802d14d649dc88a88b303a202b402b82b905120a341c08033017217b43a0804d264a0f4c033825f037e1aec36d8181022e14bc8c58c1f15be173c40e867119d109a67f980628427024c047832e841b1b1c308837284074d1422941d1a5e602b49d682ce83871d041d08437079d06ae30b81b482f30d3470093d2820b17e423e848b006a37b40824135a1762ff46c08c0c82534f0c0e141058706060c0a5806f026903461018746815b3134a1c40878eb61d5c3a8826880db061c0e882410799013621c8f20805b01b4026802d0006021c31080ad1e96166c4208f3501a22e4c22940d18d8e182c2ea913f1196234444790a30f3e12f485d40ad8dae18849f48131028e054c132826b01a200ac9f284a70d89021e20f8003010e186c78089251725021e00180ad083e000c9f48131026e051c0a9820d1d82099413580d112b6021c08289390b0224ca043c0d112b64fa409b808712c616044bb40d18bce062c06893c101d5041649b85d5126503463e6848b02f1021e3a28c4d20e61afc33893e9026e062c2f380830e861c9c9e0932715d2041409487d90a960344043840906e20fa40a694c30d320a9414f8963180e1174271855b1ce638b437c406d809a00b4001806d08863d2c4208f3507b2360436387470ce222b478d88cb11a20a6c447879f1d0101b6041804d083e00b4221806d0d7a1b1c6268f5b0c4202bc15b8747035630d46088203183d01b6041804d083e00b4001806d0c0209d436b80af056e0a4c0d5d12304da150c73b85311d4a401c10981aa8527110c46c874711962344447879f05262d4415490bb22f2182c14d845b09d62d4a149c8cb111e23243a887270526182c6188c170ce242ec2a7838f0f390a4e468879f1196223c6068293182109d603687510eb6110c026802d019209a646c82ac80db020c026841f04ea17bc30d912304da401c0eb815304d209d42f78083009a09b40eb8137000601b4221802d20561d1c465885b164236046a98b3284eb000c0368443009a107c01688d90e8e232c468888f0f3e09d436b80af0552428c22d82ab183e080c5a942ab89d60a6c85d8b2a85532d0c5a08293a17612f48bc42758886236459082739b022c7a10bc74b166901b6041804d083e01b42f7861b224609b480381d702a6085c134c6d7015e150c73b85311d4a06ae3628b0b035638443458eaa842f0134064c0830bde09b4803841f2246186c3c6851b087a) (ReplayFast.packedGroup 6 0x45c9f481310266179c10a8f3b00ba05e41698ddf021505be0028c131cce04ec09ec9dd14760f5444a874d0e0621842bd8127020a064a09dc005188504ae0828cae8253001462d8e670e4e33f4a6180b38e9a1d245f8810519fd01660168003000a29ac7339383016646c4338819f00b2377c59f93131039016600280b300b246c408acc211826137c60140b3800a000c9c18e6714d602cc6ef8b3f005102ce00280032706399c53580b3047620fc51d80e58e9630b2069cb5523e62d12059d3831cce022c38087030166034c343889510c215ec60940d3a356277444a88610af64bb45a240b399de33346428cb126b63c8c182408b8e4e230c460889310ba02cc4ee808a81672d7492c8cb0811732b492c8b5880e71d040e04067830e3c3a016c02d009b01340ad861701620e040d5404d8bd6185c9f887170e3e022443c83030c7603ac13894a4805b019c0ad814b005a01cc0c6800525e2000c92781370e4e316c02680e52682034c0198fe90eda1dc404580b281a700b400180050bda493c039818d25e2316c3938067009a056c9a088c51032230c3cf814b01ca311c339813b022a1d0404186570f9e384416582e1079e034c211845b025204ac17188eb22c23b42095d09503c212ec2798b4e82531dc418e91610b1101363a0815b029604ec0c685ed25e2020c09b872d00061b5409481050066157c1bb8fe912f22cfc3b8836d11822314406886d009a04ac14d839b108e2d2c5a78a4f28122c72095c2e106660f14095404d9ce60b54026413b822e17e42458034825708540ea41298296056c32b87cf1c221a2a033c073005a17b404181d303ae060c0c38e611e7615e413c811300ce11ac23987cf045d045662e8c7315062f346348627058d04161bf84311379034e62d82e106c20f546418c33040a33fa039c02d01a61d042f6808303123bec2378ff306ae3c740ad814b01ca1c7c165806f06060f3c70784b729b6515480980732049022e14d808a820718743de89c281a700b400292f114d6000c081815b0296039421080d3022e0412072c741000610c423e91dd0ee20b2c7f440d3800649dc53592f1020604dc0ad80830bda1d0459f80290116116c14d81150b121d8c06984411d3a03943cb80d71e76409c10e81d481a717b42c4876d0296056c04187410e5a1a7c09480d301ce28742a585c3096d04562af8ded05960b847459027022a0f2a094c7410e5a16244bc876d0ec6384450e83770b86190c25b878722160f0c1704103810617b4001927703ae074c79d823f04f2044c0c1924900ce116c2358473005200d459f934105fa298207fc08b01e22b62045c7271186224c85d808b16b103c61508b3080cf163422884b680531c9c01494c3160d00b6094802d278629aa016d3c3000a00b414d931700064e0c3a081570c3e1cb42f6858b0b221c7c2b0845b1c763acc14482b5167d00b60ab861f0bda16440338473020500a639380f129862d62002c029000a000c2cd4029800a00b448f86cf005a001400d802b00060ae401480ff0256258c09d85cb12ce3c040b793e88277247c00d802b0572023c049907d0bde389a095c12b00c63fcc0958063010611bc036412b8756448a07fc003000a25b407f89630baa001400180ff0052006c016812b24ee05bc9f4896d12c626644ad8095011e182c0f9845b09f214bc4b38735157604ec49a412b800a000c4b680ff12c626644ad860b005a04ac4b38ddf1be6255410086ff0fca128a095c6210e6a1d1c465885b2146354c22d8137150a4f9207fc00512da00b400d802b057204ac03180ff119605c42e7813c82e31d1c39a813d9fe6259a07fc02d24ee001453188ff01fd04ae3228ee902ae10644b389550256171c2e78a152786248449b845b131603c2095cee912ce1cd4322841912aa101c7b093c3131504763938f4881c731642d540c58542022e39392c4800b000c00240218e8210c40624005804200b4002808b24ee038c08e813d1e9604ac36781bf034618640b841bf8d9e3d2c385927700c63c6c14d9445256602642308d4f1d65068e1d68f1b0c322e4a09ec2451c6a059c01782b904d1047638586150c263c6c7f98f4a81c70084045870b005a49dc002812b0d9e06fc08e8f4b232a038c4ed8b23027a0df40d2411d805a04ac36792770e4e04743f8874b1182203444883a903450476016812b0d9e49dc08e41bf8042022c38586090fe105c62e38e4c8117022c89c800481e31b3c96d408b805a0084095808b02e2465407841718116008400281710b8e0d0423981030e8207120d1c9db0ba62c8a0b8c02d025603c60da89db16464ff44658ebd009e2c62045c02101163d2c30287f081170084002834108de3c6c30387f0800b0084016845301e2001493b870b0c1e04ac36781711e96022c0718c0f13b505c601684530e861cb42ae81710b8e3fcc03182e708e6015c84c4171805a04ac367870b0c1e49dca1c829b04d100160108453005a05c47a5808b1332182c78d81a3080e37cc79b837f01764c94218830313960bf43f88f350aa244fc3cc80a5000a0ddc07541a3805a00840958f35083613120b8c021034603c401681710c3e157439684071be63cdc992837f260610c49938de91dae426c067921105d63c320dac6cf081e0ed20d1c0f10042114c0c8c60d1fe63c6a0b8c61f0042)) (q (ReplayFast.packedGroup 6 0x2ca2022c045009601b605380b8809701b4535806d0172020c02285ef013a001460c8bfb0e6a02d40ca826d1816075c2e5854f0c22012a05ac09d0e6a00145fd9043017201145378615009a302c15e8c2480db02e40228619016a020c03640b9813a001495b40b38c2e0ef2058c5c90c4e02c2022c045000a30ba022c0b3013a001495b8ad1008a045c0c582a70262179c9f481331bbe175417f8e931f2e079c71340b3813a00148218ad1000a30f43658947000a4adc60c85cf0166001421340b38c1e18347ee8a6f27862fea058c5510e964b4c7aa894f08b6140a022c005256e0114605409d800a30fa014d1b72629008636684610181001600180290b36001400180212706022c5e28105188e0014001808b178a31242038c430dba4c9417181b707262cc2045c4091661021e95090ea80b3133c23593c4809f0dc40594021800a000c0148021009e01646098c430ce230b42a88605172644e430c80b880b3001400180290042304c0278c49188601646238c2d0c0a1b743a486c70e4e16cc1ea8911029a23a456c845b09723c6c29789a880b3001400180291842310c62480211826013c3c68425185a18143a587390d8e153c3938a3b029a04f422d8f1b13c631140d280a50e15008602784910e5a013c014805906fe1d043c68089086200844de915307a24e2c48e8ed7080901660028029009e000c6108c430ce22f146248c2d00b2311c36e808702ca3c6a043c029000627840b1845b06821c2a02cc005005230840278059185a3124044878d18862f14212808701ae03542a9878d0c2e000c38581dd0bd237bc3dc839f0c4a116c2fd93b313b9021e06a861704de08ca02cc04f0052000c0028c2d0c12181c3858f1b08de0d02027c005000600a402c808b009e027461b8087188e1d240584087800a000c0148c43020a296c56c8c4901ca021a05cc7a715223c6a043cc130ce2207415091f1010e30b2027c029004200a42f8817b000a000c6108c13013a013c082816b0f4e296c6ae88f481631b0439388891166231444c88c31886312451d85a70dba0c8c56c8f1b0032375a045c005000600a45e28059013a30dc3a68c131886312461680870bae282a043cc130aa21b1c338810b166101ce2a9833e80b30164043837f0bbe069c218807308d611cc84d82cb031e00d2043c059000a000c0148c490d8e1c9c0438b31178a310c3a6867114761d7440e845b0fc60e5c8ed870b04b23bcc6164087800a000c0148191186d0166014872d00b20dfc3a08431004226f41e8938b07fe4bac3b2929922a6093476b891c80b30014001802918921b1c2b48c370e4e01645058981130a2cc46108bc5188617448f081490e9a19c451d879f1106207409582a109f6478c10281ed04ba095c3168cf480b30014988402d86ae385c23a81610b2100a60148005130d00a602c802900060014927826d02620014001802900b2493c30d802d1826021c1bf80b0810f021c598402980b200a41bf878d01124a64181863b01d6146c725847c80bb1b3c045402980b200b400180050f1a2cfc09480a725c600a40e38c5b166202e40ac80ff08c2017462e415998b646c407f40b9995a017464840298f1a04a459f80830006304c05c8b3114b61c9c461802911262b941f58c7e82770a8416b41299c4605fc3ac40298c22118401440ff8e4e530c5ac80c18e4e3acc46083971122217421440b385420472053c21f048d021e3a9839308120e345f88bed17ae153c16b406f80de2abc2058b1c80df103c2048ac480bb1ce409e4059800a021c02e8c4908b601640019383249e200c8b98c43097214bc338806f014e04ec62340a786fe0e0c40184cd1e120bda037c06f0606383a045c2a11039017602c802d000a017408b93e9026604dc06080a714b6022c6ef8b3e8117000c07f405d805a01640438003000a022c363812900ba02cc5aa8ceb197a153c39c809d027a1d343a48be3020a33b209ec671049104ee36e85f68167022c002813b01661d343a48bc5020a311a059c003000a2cc430586c70e4e236c4308671103a00141cb80b280bb13640018005168a26844d28c91195a027402e812b8ce21ce4363881d00920a7c1c786990aaa0562094c005186e001401680030116304c363860b15b22cc462182a10ce2039440e408b800a3122043c02d00060014045924f1892310c4ee889510c2021c61b8c130eb604a40699169169504a61ca80b3a1723082045c005186e000c01680590166001460981710252022c053c1170266029a045c6c7000a04f4393823b011605bc3a6874905362fb40fd8cfa8253000c0168005182605c4363817927d204dc094811516b104a69f481370b5a000c393812b235604a20bcc6c7000a05e44ee8a3b112a1d2c38188610af6172465a41798e4e46ac11d816e82e3001404e416f8ae21c043818f190d0d02ce02c802d000600146778cb10c1633f40598117026604ac0538a5a82574fa409b811482531c1413e41158ce21c9c34094c3112a1c0c91f40b38ce200146588cef0c162d7441f8ccd0a9e1ce48b4885f10b2224c77c8bf10166296c082810e816700145ae81150d0e02cc9ad41158e4e0b141cb857080b300b400282e500b1042e40e8397094501763a6874902562f4a02cc005005a000c02c924f188630dc043811480b300b402c812902de) (q (ReplayFast.packedGroup 6 0x8061008985000a0f6c4a04201800624b20dad08b05ea0e1c2008435037506be17a86d510fa1de435b4027804e001406480cb0006070c0da809b1dd204d409e89990baa07f40f081670d8e06bc469913f018d06be3a5800501960324774813d0baa218443a81af030e08041078aac836b000c06480830386001401180cb0b261cd42e787471196234c42d886f110e3ec409a813d22d226642a7845b03fa1b4c4e781e0804f009c0c28003000a03240658213027a3ba404d82170b9e07f430681b4842f001406580c9000606140138213278604f2109c60b0baa06d2013c0030402000c0b38005019603240c2802703fa2664299813d1dd2026c55d81e0804f00140658003037e04d4013813c837f4f0c06440278ce21ccc0018167000a032c01181850d9e1c942ea874707de232c46888d305460a74851879f110e117c01392e90e960782013c45b10de1b4c26c83090ea6009c18a892d12522c9437986f70ab2513c37185350a0e22f43158374832f18843698e370a0202ac11f41858006070a0bac12b03e22d5a08dcee9019103067a8833280b301640644085a49e032c8014059810a4cc42ae943722fa020c08d8ff30bbe3ffc02c81850eda177410f8ee9000a0064011924f18864d040ba819709164e6c25b866f04320ccc462829b113220740608cf8832f02149988ff30aba3ba400c876d0236084c7ff814b094a1cb413b87cf049223aa08dc08526621db42ae84a51dd23fcc00c872d0236122c16d81a111d6092413b411b86c20164042855d286e17742ef821f1dd23fcc002811b0a5e45f46408023249e4d048568c488237177c042811a830b4e4c2e1811b810612da02cc0850bba177c00280190236016404880951a0e091404e82d9278d016604285df1fe6157402c823b11c1016604180850bba177c7f9848b1ffe1a7c02c93310aba50dc00284b70432442c413838906f5046e04293311ffe1db42ae85dd094a3ba47f9800500320684475869f05de0bcc13b848b273639c410b808305c20da414240858aba12947748ff3000a11ac0cb811b0c2e161c11d8085037e061401a920d1e763adc11b89d2830b046c2c38617003209143ea4085830a492401a8e19013a021211dc6d50cf208ea08dd3a302961cb400c81970ee611ac2ae84a504b21a7c12b811a84b31b5400280910126025404e83bb010a1ddc0df4257832e1b542358ff304770bcc11d42498e7e0a520cbc45b1dd2001400184910046493c0cb4247806a382ca4a42458c8a358211fc095082508ee40d86b4846f125c256942880bb103c02e423389363cfa117c74b0b2901c60dc8070843f18042c4813480431044010421d9c021fe2059c2710a8e02ca04bc0970c69085e04185e7096d08560f5836b068a25cc3698ba70ef21ad202ec67100b9082620f877283a71c9c0e940ef8c0e242201cc03901dd04b620f812c81eb03d486d40b98e6a02e202cc55f00b100b630f802c840b18441eb4203800a10320e6c607039908060028ba083fb0014a2541fb800a49820f9c005265507c6002920883df001490341ed8c0a40620f3d349027d0786002852683bb17bc29841db80a20aba0ebd3e503e1074e36081fc83a31b2410241cd8d8613920e5c60d128907263088a90838f19c423081e481cb00f414080e4838b19d444f41c3800a4efa0e0c91111d2136c6fd41bf8e7e429206fc5890b221c7c2af80df0cad06ee0c089a2836f17b406441ab8aa60b5a0d3c0230351069630b85eb0ccd068e2f78e14826304c458b419f85f610820cccc550809065e6238c3f25ea0f520cac1cd0191064e3b5871308050646176814c831f06740644167800a0f9a092c051024a08440b3418d8d8e062e001812a830f15440ed4179a6a605e2096c0a9065d049e09681268307238c888880482ff00fc46741798b8616ea077cffd01de402a069c57501a505c60cc8df7002505be0028003254505ae164823882c7488c5ae4159800a4722064c0030191053636b8e0f088a1b120a4ce0f002504f600292a28267001434e413194ba05045c8412b800a4b9a04dc005081a308200ac51d1e0d001e28a868d1012456c00a800701361202090c1611bd9045e2979082805300a48db8a4e8217048462b40f781ee01e207fc0fb01ee3962046c065011a14347a340e5867237f206cc08f012a13f2068c0050195032600286de818f001436840b98b9e4a1a05ac6c7032d0276845871d018d022e2f481008113150c7fb407fa6ea179c86240458b06112c25b4005808a00144b8404580060112036ceed184101363fb81cc808b0114036809d008a001405c811700fe4fa40988133187a30bc8018bfb009a094c60585d5076101fe02280b9022e02740028f9127d204c409980d9187230bc605813704a61ccc2ea87a10ca215343e8404d8bf2122c32b404b811649b458e404581720114002804b016a45f461e8c19009a302c044878d1872032439c8f9500fe10946408cd70522288c44488c31196228494980c199ee06ec897407f8bde020c1b4827100fe075c8038e84809b02e402680b58096001461e8c19185e30fc5fd8c250a662aea053c74b1ca5012e05c8045038e011405c86d7000a012c20f80af2786306461c8c2f0e72027446c80d11815012e02280b9000a03640c68c1918721ce461f8a6f11b2302c2a787a10282) (ReplayFast.packedGroup 6 0x1c343af81b0814b093c39681350e461cbc04d8175027a070c0f0854f1dc242e401386270e9621846998dd901f626cc28284350f5a012c42b88db1cf601fe3638538802f00140c3813b033e1cb409a811505b605041b087690e1a1dac3af87230e5e08dc3a5807f291e09bc3c287870ff203ac73986db0c4a041c9c18a5b0442230c0ec879f002e1bcc658407f827604540cf87690e1a1c4c3b5871103521e0432f824b21ae01fc376848d0b76179c4fb85a880ff1c4438681a90f02197c12590d70ebe0b5409d811505b605043b4870f0ed61d9c5b0818106ca38040838221044a43040f5937500fe054c35c80a502f106a609d8115033e0b6c0a087690e1e1c343b5875f0ece3f2c3c190d70c7e37947038e73020e088418890c10d6904ee386875f069e0d443c241158192179c0c3819f0192310c16f813b022a044413c4115819204ec39681350e5e493c3b487670faa401c10381371d0a075c5ef813302ea045409e419f85b605042f181b50352067a0dac7690ebe52d4a5d418785b6050416a875f030e06d40ff85e300c61664a5a81a91d2506d6397806e830f1c3c38687130ece0d3c0c341a986d20d9c0e7419f8ed21d7c7498154831b1cbc0ba4187a71e0f3c01141739a3e34a43468d3482831dac3b381a120f904eea5a93ae821f19cc0e040f381e60c5c1b1410b8126025480240a9870a2a1a052c0a50da608fc2a28e5a813b0bd420c86d501520cc441383690566042c04e80950369042e17a84190daa02a419882b3104e0da4048810a8153106404780a3015206d4085c1eb03d206ea074c0e9004e062a074c005009e042c0878003083e04ac01180c90daa186c3c6826d07420c6407486eb05de078a095c61b22462492087c00303f6042c08787bf0191043e08f810f0c0a05ba087c16f0886000c0958df30e960634087412b800a008c085878d009e000c20c896502de18142a8812b0e6a080a095c61b0006080c2e587a1026e4d3c1d080c8821f043c7b0411f8006059a086c02b00360ae2085c0050161036630c854301b101b6065812a809f1c343a0806d0f1a043408f804f022e02c6065818a809f047c0278003021605bc3a0873f14d602c48218b1f04ce2c8a08fc003009e2cc2085c04f02161c34036810d076e101c0b787410e7e000c0b3818d0163026c0fd85cb0e9618144f6404f8e1a01b408f80b10f1a1d040278b150275013e386806d021a047c058816f0f1a1d0439f873103de000c0658345018e026c1ed8bd50a9e2ac45af86cf009d047e058816f00061cfc087811e8277032c0f7411f816205bc001812b02ce08340fe410f8b96080a058c74116f205bc03682370e7e4b8c621810d0f1a1cc438a870d0006043c30c8e4f076e150c06485ef1b1a392c22c82710161043e1b78bdf180605d43a581c6821b1d04011806d0e7e4b8c0b7800324421cc409d8b31004630fc011810f188604349a0800302820dbc0f2845b08c208dc302818702e6047c6414187a70644920b9c61903ba03220a0c02316f104ee3a080231891047e33a934106de1f1445081a9225d045e30d82088163060407590cf05de067a036c00300da01be013812a80db042c621806d026a1d0439f873125c601bc0588c91172e32d43a5836f022e17d43388cc2822f31742308cc2816301bc39f92e300da04d43a080b117222e8c5ce8b850c4e045c2bd885b1106478c5d8411788c22eaa058c2371886045c33880b1021601bc03681350c4e08bc440864f11563122058c10b00de1cfc9718c4300da04d43988c0919aa31cc058867119cd02c63a5836f0bea1184673406f8e7e000c04d8c37188602c4086874100de2de2086c6710cea33da037c10b01624d0400192210e7e4b8c45d886b10c21684452888510e20dbc621806d026a1cc411b86271cde3da42d185a5019212e408f847900ca11ec0b9813b021e043436b806f1d11043691088bb10c21684452836f09b204d425884ab021a38dc85c81630282061c553413b810613640858c4300da04d4398810d0caa17d2086ccb1194e32bc08682d703a60a0c152826a816302c4369873f25c6042c621806d026a000c91087410e621c5409d8cef139a2ec46668cf919c60dbc338874b0c4e168445d85f5067e21c4430886b08b6032425c8f692172169435981d9244605cc3bd86e90dd60efc49e820e827732c4058cc130e7e000c04d87310e82000c910813500da310c085873f25c602c408bc1f1021502c633886c700d608dc22d874b016204ec3138f27030e297440191730972045a0c3c67106de22ec16b869910c20e6485c413b8e962e8c2d088bb10e221842be8187296d02c63a580b117462bf41b7813a81631d2c36386d300063c9c02e8a45270602c2035c06b22d1042e0018b3080df01bc188802880db01b439f800301a61d041e4406d8e7e01b461b40e381c6042a139c2f9077508c6803823084e3039c1f8426f8f0e14ac3c24069889a01a2100c74b2001033e20c80ce830708040c1426b840220ba134c201068d097e100881e84bb08047bf425984021e3a12bc2012205094610087ba849308047a3424584023c0a08ac461022908ee0db846f06ae49fa11bc00303c1086610c8313062e368210ccd83061e361210bc355012638247854127907e1b7409341f58a3a07d2109c1b70201083e0c0877d04a1)))) (q (q (ReplayFast.packedGroup 6 0x63c03c4007802e08646a48d430616351a000c4b10e1a1d7c000851f0a3a1e0a000c0370002001c3b4870d0ece1c440058d91094e126c6e280111b3e0d64064803f0a8a4f9400a85bb0081004601e80171b6650543d188371b9a10fc7a780f900be1c34388833901ca51a412c83af1bba04643c08ddb0b76144ca6c82491fde05dc6b3400b8022126c0008007002e1cb4005802b02f62ae4170804186b201040ea8113048203aa020c24b10020f1c0178fed033500ae0058007000200dc253802b00821c3c38687670e2216f42e0800d10020f1c024828f0d69012600f8001000e005c3b5872d0ece1cbc0248f5311e2152c0848333019210ec18882308093129c0008007002e1da43b393e50746383a005c007000200dc253802b0082005c38787670a9238a41278e050d6a002c1d1801480831da4386876b0e5a1cbc388878101d216ec020854310f204ac0ef89a680831e0436d852f0e5a1c8c397813502fa2ae402680d3107e01dc21786c70f4620dc0208d0f1af2373c6e083a701850106397872d01a601340be80410b2e11ec6b48dc71b2635fc00294d9053e046413440418e5a013433886c70e5e034c64886f1025e22c4115856d1a2200147188b96806f00043b4870d0e5a1c44697849b1a5200dc3c080e91a6616ec2cb89b1085e21e468d8649197900de24d8011094e349c69780010ed21c3c386872d0ece1c4469a817306b2001401f8e710a8615149f286b5002a16ec09340118e5e031a006c01705c10006000814880171dac3899347002e01ec39687670e5e002a000c70f0e1a1d7c3b380010126025406d86b91d39002e06c812b00c60042000c007094e00ac297872d0e46126c2588001001600dc0068543026a010407c80750f461e943d487ab1e9e20b43d887e9101601246848d8b1b0e35c40dc822d11c6201c818825f0d960332024c0f909b2147404f8065067601246bb8d791a7e13b46bd823d011a164c113406589b21c343af8db71b72352c21f84ed1b76143411e84c30b261a5c7bc8e9c809306e407c872d0e5e08b4403826302de1754023c0f1187d01062a1872d026a136424d80070056349c68d8d251a52347407e833b045a019c032843f1a2613b4695850d011a060c12882451e8a20cc422945d08ce169c261400d800e00ac24d84b1001600dc0068041008700fc6934041893614bc396872301f201d43d5880b008234246c48d8b1b0e35c411688e3100e06e412f816f00e205a42b980cc8083011c07c80750f56202c3d487e9008200fc6db4041837203e4396833b045a098c0b780f30baa010461f8c030ada19fc0e440379b2234bc6df8dcd1afa03e419d822d00ea09743d585150a1a202c6ee8dd3238e47146d2400d808636446978dbf1afa0cec00691cd035a443c01b8d54808700ac396806b00860124693406b8e5a3624024c57702dd010e0218047807e35da021c0f900ea1eac40587a50f6206cc8c1803f008336dc6a69031100e00de0fb8309016d002e00b84b10936001c0158da91b56348c6d98d731b0a00fc00b8da902fe1e9441887b10f4620dc0dc84d90a86002c4898d59006e14646d694190b92467201bc4d9002e3524021803911ba35aa000c4b10936001c253802b002e37dc32e8f5309b200046d48dab1a4636cc0058d5900fe35243178f6b00d5002e0d980408003126c00384a70056000401b8d8a8003001c253802b008e03e403a87a50f6237dc32e8f5309b212c424d809f001637340008d508017001c253802b006d00060058000808f126c00384a7005600dc694402b8056349c0248d1c806f37dc32e8f5309b212c42538007006e34746c48d9101f201d43d287b11062011c6ab806b1a8601fe00588b680d737dc00b88bf04320d4c17040379bee19747a984d9066a12c4253806700d6146400580011a5e37146e980f9047a164c7bc400b8cba37dc0578e608003197439682530c4a14bc45b80e90e5a002c09a87230e5e00dc6538b5719ce2c0c20785c90ca6000468240378e5a1cbc01b406b89b212c400380170ed61cb43b3872f066635346898d55087e03e403a87a51062119c013803781e200da033c09f0f6a202c079400780ce129c693818f093637041698d99000e14bc397816702ea04bc063406785361c3c386875f0ece1cbc03580c9007e059c0ba853d0a8a150c01380670962031c36e8785042e1ad4623406b85361b6c033c52f0e5e059c0ba86c7018e48dc875403f8e5a1cbc0ba813d08c204ca015c03f007a362200bc76b0ece005c01582db034100ae3978017003600ac15c8140809b12fc0a840178276032407f808305aa1cb400b8067026a04542e384ab0962013400b87690e1a1d7c39687670e5e03a4621809b02ea04f40b3806b08c204cc28084f7020e0b0c075404d81061c3438980a5079e0674389876b0e5a1cbc07d8149049a38ac026813701d208dc0258b3f00fd0296041819d0496013409b80a482931c343af8786822b1c343af81d51fce005c0ac40678ed21d7c2f786670346019c0aa40ff8222032400b87690e1a1d7c396872f013605d409e80c7043a1fe409d80e7204e0e8411a8f3b0386052426f813281ef1cbc0b3407f8e5a4b8c09a872f013605d409e81c31dc215f442c8865022a34946de80ff1aea03dc28287ad16ea39ec42b807e822b2de41dc93a881f7) (q (ReplayFast.packedGroup 6 0x24401e4093812207d203dc41900f5023e30180a6811b1c9c05a408b80061d24005917d00461b7408740898542002a042c64d001a0512041c00300a102068168194802b1b5c00a407f80c20a84031407b870e1052011c0231885012e011804a80f3008c1a540778046405203ac02326b101c6011938280df008c922406d8046493a035c023130d01a60118ccc80cf008c5e2406580462e12031c02315c901860118b3880bf008c62e405b8046300a02bc0231909014e0118c7280a3008c598404d80462de2024c02315f9011e0118ad8808b008c677404380462ec201dc02314ed009e6238023831600ec00280270046032c3c680288083054c362403f8c4207ac0b6403d83d207ac057841f0dae44b4060819080770324068803b02de08a4013403b8ad203a201cc605046d00de064826d0c361efc2f780051b1a020c8e4402d8e96154c55087391db900ae001809a8003000403440298002045a00fc0010ee5005e000898c802b000473f401180023eea007c00116290036064818902ba00340028ff300de2cc409f800f001a06240ae806f178a08dc00781bf001a06240ae846f00de05d497a91f90c3a17b42c4854d0e960dc40b386991885003600a800d002100563b086d70da60952006c46f211e1c6c00640118116187404480510bd206fc00181bc801f004400a8017000211bc05d83bf0c3a4f94263858f0c621c6c2b0801f11ce003c0578311019e1de412d400fa7ca10648c9927f019e0bf4007401f8c3a11bc05d83bf08324cb405593e3044607a413d40178c3a11bc008801501764f940a78161002e00b40908035003e02bc18884cd089e25cc24c401f8022187423780150176005c0b0814f138608fc11d40178002058423780bb0c3a4f9420c8033002e49fc17e82150151005e20c80af042202a4188401580221064237932d0c66022c2a18ebb188a053c0cb8125015100460008237000a18747f9801f002e009c01186d3002241dc0d7801509722e7c05c8b94802318742378005002e008c36993e500521d9400883a5019100a60028017004606dc369846f0c3a162438b871f12ca00a44fc81d7086a1e143c386af19421012014c61d08de04043698ff300a201843cd83f2803f0004237861d0bd2022c0b283b70f1a311420b81da802f002c237861d1fe603240db82130b120d5c38b871f066e007c00b8083263e49fc3b0876f266e08cc74e80450a7a380a00fc61d08de06dc2c4871f0e2e032438d800d25ea000c1ab8213066e00a42a6815b02961c9c11b86d30216040c06f825b09721d9452d8017129e060431284350f0d00360b2810b0019005e2378ff3010202b2003c379000d00561d780b0802300bc17e8385251e02a2006c5eb1e3a19e4017801f0c321b4c3c68d8d01660fc40c0827301d5002e0018174800f42cc06440018192020c07b801700020034005800705c2032400b8139033a01e43d5880b0f52205c0ce829b002e04e43af872f02ea031c36390bb111a225c43f8813002200541f1836f00560e6c92793830096103c04e8363073a311a015c72f02ea19c40a1822f18590056002801480231cbc39680e91661003607b876700021da4006801109ee010a008c007002e0b840068d27007e002c0008d2d019200343778d35238a001414d8d211a021da43b3872f0a02014c00885ef005645cc0638085006d00ae3978039018e0c3401b40118ece00343b480010a02032469080071a3e340400b875f0e5e0fcc2c981431a2a00441088459225a064c0638df3006d0046064872f031e1cb41188ec32402345c7df8d18801b00043b48767002203dc00684fd000a344c0008d2d0016005c3b587670dde34d48e2832f1a420c3c015400d801a0004696872d0022344c3978dd51f6638cc69584dd02650046064872f02ce0034000801100720c9401d87670e1e1ae43968d2b0536340400b80e9188600f4896872d01d200143af87230e5e05d40428037025202d201ec005034d00e6002802a802300ec006805b000e347c39687670e5e0c242168495095634a46978005027a05d406380230d1e2cc45bc8c47276a15ac2f9400d800e0032005c00b03ee000400b8daf1a46001c0c78d0b0ebe1cbc06482e108b20a6c0ba81670386031c0138533006e00e40999383015e3522005c0110002005c69180071b2a04e40c7800b0f461f2c396872f05c2015c8df9201024635ac7f18d648023000400b8daf1a46001c6ca8139031e004401e8d590e5a011c0748040807b005c6a4800b0f4a1ec47a787690ed61cb40fb822321aa403401c80f5061236a426c8dad08923754a328e911b6a08642848257217e369a008c0171ab20324008803d0082011e396872f02790106020872d000a1cbc09881630002005c0038d951a16050c1d982e10a9e0a6c16b8c4280831cb47f58ca6807b004400080171b5e001c685875f0e5a1c8c3978459026a06340e1816705c214cc14d8133018e02bc9c180b4802300043af872f0022116403740118e5e00140364007802200147388007002e1dac3b3832b000200ae064875f0e5e05d456c801581961164013400780220014738870d0ebe00ac621816b002a001c04780170ed21c346c28d091b06032418683a1006f1cb409a87230e5e059c05a817480571cb407440158e5e011a008c005050e1c343af82388017) (ReplayFast.packedGroup 6 0x49dc3958201101a00be044839a801f0054007806b1725003e30c800e802b12442ef855d000600542c482370e96087c02c807122fa002c0118031026e0034535802f118622843cf816700ae0c8c0138051001a004a017c74b00a600ba00ac45b0046002c338800322fa01640068a6b00e200cc3438891046e1d2c0298201002900ce02c845b0016000c006807f02ce0c1c11b403180b2177c2ae909925ee002c22d8085046e1d2c0019277004600be51d81668043012c0008070801f000c028800b000604cc11b816f0aa2000c007860108c2004c03b85b1004d004e001917d00160094007806d0c02016c00981850c2e08dc03b816f0e96154491d4013801e000c005806d0c02008411b874b0026008a010c03d023e016c007803b000645f4005802500da180446288c310da224c0178067006200840b74031846e0164a04802a805f008c875801d85360072012c05b0d9a002a007c0030c3e08dc0078025027a059c016c023005e002a012c0030c4204ca00dc6db0302008c0e28026801f1db400480030095001e0048025000e057c8504007846e00040388007006e0c443b68025005a00d4007800b0d9e1c9c3a5809b11b621d4443803102c2006c12981c3214e171c249401b82c21db43b0801b083209fc11281d903d201540508aa10b1e060431283ec8063003c00586cf000201c43938037005a00d43a588db110e21d4003809b0eda009420c803104a609fc0ec8f69030900c60e190a7011e20fc29980e2800f08dc0038001006e00b401a800b00e2046c0b780230e96059c017807f011900be2308306804b000c01f829b0016008c3388037005a00d40008311001e1b3c393841900e2043415c80a903b208dc3a5802511b60234018876d10ea011422d80791ed24cc40344025805e00cc33c8024807f3ae40118037005a00d4005800f00a2017401ec74b046d00b601b802c806b014c11b402d81760022012c03505fa20e200bc33d0045002611b80010832005c0128009026a1d2c01180030016004e023811f00260142012c001000601c200ac04500922c9c009c2a10119003e0008046801300040238419002e020c002800b0046000411b800300e21b3c150811b0012180c0f940098ce21cac3a5808d118a010c11780688003001400480130dae02bc310800f0eea005404881eb07f20fdc69d80010f9d0056009800d002a10640098621015e088c75680090dae10d4219809d0d2e000c03580eb127a044c93584d71cb500560098ead0832188405782230012005421a843301ba2bb40a38153048e00cc0a64013806e02740018051002608dc00581330e921c9c25d811f030a05bc2a8846111723d0c426889110ba46e41cc82048027002c04e8673000601443938059046e026c029805b0976154c026818506de1cf4313833e8013106400980250642005c17182ed063e0bc4004802d007a00fc312800b00ca027201fc625013a000c028800b00b201cc11b402d80260b8c17682f1004a0c8418f80090832027438c804f07fe40a4031802c807b004c17182ed05e20094190831f00121e1c02f878a80130d8450f800b013a19cc36086970006003402780090f161b6c35088a3023e22cc3794009801e00f4756800903d637c4020803e807b04440b8402580260bc41768a1f013a1a5c01286d7015e038401e873f00f6018431f80751bc901ee31080af0dae0bc450f84191d5a3d9c1fd80010b7101d66fb80bf24fa396a01ec419002a0bb450f809d0d2e00f4030817104864d5a030c061065900f601e8eac80c3038405782ed143e00f4310800308320ffc1118719070e1e2c7128265001a4362012c09d004a0184031c063004501ce339872700a6013402d802b06de12ec39e807280cb08dc02d816f08c2021a030c01305c6002c04e86730d82000c02886a1115221d4032905d0c4a018411b406580160274339800300a2013402d802b13be08da012c01305c6002c04e86730d82000c02886db0d4222a443a806503b208dc026805b13be0092032c05f0016027400986db0006014420c83ff0e321e1c31282370d8219cc17186a1115221d4030c04d00b6277c077809480bf002c04e86c10ce6004c17186db0d4222a4428800300a21e3411b8185023e013402d853313be0734015846100b205ba016c78d0016027436086730d4222a443a81d9046e061402d8f69004b324c04a4013943e002c04e86730d821d2434b8727083201ec20083fd004a076411b836d0e32004c89680650ec21d8c819812d065e0a6c3e780a30a420844016878b0db6027c011805f08b638bc473848b03ce01d408e405fa1d2223444c81c500b500b63c680530c4a1ddc040835f1bca008c016806100bd02061688080802710641fe8719080208dc0ec800b013a19cc00987610dae01963c387850c4a1b6c2fe805a8027106400b836107fa1c641b68401046e07a450f800b013a19cc36080030e4e0d9c739836901261e2c29280bd0046004c032805a8127076400186250126148c6f280130046014c032802d00bd027604e8026813f1494269409582de016401540878976047c0b781ed10e6061442788b880cb01940e288a31166047c37a818480cb1b740b340618c4a379403080638dba047a030c675057e00aa02bc06300ae01fc030840f000a021c1b7806480a7180c3038052807b))) (q (ReplayFast.packedGroup 4 0x47c00d80470c12236c43a802b011e3da400581f90189006e299805a8023000c8be40098006014402680030386016c00d8011000600049558025007a182439588db10ea1e3403380310192007430b85eb1b1a12740b3809b00fa154c03580eb004610cc004878903b2252a00ec03d0e5600940018001255618243ae88130039006e01e872b004a000c00092ab0c121d74409801b003b0dbc0fb80010006011c03b802e80371824012803d0002019c018800325560324395805b1186228430b85eb1b1a127403e806b0035004601e872b004a000c00092ab0c12230c450878d0192037406b80e70c7600443c1801b00b5004600180012556009401e872b11b61f843c68717009e4fc40d2813704a6011c105809902650026219800903020d6c04f8e3f004d002621987890332189417d887b004d00060048067004e047c012805b0002000c028806f010a022a004c0030daa019c02884170012004c00840098daa002400580230ce2000c028806f010a04148be802502ce04cc0e185330066230c01a836103a222cc00e9114806b0bd420b86d50d2e0c246338827232e03540768f93233236c46ce82611b4500ce449879f0d06214c37b4031800e047c0028030805f0e2c93b802e8063020c0078015009a0dbc02386cb071601dc0c282370716) (q (ReplayFast.packedGroup 3 0x16c001800107ca012c3a6811f0e56072c43a82370a6618340078025011e3da412981d90026055c00840138012016c001800107ca012c3a6811f0e56072c43a8237281200ea008d32d012e086a007c0030266000c08f800107ca012c11b802d0279002600181670012009c005800100b608dc30384bb00060f9402589110dba008a004c1850012000400582370e9a000c023802301060dc400782a10356026a004c00322fa002c0c282370f1a0014000874d004a00a4042834300a20dc4004802303ce2c6c04d40098032004c00f4001846e000401d800700cd0006002800300024aac0338031007a009400480110106) (ReplayFast.packedGroup 2 0x600340004003807a020c002804d000e01bc3958085000623140048017001500260b78551046d001e002800701060e2c09e80390106019c3a6838b00421cac00188c5009a002c11b8551002d000e08f86c7001500060018083001e0054064809b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38362 : (runProg 6 (evenMask 217) (s38362,get4 s38362 0) p38362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z663,(R (R Z4831 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1497 u125 125),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z6885,Z2348,Z2348⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3758,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u1 Z814 1),(R Z5009 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),(R Z5747 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2581 u52 52)⟩,⟨⟨(R u7 Z344 7),(R Z4028 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1072,(R Z5299 u114 114),Z1072,Z1072⟩,⟨Z1976,Z5875,Z1976,Z1976⟩,(R u57 Z2942 57)⟩,⟨⟨Z519,(R (R (R Z4461 u32 32) u96 96) u124 124),Z519,Z519⟩,⟨(R u121 Z1276 121),(R Z5458 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,Z6350,Z2162,Z2162⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z702,(R Z4871 u115 115),Z702,Z702⟩,⟨(R Z1547 u96 96),(R (R (R Z5623 u32 32) u96 96) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2394 126),Z6926,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z284,Z3801,Z284,Z284⟩,⟨Z882,Z5038,Z882,Z882⟩,⟨(R u100 Z1853 100),(R Z5771 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2741⟩,⟨⟨Z410,Z4228,Z410,Z410⟩,⟨Z1106,(R (R Z5342 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5982,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z551,(R Z4581 u124 124),Z551,Z551⟩,⟨Z1322,(R Z5489 u115 115),Z1322,Z1322⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z739 71),(R Z4931 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2446 127),Z7223,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3839,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z940 u20 20),(R Z5229 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R (R Z5804 u114 114) u120 120),Z1893,Z1893⟩,(R u62 Z2777 62)⟩,⟨⟨Z459,(R (R Z4319 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1143 7),(R Z5377 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2061 100),Z6043,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z574,(R (R Z4688 u114 114) u124 124),Z574,Z574⟩,⟨Z1359,(R (R Z5517 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2239,Z6602,Z2239,Z2239⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z780,(R Z4971 u109 109),Z780,Z780⟩,⟨Z1729,(R (R Z5726 u109 109) u114 114),Z1729,Z1729⟩,⟨Z2498,Z7598,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5262 u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1936,(R (R Z5833 u109 109) u124 124),Z1936,Z1936⟩,Z2831⟩,⟨⟨Z484,(R (R Z4431 u32 32) u96 96),Z484,Z484⟩,⟨Z1182,Z5421,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6178,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z620,Z4792,Z620,Z620⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5564 u109 109) u124 124),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2272,Z6720,Z2272,Z2272⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z677,(R (R (R Z4835 u32 32) u96 96) u120 120),Z677,Z677⟩,⟨(R u62 Z1507 62),(R (R Z5610 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2358 62),Z6889,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),(R Z5015 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1792 100),(R Z5755 u114 114),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2586 u52 52)⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R Z5307 u120 120),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5899,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z526,Z4516,Z526,Z526⟩,⟨Z1282,(R Z5465 u109 109),Z1282,Z1282⟩,⟨Z2183,Z6370,Z2183,Z2183⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z707 7),(R Z4883 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),(R (R (R Z5628 u32 32) u96 96) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2403,Z6976,Z2403,Z2403⟩⟩,⟨⟨Z290,Z3808,Z290,Z290⟩,⟨(R Z887 u20 20),(R (R Z5049 u115 115) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5779 u115 115),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2755⟩,⟨⟨(R u65 Z422 65),(R (R Z4261 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6002,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z555,Z4594,Z555,Z555⟩,⟨(R Z1338 u92 92),(R (R Z5496 u114 114) u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z746 71),(R Z4944 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z7264,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z944 84),(R (R Z5237 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1898,(R (R Z5809 u115 115) u124 124),Z1898,Z1898⟩,(R u62 Z2786 62)⟩,⟨⟨Z469,Z4331,Z469,Z469⟩,⟨(R u7 Z1149 7),(R Z5387 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2074 100),Z6058,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z581,(R Z4716 u124 124),Z581,Z581⟩,⟨Z1385,(R Z5534 u109 109),Z1385,Z1385⟩,⟨Z2243,Z6630,Z2243,Z2243⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z791,(R (R Z4982 u32 32) u96 96),Z791,Z791⟩,⟨(R u100 Z1739 100),(R (R Z5730 u109 109) u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2504,Z7674,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3922 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,Z5273,Z1046,Z1046⟩,⟨Z1950,(R (R Z5844 u115 115) u120 120),Z1950,Z1950⟩,(R u127 Z2865 127)⟩,⟨⟨Z488,(R (R (R Z4440 u32 32) u96 96) u109 109),Z488,Z488⟩,⟨(R u84 Z1220 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,Z6222,Z2136,Z2136⟩,(R u126 Z3205 126)⟩,⟨⟨Z628,Z4803,Z628,Z628⟩,⟨Z1461,(R (R Z5575 u114 114) u124 124),Z1461,Z1461⟩,⟨(R u100 Z2279 100),Z6744,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z683,(R Z4857 u124 124),Z683,Z683⟩,⟨(R u62 Z1519 62),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2365 62),Z6894,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),(R Z5023 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1845 100),(R Z5759 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1081,Z5318,Z1081,Z1081⟩,⟨(R u7 Z1993 7),Z5943,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z538,(R Z4548 u124 124),Z538,Z538⟩,⟨(R u28 Z1291 28),(R Z5471 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2188,Z6386,Z2188,Z2188⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z716 7),(R (R Z4891 u114 114) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1592 127),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2426 u63 63),Z7005,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨(R u84 Z901 84),(R (R Z5209 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5786 u120 120) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z2764⟩,⟨⟨(R u65 Z430 65),Z4274,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1127,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨Z2038,Z6015,Z2038,Z2038⟩,Z3018⟩,⟨⟨(R u28 Z560 28),(R Z4616 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1342 28),(R (R Z5506 u120 120) u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2230,Z6515,Z2230,Z2230⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z754,(R (R Z4953 u32 32) u96 96),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5711 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z7339,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3862,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z999 84),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u109 109),(R (R Z5818 u109 109) u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 Z2792 62)⟩,⟨⟨Z476,(R (R Z4370 u32 32) u96 96),Z476,Z476⟩,⟨(R u71 Z1165 71),(R Z5398 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z595 u92 92),Z4741,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1390 u92 92),Z5547,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2249,Z6654,Z2249,Z2249⟩,Z3428⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3737,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z802,(R (R (R Z4986 u32 32) u96 96) u115 115),Z802,Z802⟩,⟨(R u100 Z1751 100),(R Z5735 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z336 7),Z3988,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,(R (R Z5286 u109 109) u114 114),Z1054,Z1054⟩,⟨Z1963,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1963,Z1963⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨Z492,(R (R (R Z4448 u32 32) u96 96) u114 114),Z492,Z492⟩,⟨(R u57 Z1242 57),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6294,Z2145,Z2145⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z649 u109 109),(R (R Z4813 u32 32) u96 96),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1472,(R (R Z5584 u120 120) u124 124),Z1472,Z1472⟩,⟨(R Z2291 u124 124),Z6775,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z696,(R Z4865 u120 120),Z696,Z696⟩,⟨(R u126 Z1536 126),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z6898,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z267,Z3784,Z267,Z267⟩,⟨Z859,(R (R Z5033 u109 109) u120 120),Z859,Z859⟩,⟨(R u100 Z1849 100),(R (R Z5766 u109 109) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2725⟩,⟨⟨Z387,(R Z4116 u124 124),Z387,Z387⟩,⟨Z1101,(R (R Z5327 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u71 Z2007 71),Z5966,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z544,Z4562,Z544,Z544⟩,⟨Z1305,(R Z5481 u109 109),Z1305,Z1305⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z723 7),(R (R Z4901 u120 120) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1598 127),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2434,Z7198,Z2434,Z2434⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R Z915 u114 114),(R Z5219 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,Z5798,Z1871,Z1871⟩,(R Z2770 u125 125)⟩,⟨⟨Z450,(R Z4296 u115 115),Z450,Z450⟩,⟨(R u7 Z1135 7),(R Z5371 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),Z6030,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨Z564,(R (R Z4644 u109 109) u124 124),Z564,Z564⟩,⟨(R u28 Z1347 28),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2235,Z6574,Z2235,Z2235⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z771,Z4959,Z771,Z771⟩,⟨Z1706,Z5718,Z1706,Z1706⟩,⟨Z2485,Z7456,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z324 71),Z3873,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1008 84),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,(R (R (R Z5825 u109 109) u114 114) u120 120),Z1924,Z1924⟩,(R (R Z2821 u114 114) u120 120)⟩,⟨⟨Z480,(R Z4416 u124 124),Z480,Z480⟩,⟨(R u71 Z1172 71),(R (R Z5410 u115 115) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z6126,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 Z3192 62)⟩,⟨⟨Z599,(R Z4782 u124 124),Z599,Z599⟩,⟨(R u28 Z1397 28),(R Z5559 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2258,Z6678,Z2258,Z2258⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3750,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z808 u96 96),Z5002,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1765,(R (R Z5741 u114 114) u124 124),Z1765,Z1765⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4000 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1062,Z5294,Z1062,Z1062⟩,⟨Z1972,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1972,Z1972⟩,(R u57 Z2933 57)⟩,⟨⟨Z514,(R (R Z4454 u32 32) u96 96),Z514,Z514⟩,⟨(R u121 Z1268 121),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z6322,Z2154,Z2154⟩,(R u127 Z3246 127)⟩,⟨⟨Z653,(R (R Z4827 u32 32) u96 96),Z653,Z653⟩,⟨Z1487,(R (R Z5601 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2316,Z6818,Z2316,Z2316⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z666,(R (R (R Z4832 u32 32) u96 96) u114 114),Z666,Z666⟩,⟨(R Z1498 u125 125),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2351 62),Z6886,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3759,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u1 Z817 1),(R Z5010 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),(R Z5748 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2582 u52 52)⟩,⟨⟨(R u71 Z361 71),(R Z4032 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1073,(R (R Z5301 u114 114) u124 124),Z1073,Z1073⟩,⟨Z1977,Z5879,Z1977,Z1977⟩,(R u57 Z2943 57)⟩,⟨⟨Z522,(R (R (R Z4462 u32 32) u96 96) u124 124),Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5459 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z6354,Z2166,Z2166⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z703,(R Z4873 u120 120),Z703,Z703⟩,⟨Z1553,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1553,Z1553⟩,⟨(R Z2396 u109 109),Z6927,(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨Z287,Z3803,Z287,Z287⟩,⟨Z883,(R Z5040 u124 124),Z883,Z883⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5772 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2744⟩,⟨⟨(R u65 Z415 65),(R Z4232 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1107,(R (R Z5343 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2965⟩,⟨⟨(R u28 Z552 28),(R Z4582 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1331,(R Z5492 u124 124),Z1331,Z1331⟩,⟨Z2210,Z6475,Z2210,Z2210⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z740 71),(R Z4934 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u109 109),Z7258,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 Z309 7),Z3840,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z941 u20 20),(R Z5232 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R (R Z5805 u114 114) u124 124),Z1894,Z1894⟩,(R u62 Z2780 62)⟩,⟨⟨Z460,(R (R Z4320 u32 32) u96 96),Z460,Z460⟩,⟨(R u7 Z1145 7),(R Z5379 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),Z6046,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z576,(R (R Z4702 u115 115) u124 124),Z576,Z576⟩,⟨Z1378,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1378,Z1378⟩,⟨Z2240,Z6606,Z2240,Z2240⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z783 u32 32),Z4972,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1731,(R (R Z5727 u109 109) u115 115),Z1731,Z1731⟩,⟨Z2501,Z7599,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,Z5264,Z1023,Z1023⟩,⟨Z1937,(R (R (R Z5835 u109 109) u120 120) u124 124),Z1937,Z1937⟩,Z2832⟩,⟨⟨Z485,(R (R Z4432 u32 32) u96 96),Z485,Z485⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5423 u109 109),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z6183,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3202 126)⟩,⟨⟨Z621,(R Z4797 u124 124),Z621,Z621⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5570 u124 124),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2273 100),Z6725,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z678,(R (R (R Z4836 u32 32) u96 96) u124 124),Z678,Z678⟩,⟨(R u62 Z1509 62),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2360 62),Z6890,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3764,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),(R Z5016 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1793 100),(R Z5756 u115 115),(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2629⟩,⟨⟨(R u71 Z365 71),Z4064,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R Z5308 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5911,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2948 57)⟩,⟨⟨Z529,(R Z4524 u109 109),Z529,Z529⟩,⟨Z1288,Z5466,Z1288,Z1288⟩,⟨Z2185,Z6374,Z2185,Z2185⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z710 7),(R Z4884 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1575 u32 32) u63 63),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2405,Z6978,Z2405,Z2405⟩⟩,⟨⟨Z291,Z3822,Z291,Z291⟩,⟨(R u84 Z891 84),(R (R Z5054 u120 120) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5780 u115 115) u120 120),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2757⟩,⟨⟨(R u65 Z424 65),(R (R Z4262 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1124,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z6006,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z556 28),Z4596,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1339,(R (R Z5497 u114 114) u124 124),Z1339,Z1339⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z748 71),Z4945,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5708,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z7298,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z945 84),(R (R Z5238 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1900,(R Z5812 u124 124),Z1900,Z1900⟩,(R u62 Z2787 62)⟩,⟨⟨Z470,(R Z4340 u109 109),Z470,Z470⟩,⟨(R u71 Z1158 71),(R Z5388 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z6066,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z583,(R (R Z4722 u120 120) u124 124),Z583,Z583⟩,⟨Z1387,Z5535,Z1387,Z1387⟩,⟨Z2245,Z6634,Z2245,Z2245⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,(R (R (R Z4983 u32 32) u96 96) u109 109),Z795,Z795⟩,⟨(R u100 Z1740 100),(R Z5732 u114 114),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2505,Z7783,Z2505,Z2505⟩⟩,⟨⟨(R u71 Z333 71),Z3974,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1049,(R Z5274 u120 120),Z1049,Z1049⟩,⟨Z1951,(R (R Z5845 u115 115) u124 124),Z1951,Z1951⟩,(R u127 Z2866 127)⟩,⟨⟨Z489,(R (R Z4442 u32 32) u96 96),Z489,Z489⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5434 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2137,Z6250,Z2137,Z2137⟩,(R u126 Z3206 126)⟩,⟨⟨Z631,Z4806,Z631,Z631⟩,⟨Z1464,(R Z5577 u115 115),Z1464,Z1464⟩,⟨Z2281,Z6749,Z2281,Z2281⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z685,Z4859,Z685,Z685⟩,⟨(R u62 Z1520 62),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),Z6895,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z853 65),(R Z5027 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1846 100),(R Z5761 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1082,(R Z5322 u115 115),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5954,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z540,Z4554,Z540,Z540⟩,⟨(R u28 Z1299 28),Z5474,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z719 7),(R (R Z4892 u114 114) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),(R (R Z5634 u32 32) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2427 u63 63),Z7049,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨(R u84 Z902 84),Z5212,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5791 u109 109) u115 115),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u65 Z431 65),Z4276,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1128,Z5364,Z1128,Z1128⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,(R u57 Z3020 57)⟩,⟨⟨Z561,(R Z4624 u109 109),Z561,Z561⟩,⟨(R u28 Z1343 28),(R (R Z5510 u32 32) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2232,Z6518,Z2232,Z2232⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z758,Z4955,Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5712 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2478 u64 64),Z7349,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1921 u109 109),(R Z5819 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u126 Z2806 126)⟩,⟨⟨Z477,(R (R Z4372 u32 32) u96 96),Z477,Z477⟩,⟨(R u71 Z1167 71),(R Z5400 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z596 u92 92),Z4742,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1391 u92 92),(R Z5549 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2252,Z6658,Z2252,Z2252⟩,Z3430⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3738,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z805 u96 96),(R (R Z4987 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1753 100),(R Z5736 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z3997 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,(R (R Z5289 u109 109) u120 120),Z1056,Z1056⟩,⟨Z1965,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1965,Z1965⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z493,(R (R (R Z4450 u32 32) u96 96) u115 115),Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R (R Z5438 u32 32) u96 96) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z6306,Z2147,Z2147⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R Z650 u109 109),Z4817,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1475,(R (R Z5598 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2304,Z6789,Z2304,Z2304⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z699,(R Z4866 u124 124),Z699,Z699⟩,⟨(R u126 Z1544 126),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z268,Z3786,Z268,Z268⟩,⟨Z864,(R (R Z5034 u109 109) u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5768 u114 114),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2729⟩,⟨⟨(R u1 Z389 1),Z4196,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,(R Z5332 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5970,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z545,Z4564,Z545,Z545⟩,⟨Z1313,(R (R Z5482 u109 109) u114 114),Z1313,Z1313⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z725 7),(R (R Z4924 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1600 u96 96),(R (R (R Z5639 u32 32) u96 96) u114 114),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2435 127),Z7218,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,(R Z5220 u124 124),Z917,Z917⟩,⟨Z1879,(R Z5799 u120 120),Z1879,Z1879⟩,(R Z2771 u125 125)⟩,⟨⟨Z452,(R Z4306 u124 124),Z452,Z452⟩,⟨(R u7 Z1137 7),Z5373,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),Z6031,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z565 28),(R Z4652 u114 114),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z6578,Z2236,Z2236⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z773,(R Z4960 u114 114),Z773,Z773⟩,⟨Z1712,(R Z5719 u114 114),Z1712,Z1712⟩,⟨Z2487,Z7457,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z325 71),Z3874,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5258,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1925,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1925,Z1925⟩,Z2825⟩,⟨⟨Z481,(R (R Z4428 u32 32) u96 96),Z481,Z481⟩,⟨(R u71 Z1174 71),(R Z5413 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),Z6138,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z3193 62)⟩,⟨⟨Z606,(R (R Z4786 u32 32) u96 96),Z606,Z606⟩,⟨(R u28 Z1398 28),(R (R Z5560 u109 109) u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2261,Z6690,Z2261,Z2261⟩,Z3446⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3754,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z809 u96 96),(R Z5004 u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1779,(R Z5743 u115 115),Z1779,Z1779⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1064,(R Z5295 u120 120),Z1064,Z1064⟩,⟨Z1973,(R (R Z5864 u115 115) u124 124),Z1973,Z1973⟩,(R u57 Z2938 57)⟩,⟨⟨Z515,(R (R Z4456 u32 32) u96 96),Z515,Z515⟩,⟨(R u121 Z1270 121),Z5454,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,Z6326,Z2157,Z2157⟩,(R u127 Z3254 127)⟩,⟨⟨Z654,(R (R Z4828 u32 32) u96 96),Z654,Z654⟩,⟨Z1490,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1490,Z1490⟩,⟨Z2318,Z6852,Z2318,Z2318⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z675,(R (R (R Z4833 u32 32) u96 96) u115 115),Z675,Z675⟩,⟨(R Z1499 u125 125),(R (R Z5608 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2354 62),Z6887,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨Z194,Z3760,Z194,Z194⟩,⟨(R u1 Z823 1),Z5012,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),(R (R Z5750 u120 120) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2584 u52 52)⟩,⟨⟨(R u71 Z362 71),(R Z4042 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1074,(R (R Z5304 u115 115) u120 120),Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z5883,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z523,(R (R (R Z4463 u32 32) u96 96) u124 124),Z523,Z523⟩,⟨(R u121 Z1279 121),(R Z5462 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z704,(R Z4874 u124 124),Z704,Z704⟩,⟨Z1564,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1564,Z1564⟩,⟨Z2401,Z6928,Z2401,Z2401⟩⟩,⟨⟨Z288,Z3805,Z288,Z288⟩,⟨Z884,(R (R Z5044 u114 114) u120 120),Z884,Z884⟩,⟨(R u100 Z1855 100),(R (R Z5776 u114 114) u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2746⟩,⟨⟨(R u65 Z418 65),(R Z4246 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5994,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z553,(R Z4583 u124 124),Z553,Z553⟩,⟨(R Z1336 u92 92),(R (R Z5494 u114 114) u115 115),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2212,Z6478,Z2212,Z2212⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z742 71),(R Z4935 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z7259,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z312 7),Z3841,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z942 u20 20),(R Z5233 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R Z5807 u115 115),Z1895,Z1895⟩,(R u62 Z2781 62)⟩,⟨⟨Z461,Z4328,Z461,Z461⟩,⟨(R u7 Z1146 7),(R Z5380 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z6047,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u28 Z3081 28)⟩,⟨⟨Z577,(R (R Z4704 u115 115) u124 124),Z577,Z577⟩,⟨Z1381,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1381,Z1381⟩,⟨Z2241,Z6614,Z2241,Z2241⟩,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z785,(R (R Z4980 u32 32) u96 96),Z785,Z785⟩,⟨(R Z1734 u36 36),(R Z5728 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2502,Z7601,Z2502,Z2502⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,(R Z5266 u124 124),Z1032,Z1032⟩,⟨Z1945,(R (R Z5840 u114 114) u120 120),Z1945,Z1945⟩,Z2838⟩,⟨⟨Z486,(R (R Z4434 u32 32) u96 96),Z486,Z486⟩,⟨(R (R Z1207 u20 20) u32 32),Z5424,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),Z6190,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3203 126)⟩,⟨⟨Z624,(R (R Z4800 u32 32) u96 96),Z624,Z624⟩,⟨Z1447,(R Z5573 u114 114),Z1447,Z1447⟩,⟨Z2275,Z6726,Z2275,Z2275⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z679,(R Z4853 u114 114),Z679,Z679⟩,⟨(R u62 Z1510 62),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2362 62),Z6892,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),(R Z5018 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1796 100),Z5757,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2632⟩,⟨⟨(R u71 Z366 71),(R (R Z4070 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1078,(R (R Z5310 u120 120) u124 124),Z1078,Z1078⟩,⟨(R u7 Z1990 7),Z5923,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z531,Z4528,Z531,Z531⟩,⟨(R u28 Z1289 28),(R Z5467 u114 114),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2186,Z6378,Z2186,Z2186⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z713 7),(R Z4886 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2406,Z6987,Z2406,Z2406⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R u84 Z892 84),(R (R Z5195 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1859 100),(R (R Z5781 u115 115) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2758⟩,⟨⟨(R u65 Z427 65),(R (R Z4263 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1125,(R (R Z5348 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2024,Z6010,Z2024,Z2024⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z557,(R Z4600 u114 114),Z557,Z557⟩,⟨(R Z1340 u92 92),(R (R Z5501 u115 115) u124 124),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2226,Z6510,Z2226,Z2226⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z749 71),(R Z4949 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5709 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z7303,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z317 7),Z3860,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z948 84),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,(R (R Z5814 u120 120) u124 124),Z1903,Z1903⟩,(R u62 Z2789 62)⟩,⟨⟨Z472,Z4344,Z472,Z472⟩,⟨(R u71 Z1161 71),(R Z5390 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z593 u92 92),(R (R Z4724 u120 120) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1388 u92 92),(R Z5540 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2246,Z6638,Z2246,Z2246⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z797,(R (R Z4984 u32 32) u96 96),Z797,Z797⟩,⟨Z1743,(R Z5733 u115 115),Z1743,Z1743⟩,Z2506⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,⟨Z1051,(R Z5275 u124 124),Z1051,Z1051⟩,⟨Z1954,(R Z5848 u124 124),Z1954,Z1954⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨Z490,(R (R Z4444 u32 32) u96 96),Z490,Z490⟩,⟨Z1235,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1235,Z1235⟩,⟨Z2138,Z6266,Z2138,Z2138⟩,(R u126 Z3207 126)⟩,⟨⟨Z646,(R Z4807 u114 114),Z646,Z646⟩,⟨Z1469,(R (R Z5579 u115 115) u124 124),Z1469,Z1469⟩,⟨(R u100 Z2283 100),Z6751,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z689,Z4861,Z689,Z689⟩,⟨(R u126 Z1533 126),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u62 Z2368 62),Z6896,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z5030 u109 109) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5762 u109 109) u114 114),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R Z2637 u52 52)⟩,⟨⟨(R u71 Z370 71),(R Z4100 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1087,(R Z5324 u120 120),Z1087,Z1087⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z541,Z4556,Z541,Z541⟩,⟨(R u28 Z1300 28),(R Z5475 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2191,Z6406,Z2191,Z2191⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z720 7),(R (R Z4896 u115 115) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1595 127),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2432,Z7059,Z2432,Z2432⟩⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨(R u84 Z904 84),(R Z5216 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5794 u109 109) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R Z2767 u125 125)⟩,⟨⟨Z436,(R Z4284 u109 109),Z436,Z436⟩,⟨Z1129,(R Z5365 u109 109),Z1129,Z1129⟩,⟨Z2050,Z6026,Z2050,Z2050⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z562 28),(R (R Z4628 u109 109) u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1344 28),(R (R Z5511 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2233,Z6522,Z2233,Z2233⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z762,Z4956,Z762,Z762⟩,⟨(R u65 Z1703 65),Z5713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z7366,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5243 u32 32) u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1922 u109 109),(R (R Z5821 u109 109) u124 124),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u126 Z2807 126)⟩,⟨⟨Z478,(R Z4392 u109 109),Z478,Z478⟩,⟨(R u71 Z1169 71),(R Z5401 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6086,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u62 Z3190 62)⟩,⟨⟨(R Z597 u92 92),(R Z4749 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1392 u92 92),(R Z5551 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2254,Z6670,Z2254,Z2254⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3739,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z806,(R (R (R Z4988 u32 32) u96 96) u120 120),Z806,Z806⟩,⟨Z1756,(R Z5739 u114 114),Z1756,Z1756⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z3998 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1058,(R (R Z5290 u109 109) u124 124),Z1058,Z1058⟩,⟨Z1966,(R (R Z5857 u114 114) u120 120),Z1966,Z1966⟩,(R Z2902 u64 64)⟩,⟨⟨Z503,(R (R (R Z4451 u32 32) u96 96) u115 115),Z503,Z503⟩,⟨(R u57 Z1251 57),(R (R Z5439 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2149,Z6314,Z2149,Z2149⟩,(R u127 Z3244 127)⟩,⟨⟨(R Z651 u109 109),(R Z4818 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1484,(R (R Z5599 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2310,Z6794,Z2310,Z2310⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z700,Z4869,Z700,Z700⟩,⟨(R u126 Z1545 126),(R (R Z5621 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z269,Z3787,Z269,Z269⟩,⟨Z871,(R Z5036 u114 114),Z871,Z871⟩,⟨(R u100 Z1851 100),(R Z5769 u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2735⟩,⟨⟨(R u1 Z392 1),(R (R Z4202 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1104,(R Z5338 u124 124),Z1104,Z1104⟩,⟨(R u71 Z2012 71),Z5974,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z546,(R Z4568 u114 114),Z546,Z546⟩,⟨Z1319,(R (R Z5486 u109 109) u124 124),Z1319,Z1319⟩,⟨Z2200,Z6431,Z2200,Z2200⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z733 71),Z4926,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),Z1659,Z1659⟩,⟨(R u127 Z2437 127),Z7220,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z935,(R (R Z5222 u32 32) u96 96),Z935,Z935⟩,⟨Z1885,(R Z5800 u124 124),Z1885,Z1885⟩,Z2772⟩,⟨⟨Z453,(R Z4308 u124 124),Z453,Z453⟩,⟨(R u7 Z1139 7),(R Z5374 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2057 100),Z6041,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z566 28),(R Z4666 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1352,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1352,Z1352⟩,⟨Z2237,Z6582,Z2237,Z2237⟩,Z3385⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z776,(R Z4964 u124 124),Z776,Z776⟩,⟨Z1718,(R Z5723 u124 124),Z1718,Z1718⟩,⟨Z2489,Z7508,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5260 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1928,(R (R Z5828 u109 109) u115 115),Z1928,Z1928⟩,Z2826⟩,⟨⟨Z482,(R (R Z4429 u32 32) u96 96),Z482,Z482⟩,⟨(R u71 Z1175 71),(R (R Z5415 u120 120) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6155,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z609,Z4789,Z609,Z609⟩,⟨(R u28 Z1404 28),(R Z5562 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2269,Z6698,Z2269,Z2269⟩,Z3449⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3756,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z810 u96 96),Z5005,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1782,(R (R Z5744 u115 115) u120 120),Z1782,Z1782⟩,Z2566⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1067,(R Z5296 u124 124),Z1067,Z1067⟩,⟨Z1974,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1974,Z1974⟩,(R u57 Z2939 57)⟩,⟨⟨Z517,(R (R (R Z4458 u32 32) u96 96) u120 120),Z517,Z517⟩,⟨(R u121 Z1271 121),(R Z5456 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,Z6334,Z2159,Z2159⟩,(R u127 Z3255 127)⟩,⟨⟨Z655,(R (R Z4829 u32 32) u96 96),Z655,Z655⟩,⟨(R Z1495 u125 125),(R (R (R Z5603 u32 32) u96 96) u115 115),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2319,Z6869,Z2319,Z2319⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z676,(R (R Z4834 u32 32) u96 96),Z676,Z676⟩,⟨Z1500,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1500,Z1500⟩,⟨(R u62 Z2356 62),Z6888,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),Z5014,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5754,Z1791,Z1791⟩,Z2585⟩,⟨⟨(R u71 Z363 71),Z4058,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1075,(R (R Z5305 u115 115) u124 124),Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z5891,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z525,(R (R (R Z4464 u32 32) u96 96) u124 124),Z525,Z525⟩,⟨(R u121 Z1280 121),Z5464,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z6366,Z2180,Z2180⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z705,(R (R Z4881 u109 109) u124 124),Z705,Z705⟩,⟨Z1565,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z1565,Z1565⟩,⟨Z2402,Z6955,Z2402,Z2402⟩⟩,⟨⟨Z289,Z3806,Z289,Z289⟩,⟨(R Z885 u20 20),(R (R Z5045 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5777 u114 114) u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2749⟩,⟨⟨(R u65 Z421 65),(R Z4248 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1114,(R (R Z5345 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5998,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z554 28),(R Z4584 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1337 u92 92),(R Z5495 u114 114),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z745 71),(R (R Z4939 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z7261,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R (R Z5236 u32 32) u96 96),Z943,Z943⟩,⟨Z1897,(R (R Z5808 u115 115) u120 120),Z1897,Z1897⟩,(R u62 Z2783 62)⟩,⟨⟨Z467,Z4329,Z467,Z467⟩,⟨(R u7 Z1148 7),Z5383,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6054,Z2071,Z2071⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z579,(R Z4714 u124 124),Z579,Z579⟩,⟨Z1384,Z5532,Z1384,Z1384⟩,⟨Z2242,Z6618,Z2242,Z2242⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z788,(R (R Z4981 u32 32) u96 96),Z788,Z788⟩,⟨(R Z1735 u36 36),(R (R Z5729 u109 109) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2503,Z7639,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,(R Z5271 u114 114),Z1044,Z1044⟩,⟨Z1948,(R (R Z5841 u114 114) u124 124),Z1948,Z1948⟩,(R Z2851 u63 63)⟩,⟨⟨Z487,(R (R Z4436 u32 32) u96 96),Z487,Z487⟩,⟨(R u84 Z1209 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2131 u109 109),Z6218,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3204 126)⟩,⟨⟨Z625,Z4802,Z625,Z625⟩,⟨Z1455,(R (R Z5574 u114 114) u120 120),Z1455,Z1455⟩,⟨(R u100 Z2277 100),Z6731,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z680,(R Z4856 u120 120),Z680,Z680⟩,⟨(R u62 Z1518 62),(R (R Z5613 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2364 62),Z6893,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),(R Z5019 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u115 115),(R Z5758 u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2633⟩,⟨⟨(R u71 Z367 71),(R (R Z4072 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1079,(R (R Z5314 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5927,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z535,(R Z4532 u114 114),Z535,Z535⟩,⟨(R u28 Z1290 28),(R Z5468 u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2187,Z6383,Z2187,Z2187⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),(R Z4887 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5632 u32 32) u96 96) u114 114),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2425 u63 63),Z6988,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨Z895,(R Z5206 u124 124),Z895,Z895⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5784 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2761⟩,⟨⟨(R u65 Z428 65),(R (R Z4264 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1126,(R (R (R Z5349 u32 32) u96 96) u120 120),Z1126,Z1126⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u28 Z558 28),(R Z4604 u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1341,(R Z5503 u120 120),Z1341,Z1341⟩,⟨Z2228,Z6514,Z2228,Z2228⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z751 71),(R Z4950 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5710,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),Z7328,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3861,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z969 u115 115),(R (R Z5240 u32 32) u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1909,(R (R Z5817 u109 109) u114 114),Z1909,Z1909⟩,(R u62 Z2790 62)⟩,⟨⟨Z473,(R Z4348 u114 114),Z473,Z473⟩,⟨(R u71 Z1163 71),(R (R Z5395 u109 109) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6071,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3181 62)⟩,⟨⟨Z594,(R (R Z4738 u32 32) u96 96),Z594,Z594⟩,⟨(R Z1389 u92 92),(R Z5543 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z6642,Z2248,Z2248⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z799,(R (R (R Z4985 u32 32) u96 96) u114 114),Z799,Z799⟩,⟨(R u100 Z1749 100),Z5734,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2507⟩,⟨⟨(R u7 Z335 7),Z3986,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1053,(R Z5283 u124 124),Z1053,Z1053⟩,⟨Z1957,(R (R Z5850 u120 120) u124 124),Z1957,Z1957⟩,Z2888⟩,⟨⟨Z491,(R (R (R Z4446 u32 32) u96 96) u114 114),Z491,Z491⟩,⟨(R u57 Z1239 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,Z6274,Z2140,Z2140⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z647 u109 109),(R Z4811 u124 124),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1470,(R Z5582 u124 124),Z1470,Z1470⟩,⟨(R u100 Z2286 100),Z6760,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z692,(R Z4862 u114 114),Z692,Z692⟩,⟨(R u126 Z1535 126),(R (R Z5618 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z6897,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z247,Z3783,Z247,Z247⟩,⟨(R u65 Z856 65),(R Z5032 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1848 100),(R (R Z5763 u109 109) u115 115),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2719⟩,⟨⟨Z386,(R Z4104 u115 115),Z386,Z386⟩,⟨Z1088,(R Z5325 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5962,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z543,(R Z4560 u109 109),Z543,Z543⟩,⟨(R u28 Z1302 28),(R Z5479 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2194,Z6415,Z2194,Z2194⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u7 Z722 7),(R Z4899 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1597 127),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2433 127),Z7158,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z297,Z3829,Z297,Z297⟩,⟨Z907,Z5218,Z907,Z907⟩,⟨(R u100 Z1866 100),(R Z5796 u114 114),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2769 u125 125)⟩,⟨⟨Z440,Z4288,Z440,Z440⟩,⟨(R u7 Z1132 7),Z5366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),Z6029,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z4632 u109 109) u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),(R (R Z5512 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2234,Z6570,Z2234,Z2234⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z765,(R Z4958 u109 109),Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z5715 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2480 u64 64),Z7384,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1923 u109 109),(R (R Z5824 u109 109) u114 114),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u126 Z2818 126)⟩,⟨⟨Z479,Z4408,Z479,Z479⟩,⟨(R u71 Z1171 71),(R (R Z5406 u114 114) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6114,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z598 u92 92),(R (R Z4771 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1393,(R Z5557 u124 124),Z1393,Z1393⟩,⟨Z2255,Z6674,Z2255,Z2255⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3741,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z807 u96 96),(R (R (R Z4989 u32 32) u96 96) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1763 u114 114),(R (R Z5740 u114 114) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z3999 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1060,(R Z5292 u114 114),Z1060,Z1060⟩,⟨Z1971,(R (R Z5858 u114 114) u124 124),Z1971,Z1971⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z512,(R (R (R Z4452 u32 32) u96 96) u115 115),Z512,Z512⟩,⟨(R u121 Z1265 121),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6318,Z2151,Z2151⟩,(R u127 Z3245 127)⟩,⟨⟨Z652,(R Z4824 u124 124),Z652,Z652⟩,⟨Z1485,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1485,Z1485⟩,⟨Z2313,Z6795,Z2313,Z2313⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z701,(R Z4870 u114 114),Z701,Z701⟩,⟨(R u126 Z1546 126),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z6923,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z270,Z3789,Z270,Z270⟩,⟨Z873,(R Z5037 u115 115),Z873,Z873⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5770,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2740⟩,⟨⟨(R u1 Z398 1),(R (R Z4204 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,(R (R Z5341 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5978,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z549 28),(R Z4572 u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1320,(R Z5488 u114 114),Z1320,Z1320⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z736 71),(R Z4929 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z7221,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3837,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z938 u20 20),(R Z5227 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R (R Z5802 u114 114) u115 115),Z1888,Z1888⟩,(R u62 Z2774 62)⟩,⟨⟨Z456,(R (R Z4318 u32 32) u96 96),Z456,Z456⟩,⟨(R u7 Z1141 7),Z5375,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6042,Z2058,Z2058⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z573,(R Z4668 u124 124),Z573,Z573⟩,⟨Z1358,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1358,Z1358⟩,⟨Z2238,Z6586,Z2238,Z2238⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z779 u32 32),(R (R Z4966 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1720,(R Z5725 u109 109),Z1720,Z1720⟩,⟨Z2493,Z7518,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z327 71),Z3876,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5261,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,(R (R (R Z5830 u109 109) u115 115) u124 124),Z1931,Z1931⟩,Z2829⟩,⟨⟨Z483,(R (R Z4430 u32 32) u96 96),Z483,Z483⟩,⟨Z1177,(R (R Z5418 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z6173,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z615,Z4790,Z615,Z615⟩,⟨(R u28 Z1410 28),(R (R Z5563 u109 109) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2270 100),Z6713,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3454⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3757,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z811,(R Z5006 u114 114),Z811,Z811⟩,⟨(R Z1787 u36 36),(R (R Z5745 u115 115) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2570⟩,⟨⟨(R u7 Z343 7),Z4014,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1070,(R (R Z5298 u114 114) u115 115),Z1070,Z1070⟩,⟨Z1975,(R (R Z5869 u120 120) u124 124),Z1975,Z1975⟩,(R u57 Z2940 57)⟩,⟨⟨Z518,(R (R (R Z4460 u32 32) u96 96) u120 120),Z518,Z518⟩,⟨(R u121 Z1274 121),Z5457,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2161,Z6338,Z2161,Z2161⟩,(R u127 Z3256 127)⟩,⟨⟨Z657,(R (R (R Z4830 u32 32) u96 96) u109 109),Z657,Z657⟩,⟨(R Z1496 u125 125),(R (R Z5604 u32 32) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2320,Z6884,Z2320,Z2320⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38362 ok38362)
