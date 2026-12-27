import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s21448 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150566928849641881624) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 9371954912317672259668) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564384967) (lf 130855843250256) (lf 14564384967) (lf 14564384967)) (lf 17114783927)) (node (node (lf 385055) (lf 8412679153700431380508) (lf 385055) (lf 385055)) (node (lf 3959775259) (lf 9372063005305799114848) (lf 3959775259) (lf 3959775259)) (lf 17114521759) (lf 3244321)) (node (node (lf 48929945346069) (lf 8634058105779951190060) (lf 48929945346069) (lf 48929945346069)) (node (lf 14430036163) (lf 1130514568553513002) (lf 14430036163) (lf 14430036163)) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 10805813401) (lf 9150503897146556252218) (lf 10805813401) (lf 10805813401)) (node (lf 5436465227) (lf 130851950936086) (lf 5436465227) (lf 5436465227)) (lf 140203907735727) (lf 1035951068658057312))) (node (node (node (lf 1597603) (lf 9371981900930087698456) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 8855419057754612645974) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 8781695128555888640080) (lf 66526963769369) (lf 66526963769369)) (lf 2056411)) (node (node (lf 2214731785) (lf 9150611967044938924060) (lf 2214731785) (lf 2214731785)) (node (lf 12819325111) (lf 9372063010803357253738) (lf 12819325111) (lf 12819325111)) (lf 123709890896033) (lf 3227975)) (node (node (lf 972865490711117960) (lf 8855473077860397006892) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15638143173) (lf 1130531063778312272) (lf 15638143173) (lf 15638143173)) (lf 16712016103) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 8634112156672061128762) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 936836688792387616) (lf 1712209) (lf 1712209)) (lf 62129454063665) (lf 1144050653854679160))) (node (node (node (lf 73735) (lf 9150359765465805717532) (lf 73735) (lf 73735)) (node (lf 1369155862660497424) (lf 9372062999808240975958) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 50033349713947) (lf 9445881521099734106302)) (node (node (lf 14161191059) (lf 8855256905078282829868) (lf 14161191059) (lf 14161191059)) (node (lf 2097312) (lf 1130517865075179532) (lf 2097312) (lf 2097312)) (lf 15772442787) (lf 3359067)) (node (node (lf 88521223397517) (lf 8634031089679745056822) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291179273090748661770) (lf 7969930263337716285448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130307900137643) (lf 1035913685262712860)) (node (node (lf 12282290339) (lf 9150566957436944203852) (lf 12282290339) (lf 12282290339)) (node (lf 5839167571) (lf 7969903258232626429990) (lf 5839167571) (lf 5839167571)) (lf 974931) (lf 8412490000317058220056))) (node (node (node (lf 221195) (lf 8855274910680699322396) (lf 221195) (lf 221195)) (node (lf 11946721428) (lf 9371999951612480929882) (lf 11946721428) (lf 11946721428)) (lf 15101305037) (lf 3350935)) (node (node (lf 10537312389) (lf 8855355984270085161004) (lf 10537312389) (lf 10537312389)) (node (lf 13758931139) (lf 1130514567882424352) (lf 13758931139) (lf 13758931139)) (lf 57731273252903) (lf 3506533)) (node (node (lf 10805829787) (lf 9150593966940080570422) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 130851279847436) (lf 44535388921869) (lf 44535388921869)) (lf 15906480301) (lf 1026932874287022156)) (node (node (lf 1400875) (lf 8265105231896812109908) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 1044953867785797680) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8523817079) (lf 8412670144302153367576)))) (node (node (node (node (lf 548875) (lf 8634085116382599184408) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 9150611997831264501844) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036119) (lf 8560199085085080240196) (lf 14430036119) (lf 14430036119)) (lf 9372063017957162926262)) (node (node (lf 1433745) (lf 9371909845535072895004) (lf 1433745) (lf 1433745)) (node (lf 105015911211163) (lf 9150639028225121796196) (lf 105015911211163) (lf 105015911211163)) (lf 1144037465285836958) (lf 3309863)) (node (node (lf 48929945329673) (lf 8412724198492798189612) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503909063) (lf 2056240) (lf 15503909063) (lf 15503909063)) (lf 9076870068535266164902) (lf 3408249)) (node (node (lf 15100813465) (lf 8855392020763685584954) (lf 15100813465) (lf 15100813465)) (node (lf 7449731147) (lf 8560181045397803286550) (lf 7449731147) (lf 7449731147)) (lf 140203773485263) (lf 1144037459715145824))) (node (node (node (lf 4630585349) (lf 9150666008041444212760) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8855446079352376918102) (lf 7449468967) (lf 7449468967)) (lf 16711885015) (lf 2056413)) (node (node (lf 5436088337) (lf 8855491083462813499420) (lf 5436088337) (lf 5436088337)) (node (lf 12819292335) (lf 1130494775062216712) (lf 12819292335) (lf 12819292335)) (lf 6913040483) (lf 3195211)) (node (node (lf 102815008792731) (lf 9150638997438796218412) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564335753) (lf 82472499068936) (lf 14564335753) (lf 14564335753)) (lf 1908965) (lf 918817895927611416)) (node (node (lf 15369281699) (lf 8855491099955487916090) (lf 15369281699) (lf 15369281699)) (node (lf 14027448525) (lf 127554087092256) (lf 14027448525) (lf 14027448525)) (lf 13577312605488242360368) (lf 7895909108658213191704))) (node (node (node (lf 1122439) (lf 7896026204447548293148) (lf 1122439) (lf 1122439)) (node (lf 1532083) (lf 9150593986731289870426) (lf 1532083) (lf 1532083)) (lf 1558295504352788506) (lf 2105599)) (node (node (lf 14161240211) (lf 8264979109117012951084) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1130512368188047382) (lf 13356277955) (lf 13356277955)) (lf 1603338648727339076) (lf 3490139)) (node (node (lf 88521223348365) (lf 8486466144289054965814) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410282221763) (lf 7231799293808627335180) (lf 120410282221763) (lf 120410282221763)) (lf 9224444023324234498218) (lf 954857688062918700)) (node (node (lf 15503646887) (lf 8486529206778466173004) (lf 15503646887) (lf 15503646887)) (node (lf 5839151123) (lf 114360618450986) (lf 5839151123) (lf 5839151123)) (lf 2056439) (lf 9371720692151699734552))) (node (node (node (lf 42334217805837) (lf 8412634117704157593628) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 8486529217773582450784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832738461) (lf 3383707)) (node (node (lf 47832447000599) (lf 8265096202707324796972) (lf 47832447000599) (lf 47832447000599)) (node (lf 14295867589) (lf 1130512369127571492) (lf 14295867589) (lf 14295867589)) (lf 65428391780391) (lf 3359083)) (node (node (lf 10671579287) (lf 9371972910223507357750) (lf 10671579287) (lf 10671579287)) (node (lf 114912724082829) (lf 8781623033578455236620) (lf 114912724082829) (lf 114912724082829)) (lf 69826572574827) (lf 1026937272333533268)) (node (node (lf 90068884532267569981440010) (lf 8855401042256591503444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237781) (lf 114362363281476) (lf 121510599237781) (lf 121510599237781)) (lf 8523800679) (lf 9150539907251877609496)))) (node (node (node (node (lf 1204357) (lf 8486529178191163850776) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9150621005030519259220) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 8781560015069509140550) (lf 66526426882133) (lf 66526426882133)) (lf 206716307161176)) (node (node (lf 1695879) (lf 8486511165991677591580) (lf 1695879) (lf 1695879)) (node (lf 1126002723126591642) (lf 9372063007504822370404) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 193520556769360) (lf 3178801)) (node (node (lf 10330573015638421454856) (lf 9150593961442522431532) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13356277897) (lf 16846094424) (lf 13356277897) (lf 13356277897)) (lf 66527500755045) (lf 3506553)) (node (node (lf 2885984291) (lf 8855419042361449857082) (lf 2885984291) (lf 2885984291)) (node (lf 1712335) (lf 8560262110191096102934) (lf 1712335) (lf 1712335)) (lf 8855513644349823500462) (lf 1117018060974129252))) (node (node (node (lf 9463472261) (lf 6862963500321660567580) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 8855464093750886432854) (lf 16040452267) (lf 16040452267)) (lf 16711885013) (lf 140754267504860)) (node (node (lf 14026940557) (lf 9372062967922403770396) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 1130514566271811592) (lf 17114325151) (lf 17114325151)) (lf 15504023779) (lf 3375445)) (node (node (lf 120409073901723) (lf 9372062976718496792620) (lf 120409073901723) (lf 120409073901723)) (node (lf 972891882010476680) (lf 7969759126551875895304) (lf 972891882010476680) (lf 972891882010476680)) (lf 2040041) (lf 1026904286984699928)) (node (node (lf 1351813) (lf 9372026955618059157562) (lf 1351813) (lf 1351813)) (node (lf 16174948557) (lf 93469494558756) (lf 16174948557) (lf 16174948557)) (lf 132507057856721) (lf 8855139800492854706200))) (node (node (node (lf 9739988966106397196292) (lf 8855256896282189807644) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 8855464095949909688410) (lf 12282388643) (lf 12282388643)) (lf 14698569883) (lf 17248952545)) (node (node (lf 10268876947) (lf 8855274919476792344620) (lf 10268876947) (lf 10268876947)) (node (lf 13624729795) (lf 1130496975293464602) (lf 13624729795) (lf 13624729795)) (lf 1603338648727093284) (lf 3440993)) (node (node (lf 990879889489084564) (lf 8412697182392592056374) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206509461699) (lf 87970325725196) (lf 129206509461699) (lf 129206509461699)) (lf 16175177963) (lf 1080958477629521964)) (node (node (lf 15637733513) (lf 8634112166567665778764) (lf 15637733513) (lf 15637733513)) (node (lf 14295916739) (lf 8781505956480817807402) (lf 14295916739) (lf 14295916739)) (lf 2056419) (lf 7896044216647034552344))) (node (node (node (lf 112711552966797) (lf 8265096193911231774748) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 9371972933313251541088) (lf 105015642742935) (lf 105015642742935)) (lf 17114603739) (lf 3326217)) (node (node (lf 118209782145171) (lf 8855392013067104190508) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543813) (lf 16845684774) (lf 15369543813) (lf 15369543813)) (lf 108203214755541699262988326) (lf 3162479)) (node (node (lf 1302679) (lf 8855491097756464660534) (lf 1302679) (lf 1302679)) (node (lf 121510062301325) (lf 87970996813846) (lf 121510062301325) (lf 121510062301325)) (lf 61030076833871) (lf 1080980467862077524)) (node (node (lf 129205167055019) (lf 8634058127770183745620) (lf 129205167055019) (lf 129205167055019)) (node (lf 990909030104334484) (lf 127556637229126) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986798647) (lf 8486466127796380549144)))) (node (node (node (node (lf 1335431) (lf 9371972893730832941080) (lf 1335431) (lf 1335431)) (node (lf 129753983254668) (lf 9150666041026793046100) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526426882073) (lf 8781623067663315697738) (lf 66526426882073) (lf 66526426882073)) (lf 140754200477912)) (node (node (lf 927837191354318982) (lf 9371954881531346681884) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1564735) (lf 9372026979807314968678) (lf 1564735) (lf 1564735)) (lf 1585320401054597152) (lf 3522871)) (node (node (lf 119307817394313) (lf 8855464070661142249516) (lf 119307817394313) (lf 119307817394313)) (node (lf 15637995657) (lf 1130514570432561222) (lf 15637995657) (lf 15637995657)) (lf 15638257893) (lf 3416479)) (node (node (lf 12013838499) (lf 8486529196882861523002) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 127553684439066) (lf 16040714443) (lf 16040714443)) (lf 1974385) (lf 1080992560946429963))) (node (node (node (lf 11074183301) (lf 8412490002516081475612) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 9371981935014948159574) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 136904298930329) (lf 210015244697662)) (node (node (lf 936836693155217544) (lf 8264961094718503436332) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1556640) (lf 1130494775330652172) (lf 1556640) (lf 1556640)) (lf 15772475619) (lf 3490133)) (node (node (lf 981886983952621714) (lf 9371783759039157452854) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1044953874766004360) (lf 130851011411976) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1630363545429098538) (lf 1143997877296545816)) (node (node (lf 1368103) (lf 8265105227498765598796) (lf 1368103) (lf 1368103)) (node (lf 15101206673) (lf 114360350015526) (lf 15101206673) (lf 15101206673)) (lf 1153054011731837136) (lf 7527046284777389129752))) (node (node (node (lf 1122437) (lf 8264979100320919928860) (lf 1122437) (lf 1122437)) (node (lf 12013838485) (lf 8855473103149164445786) (lf 12013838485) (lf 12013838485)) (lf 14832853205) (lf 3187075)) (node (node (lf 117108525703317) (lf 7896125292435443646508) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235375299) (lf 1130514567479771162) (lf 15235375299) (lf 15235375299)) (lf 1062977070777794724) (lf 3375461)) (node (node (lf 1302559) (lf 9371927874227233570870) (lf 1302559) (lf 1302559)) (node (lf 1053955576194228418) (lf 111060070252556) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16175177957) (lf 1116992772206690358)) (node (node (lf 127554490237064) (lf 9150639015030982262860) (lf 127554490237064) (lf 127554490237064)) (node (lf 14430134419) (lf 13959299120) (lf 14430134419) (lf 14430134419)) (lf 1859763) (lf 8855355973274968883224))) (node (node (node (lf 918828892453707908) (lf 8855392004271011168284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1107989974220161190) (lf 9150639026026098540640) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 17114554583) (lf 3244303)) (node (node (lf 7896026205551489900678) (lf 8412679162496524402732) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12027664488512300269574) (lf 1130522264866586662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 127008828350631) (lf 3441009)) (node (node (lf 10625473221738958618640) (lf 9372026953419035902006) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8707854109071898132620) (lf 108861718052886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735783) (lf 1008926172358901850)) (node (node (lf 1053944579064430763) (lf 8486511196778003169364) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12618104419557713788998) (lf 127556905664586) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16712130775) (lf 9371909843336049639448))))) (node (node (node (node (node (lf 548869) (lf 9371927857734559154200) (lf 548869) (lf 548869)) (node (lf 3288703019) (lf 8486529211176512684116) (lf 3288703019) (lf 3288703019)) (node (lf 16577667287) (lf 127557845188696) (lf 16577667287) (lf 16577667287)) (lf 16577781975)) (node (node (lf 81605370723245044590002182) (lf 8634040082585348653084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32439015923739) (lf 8855473108646722584676) (lf 32439015923739) (lf 32439015923739)) (lf 1144037465285902542) (lf 3162407)) (node (node (lf 18143619768329) (lf 8855419034664868462636) (lf 18143619768329) (lf 18143619768329)) (node (lf 15503777987) (lf 1130517867088445482) (lf 15503777987) (lf 15503777987)) (lf 9076870068535266394278) (lf 3506547)) (node (node (lf 10805813393) (lf 7896161328929044070458) (lf 10805813393) (lf 10805813393)) (node (lf 5436465223) (lf 7453367393773962166294) (lf 5436465223) (lf 5436465223)) (lf 140203773485287) (lf 1053965467167572064))) (node (node (node (lf 873787397950718084) (lf 8855491081263790243864) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154468903) (lf 9150566962934502342742) (lf 3154468903) (lf 3154468903)) (node (lf 14564384981) (lf 8781695132953935151192) (lf 14564384981) (lf 14564384981)) (lf 2056379)) (node (node (lf 3288473609) (lf 9371972895929856196636) (lf 3288473609) (lf 3288473609)) (node (lf 12819325103) (lf 9372063014101892137072) (lf 12819325103) (lf 12819325103)) (lf 141302345375905) (lf 3293511)) (node (node (lf 1269787) (lf 9150620983040286703660) (lf 1269787) (lf 1269787)) (node (lf 14564237449) (lf 1130531064315183192) (lf 14564237449) (lf 14564237449)) (lf 1908967) (lf 3473791)) (node (node (lf 1351717) (lf 8855473085556978401338) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 1071944679626768416) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792662138960) (lf 6346382606463792283672))) (node (node (node (lf 188423) (lf 9371720694350722990108) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 8412724223781565628506) (lf 1466419) (lf 1466419)) (lf 190221619183690) (lf 17249067257)) (node (node (lf 10403111059) (lf 9150404810258172526636) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 1130496975025029142) (lf 1597507) (lf 1597507)) (lf 8634112179769926238370) (lf 3391835)) (node (node (lf 121506840682651) (lf 8855392018564662329398) (lf 121506840682651) (lf 121506840682651)) (node (lf 99740291233317385855918090) (lf 8560262102494514708488) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411765419) (lf 1080949681536499740)) (node (node (lf 15503515811) (lf 9371927886321861476428) (lf 15503515811) (lf 15503515811)) (node (lf 6107603027) (lf 8560199068592405823526) (lf 6107603027) (lf 6107603027)) (lf 811091) (lf 8633850929201975492632))) (node (node (node (lf 352267) (lf 9150422815860589019164) (lf 352267) (lf 352267)) (node (lf 1343636) (lf 9150666044325327929434) (lf 1343636) (lf 1343636)) (lf 15101304989) (lf 3482023)) (node (node (lf 14295474325) (lf 9150503889449974857772) (lf 14295474325) (lf 14295474325)) (node (lf 14295802051) (lf 1130531060557086752) (lf 14295802051) (lf 14295802051)) (lf 61029808365639) (lf 3359079)) (node (node (lf 10805829783) (lf 8486529194683838267446) (lf 10805829783) (lf 10805829783)) (node (lf 42336231399437) (lf 8560172032700990390284) (lf 42336231399437) (lf 42336231399437)) (lf 8855504637150434525356) (lf 1035940073541779532)) (node (node (lf 58827831877675) (lf 8412679184486756958292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531270608053633044) (lf 1071975465952673840) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147495) (lf 8486457120597125791768)))) (node (node (node (node (lf 548899) (lf 8855446045267516456984) (lf 548899) (lf 548899)) (node (lf 3288703013) (lf 9371972926716181774420) (lf 3288703013) (lf 3288703013)) (node (lf 9076770979996205891734) (lf 8781695121958818873412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2039929)) (node (node (lf 1695889) (lf 8265123215508996046876) (lf 1695889) (lf 1695889)) (node (lf 1126004372998078634) (lf 9371999957110039068772) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1144037465017401502) (lf 3326247)) (node (node (lf 48930482233353) (lf 8486511174787770613804) (lf 48930482233353) (lf 48930482233353)) (node (lf 127008023044291) (lf 16845946950) (lf 127008023044291) (lf 127008023044291)) (lf 9076870067985174806694) (lf 3424633)) (node (node (lf 15100813457) (lf 8412679170193105797178) (lf 15100813457) (lf 15100813457)) (node (lf 7449731143) (lf 7674755344256643710998) (lf 7449731143) (lf 7449731143)) (lf 140203773452495) (lf 1035953267681312868))) (node (node (node (lf 2483134469) (lf 9372026936926361485336) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 9150593984532266614870) (lf 7449600047) (lf 7449600047)) (lf 14564384921) (lf 2105581)) (node (node (lf 5436219409) (lf 9150638988642703196188) (lf 5436219409) (lf 5436219409)) (node (lf 12819292319) (lf 1130496974085505032) (lf 12819292319) (lf 12819292319)) (lf 7181475939) (lf 3391821)) (node (node (lf 120407194837147) (lf 9371999926323713490988) (lf 120407194837147) (lf 120407194837147)) (node (lf 15638077577) (lf 8559964864919107715080) (lf 15638077577) (lf 15638077577)) (lf 16712081641) (lf 954846692946640920)) (node (node (lf 1417381) (lf 9150639005135377612858) (lf 1417381) (lf 1417381)) (node (lf 15101206735) (lf 8560172043696106668064) (lf 15101206735) (lf 15101206735)) (lf 1657386792259289136) (lf 8264843990133075312664))) (node (node (node (lf 1237127) (lf 8264961085922410414108) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 9371954915616207143002) (lf 1466531) (lf 1466531)) (lf 1558295504352788506) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 8412553061706957799468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1130514567211335702) (lf 13624713411) (lf 13624713411)) (lf 1603338648727339044) (lf 3318163)) (node (node (lf 121506840682645) (lf 8855401025763917086774) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206375243971) (lf 7453160222693544607756) (lf 129206375243971) (lf 129206375243971)) (lf 9224444023324234301610) (lf 963864887317676076)) (node (node (lf 8486322024707295297670) (lf 8855464088253328293964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107586627) (lf 118758665027626) (lf 6107586627) (lf 6107586627)) (lf 2023651) (lf 7822239225953552613400))) (node (node (node (lf 80999653353768227677749252) (lf 8633995046589074866204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 8634103170363527299168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8265136760400524181660) (lf 3178761)) (node (node (lf 118207768879251) (lf 8412670155297269645356) (lf 118207768879251) (lf 118207768879251)) (node (lf 13758931077) (lf 1130517866685792292) (lf 13758931077) (lf 13758931077)) (lf 61029808136231) (lf 3391851)) (node (node (lf 12819095707) (lf 8855473083357955145782) (lf 12819095707) (lf 12819095707)) (node (lf 130305886871749) (lf 8781695091172493295628) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574823) (lf 1035944471588290644)) (node (node (lf 129204227498147) (lf 9150548947436481200212) (lf 129204227498147) (lf 129204227498147)) (node (lf 990910679573217476) (lf 118760409858116) (lf 990910679573217476) (lf 990910679573217476)) (lf 8523800663) (lf 9371900836136794882072)))) (node (node (node (node (lf 1335429) (lf 8634103130781108699160) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 9371981933915436531796) (lf 95119165653132) (lf 95119165653132)) (node (lf 48934106603545) (lf 8781623065464292442182) (lf 48934106603545) (lf 48934106603545)) (lf 206716307046488)) (node (node (lf 1433759) (lf 8634085118581622439964) (lf 1433759) (lf 1433759)) (node (lf 483373) (lf 8855491124144743727206) (lf 483373) (lf 483373)) (lf 193520556769312) (lf 3211569)) (node (node (lf 88520954929301) (lf 9371954890327439704108) (lf 88520954929301) (lf 88520954929301)) (node (lf 15638077639) (lf 16846274670) (lf 15638077639) (lf 15638077639)) (lf 66528037642343) (lf 3539321)) (node (node (lf 2886000675) (lf 8412724206189379584058) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 7969741122048971030554) (lf 16040730831) (lf 16040730831)) (lf 9372026984762365821102) (lf 1144039658738401380))) (node (node (node (lf 10000343173) (lf 7822194192156302082076) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 9150611998930776129622) (lf 12819226791) (lf 12819226791)) (lf 14564368537) (lf 2089087)) (node (node (lf 10805715081) (lf 6863008545114027376684) (lf 10805715081) (lf 10805715081)) (node (lf 140200551866551) (lf 1130517864806744072) (lf 140200551866551) (lf 140200551866551)) (lf 15772459235) (lf 3391829)) (node (node (lf 837756402579759250) (lf 8412553067204515938358) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1044949476048404616) (lf 114358336749576) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1925227) (lf 1035911486239457304)) (node (node (lf 1876133) (lf 9372062984415078187066) (lf 1876133) (lf 1876133)) (node (lf 14027432081) (lf 11006246948) (lf 14027432081) (lf 14027432081)) (lf 141303419314385) (lf 9150287705672744402968))) (node (node (node (lf 1188959098322862084) (lf 9371765730346996776988) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282388627) (lf 9150612001129799385178) (lf 12282388627) (lf 12282388627)) (lf 14698504347) (lf 2105585)) (node (node (lf 10537312403) (lf 9150422824656682041388) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 137999044444186) (lf 14161600707) (lf 14161600707)) (lf 1062977070778040516) (lf 3473761)) (node (node (lf 990879889489084556) (lf 8634058111277509328950) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129207314800843) (lf 93467883945996) (lf 129207314800843) (lf 129207314800843)) (lf 15906726117) (lf 1116987274648551468)) (node (node (lf 15637717129) (lf 8855473095452583051340) (lf 15637717129) (lf 15637717129)) (node (lf 14295916691) (lf 8560172049193664806954) (lf 14295916691) (lf 14295916691)) (lf 2056403) (lf 8412553050711841521688))) (node (node (node (lf 774704907479523460) (lf 8412670146501176623132) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802505322663) (lf 8855473106447699329120) (lf 135802505322663) (lf 135802505322663)) (lf 15101255887) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 9150539918246993887276) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747289221) (lf 1130512369261789222) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777095) (lf 3342703)) (node (node (lf 1564831) (lf 9150639002936354357302) (lf 1564831) (lf 1564831)) (node (lf 8707854109071898132676) (lf 8560027923010472411158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110620845065368920025317422) (lf 1144030862645379156)) (node (node (lf 129205167022243) (lf 8855419056655101018196) (lf 129205167022243) (lf 129205167022243)) (node (lf 990910679573102740) (lf 130855172161606) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986667575) (lf 8634040080386325397528)))) (node (node (node (node (lf 1597575) (lf 8634112137980363456536) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9372026969911710318676) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 8781695125257353756746) (lf 66526963769429) (lf 66526963769429)) (lf 140754200363224)) (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 9372063008604333998182) (lf 69823216705591) (lf 69823216705591)) (lf 15101304993) (lf 3350935)) (node (node (lf 720660063086346376) (lf 9150611975841031946284) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14564335813) (lf 1130517868967493702) (lf 14564335813) (lf 14564335813)) (lf 15638257893) (lf 3359103)) (node (node (lf 11476983971) (lf 8634103149472806371386) (lf 11476983971) (lf 11476983971)) (node (lf 1695943) (lf 8560172040397571784730) (lf 1695943) (lf 1695943)) (lf 62129856913489) (lf 1117021358502264843))) (node (node (node (lf 13221666949) (lf 8486276978811053899804) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227842879504) (lf 8855491115348650704982) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 16711884953) (lf 210015244632126)) (node (node (lf 10134659219) (lf 8412535047308448284716) (lf 10134659219) (lf 10134659219)) (node (lf 2097342) (lf 1130496974353940492) (lf 2097342) (lf 2097342)) (lf 15504007363) (lf 3359063)) (node (node (lf 1286173) (lf 8855355989767643299894) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 8560172030501967134728) (lf 1663051) (lf 1663051)) (lf 1630361895557480490) (lf 954848891969896476)) (node (node (lf 56628540137507) (lf 8634040108973627719756) (lf 56628540137507) (lf 56628540137507)) (node (lf 16174948497) (lf 118758396592166) (lf 16174948497) (lf 16174948497)) (lf 1153054011731804368) (lf 7822194189957278826520))) (node (node (node (lf 1187977) (lf 8412553052910864777244) (lf 1187977) (lf 1187977)) (node (lf 1458340) (lf 9150621008329054142554) (lf 1458340) (lf 1458340)) (lf 14832853197) (lf 3195139)) (node (node (lf 10268876933) (lf 8412634126500250615852) (lf 10268876933) (lf 10268876933)) (node (lf 8338874188302428700867) (lf 1130517866014703642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892455) (lf 3391845)) (node (node (lf 2214846491) (lf 8412724203990356328502) (lf 2214846491) (lf 2214846491)) (node (lf 1053962173398221003) (lf 114358605185036) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16175177933) (lf 1026922978682372154)) (node (node (lf 127554490237064) (lf 9150666036628746534988) (lf 127554490237064) (lf 127554490237064)) (node (lf 14698569923) (lf 14496235568) (lf 14698569923) (lf 14698569923)) (lf 1728691) (lf 9150503878454858579992))) (node (node (node (lf 139271) (lf 9150539909450900865052) (lf 139271) (lf 139271)) (node (lf 1107989974220161174) (lf 9371999954911015813216) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14698602655) (lf 3293455)) (node (node (lf 7896026205551422750854) (lf 8634040091381441675308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12027736546106338197510) (lf 1130531060959739942) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 135805726941351) (lf 3457393)) (node (node (lf 10805829789) (lf 8265060181606887161914) (lf 10805829789) (lf 10805829789)) (node (lf 8707854107422429315212) (lf 114359276273686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192058063) (lf 1080983766396960858)) (node (node (lf 1053944578930204834) (lf 8634085149367948017748) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12618104419557713788950) (lf 130855440597066) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16712130743) (lf 8412697165899917639704))))) (node (node (node (node (node (lf 286727) (lf 8412724187497681911832) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 8634103163766457532500) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384919) (lf 130856380121176) (lf 14564384919) (lf 14564384919)) (lf 16577781943)) (node (node (lf 1187975) (lf 8855401011470265925660) (lf 1187975) (lf 1187975)) (node (lf 105015911276715) (lf 9371981942711529554020) (lf 105015911276715) (lf 105015911276715)) (lf 1008926177661403294) (lf 3211559)) (node (node (lf 48930482233367) (lf 9150566939844758159404) (lf 48930482233367) (lf 48930482233367)) (node (lf 14430101703) (lf 1130522265135022122) (lf 14430101703) (lf 14430101703)) (lf 8781695141208057757862) (lf 3252619)) (node (node (lf 15100813469) (lf 8265096210403906191418) (lf 15100813469) (lf 15100813469)) (node (lf 7449747535) (lf 7674728322658879438870) (lf 7449747535) (lf 7449747535)) (lf 131407411994831) (lf 1080987064931844192))) (node (node (node (lf 872488965) (lf 9150638986443679940632) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 9371927891819419615318) (lf 7449468971) (lf 7449468971)) (lf 119311441764505) (lf 2105595)) (node (node (lf 5435957257) (lf 8855473069064303984668) (lf 5435957257) (lf 5435957257)) (node (lf 12819325087) (lf 1130480481410842632) (lf 12819325087) (lf 12819325087)) (lf 9445746396616225063072) (lf 3342663)) (node (node (lf 50031738724379) (lf 9371981911925203976236) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637979273) (lf 7969624018563054534664) (lf 15637979273) (lf 15637979273)) (lf 16175145189) (lf 3506559)) (node (node (lf 11611185315) (lf 9150620990736868098106) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192721) (lf 114359947362336) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792662138928) (lf 6862891440528599253016))) (node (node (node (lf 319495) (lf 6863008536317934354460) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 8634085152666482901082) (lf 3959873587) (lf 3959873587)) (lf 190221619183642) (lf 17249067249)) (node (node (lf 12013723795) (lf 7822257251347178405932) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 137998776008726) (lf 4765294659) (lf 4765294659)) (lf 1876069) (lf 3440987)) (node (node (lf 86322065875085) (lf 9150539923744552026166) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455107) (lf 8781623031379431981064) (lf 113813212455107) (lf 113813212455107)) (lf 129207851638955) (lf 837764092583575559)) (node (node (lf 12282355879) (lf 9150593979034708475980) (lf 12282355879) (lf 12282355879)) (node (lf 6107619411) (lf 8781559997477323096102) (lf 6107619411) (lf 6107619411)) (lf 679987) (lf 8855211858086892765208))) (node (node (node (lf 614411) (lf 9371783744745506291740) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 9372026973210245202010) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3514795)) (node (node (lf 14295408773) (lf 9371864818334892130348) (lf 14295408773) (lf 14295408773)) (node (lf 15369543875) (lf 1130494776941264932) (lf 15369543875) (lf 15369543875)) (lf 61029808365607) (lf 3424615)) (node (node (lf 12819112095) (lf 8855464076158700388406) (lf 12819112095) (lf 12819112095)) (node (lf 44535388872717) (lf 7969903243938975268876) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 963886877550231636)) (node (node (lf 90068884478223274941366282) (lf 8486466160781729382484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522401300) (lf 118760007204926) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121147479) (lf 8634031073187070640152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150593950447406153752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8634112170965712289876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 7969903275824812474438) (lf 1777753) (lf 1777753)) (lf 1693419988264484952)) (node (node (lf 1302663) (lf 8855419025868775440412) (lf 1302663) (lf 1302663)) (node (lf 1126004372998078618) (lf 9150666049822886068324) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1144034166482518174) (lf 3162411)) (node (node (lf 10330573015638421454868) (lf 8634085127377715462188) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8486466157489704943750) (lf 16845979722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1908841) (lf 3449251)) (node (node (lf 8264866511433774596240) (lf 8855401027962940342330) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14027448523) (lf 7969903249436533407766) (lf 14027448523) (lf 14027448523)) (lf 9372026984762366017742) (lf 1080989263955099748))) (node (node (node (lf 4630618117) (lf 9372062965723380514840) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 8486529212276024311894) (lf 11745452199) (lf 11745452199)) (lf 136903762043033) (lf 2105565)) (node (node (lf 9731940489) (lf 9150666010240467468316) (lf 9731940489) (lf 9731940489)) (node (lf 17114325175) (lf 16845438984) (lf 17114325175) (lf 17114325175)) (lf 7181492323) (lf 3440973)) (node (node (lf 102814874558611) (lf 9150666019036560490540) (lf 102814874558611) (lf 102814874558611)) (node (lf 15638143113) (lf 87970057289736) (lf 15638143113) (lf 15638143113)) (lf 16712081641) (lf 963853892201398296)) (node (node (lf 11611185285) (lf 9371999934020294885434) (lf 11611185285) (lf 11611185285)) (node (lf 16174948559) (lf 8781587015776552484896) (lf 16174948559) (lf 16174948559)) (lf 132507192074449) (lf 8412417942723020161048))) (node (node (node (lf 1368199) (lf 8412535038512355262492) (lf 1368199) (lf 1368199)) (node (lf 1466515) (lf 8486529214475047567450) (lf 1466515) (lf 1466515)) (lf 14832853147) (lf 17249018081)) (node (node (lf 1220629) (lf 8486340038001930223660) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1130517865746268182) (lf 14161584323) (lf 14161584323)) (lf 13134550210374361710628) (lf 3375457)) (node (node (lf 121506572181645) (lf 9150548930943806783542) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314784459) (lf 7674521151578461880332) (lf 129207314784459) (lf 129207314784459)) (lf 9224435015574619766954) (lf 1026915282100977708)) (node (node (lf 11208532105) (lf 9150611993433217990732) (lf 11208532105) (lf 11208532105)) (node (lf 14430150867) (lf 127554758180906) (lf 14430150867) (lf 14430150867)) (lf 2023635) (lf 9150404799263056248856))) (node (node (node (lf 81000833945388945089052676) (lf 8855355975473992138780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512780695877238806) (lf 8855464099248444571744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101288663) (lf 3211529)) (node (node (lf 118208171548823) (lf 8486457131592242069548) (lf 118208171548823) (lf 118208171548823)) (node (lf 15369674949) (lf 1130522264732368932) (lf 15369674949) (lf 15369674949)) (lf 108203214782563847118798918) (lf 3441003)) (node (node (lf 1302683) (lf 9150620988537844842550) (lf 1302683) (lf 1302683)) (node (lf 112713566560397) (lf 82473304375316) (lf 112713566560397) (lf 112713566560397)) (lf 62129856897103) (lf 1053958868151468039)) (node (node (lf 129205167038635) (lf 9371909876321398472788) (lf 129205167038635) (lf 129205167038635)) (node (lf 990910679573217428) (lf 130855037943876) (lf 990910679573217428) (lf 990910679573217428)) (lf 8523800631) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597573) (lf 8855464059666025971736) (lf 1597573) (lf 1597573)) (node (lf 129753983303844) (lf 9150639019429028773972) (lf 129753983303844) (lf 129753983303844)) (node (lf 66526963769431) (lf 8781695123058330501190) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315186392)) (node (node (lf 1695903) (lf 8855446047466539712540) (lf 1695903) (lf 1695903)) (node (lf 483357) (lf 9150639029324633423974) (lf 483357) (lf 483357)) (lf 193520556703776) (lf 3244337)) (node (node (lf 88520954912905) (lf 8486529189186280128556) (lf 88520954912905) (lf 88520954912905)) (node (lf 14027382921) (lf 1130522266879852612) (lf 14027382921) (lf 14027382921)) (lf 66528037642341) (lf 3187075)) (node (node (lf 11208532131) (lf 8634085135074296856634) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 7969759136447480545306) (lf 13893198023) (lf 13893198023)) (lf 9372026984762097385646) (lf 1117019160485757030))) (node (node (node (lf 10000375941) (lf 7895981168451274506268) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 8855473100950141190230) (lf 16040452263) (lf 16040452263)) (lf 16711950553) (lf 210015244697710)) (node (node (lf 14026940553) (lf 7527091331768779194412) (lf 14026940553) (lf 14026940553)) (node (lf 9371806279240076607646) (lf 1130531058946473992) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15369789635) (lf 3424597)) (node (node (lf 981871590655615122) (lf 8486340043499488362550) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1044953874094915720) (lf 118756383326216) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 61030076604459) (lf 1080947482513244184)) (node (node (lf 15369281669) (lf 8412670172889455689804) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353741) (lf 118758262374436) (lf 132506252353741) (lf 132506252353741)) (lf 1153054011731837160) (lf 9371648634557661675544))) (node (node (node (lf 1188963496369373188) (lf 7822257242551085383708) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550824099) (lf 9371972930014716657754) (lf 12550824099) (lf 12550824099)) (lf 9224362949183415074970) (lf 2105569)) (node (node (lf 14295408787) (lf 9371783753541599313964) (lf 14295408787) (lf 14295408787)) (node (lf 15235342531) (lf 16845586458) (lf 15235342531) (lf 15235342531)) (lf 1062977070778040484) (lf 3490145)) (node (node (lf 990878240020267148) (lf 8855419040162426601526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768067) (lf 936825693676109836) (lf 129207314768067) (lf 129207314768067)) (lf 15906726093) (lf 1008906381149601846)) (node (node (lf 11141415048) (lf 9150621000632472748108) (lf 11141415048) (lf 11141415048)) (node (lf 14698602707) (lf 7969903260431649685546) (lf 14698602707) (lf 14698602707)) (lf 2056371) (lf 8855274908481676066840))) (node (node (node (lf 918820095555379332) (lf 8486457122796149047324) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135801968320663) (lf 9150621011627589025888) (lf 135801968320663) (lf 135801968320663)) (lf 17114603727) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 9371900847131911159852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412670172895966150788) (lf 1130514568285077542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407277777063) (lf 3375473)) (node (node (lf 1318945) (lf 9371999931821271629878) (lf 1318945) (lf 1318945)) (node (lf 8117504253868195217548) (lf 91269531746326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192090855) (lf 1008923973335646294)) (node (node (lf 837765199746654370) (lf 9150566961834990714964) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1761367) (lf 114362765934666) (lf 1761367) (lf 1761367)) (lf 17114800375) (lf 8855401009271242670104)))) (node (node (node (node (lf 1335443) (lf 8855473066865280729112) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 9372062998708729348180) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 8560262142076933308496) (lf 53332287332377) (lf 53332287332377)) (lf 2089211)) (node (node (lf 3288473613) (lf 8634103132980131954716) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672815) (lf 9150666053121420951658) (lf 69823216672815) (lf 69823216672815)) (lf 15101272225) (lf 3162439)) (node (node (lf 972861642219094152) (lf 9371972904725949218860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15638077637) (lf 1130531063107223622) (lf 15638077637) (lf 15638077637)) (lf 16175145191) (lf 3383707)) (node (node (lf 12013887651) (lf 8855464078357723643962) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 7969903251635556663322) (lf 16040714439) (lf 16040714439)) (lf 62129856913457) (lf 1117024658043895920))) (node (node (node (lf 13221798021) (lf 8633850931400998748188) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660497452) (lf 9150639020528540401750) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 9150593986187843240088) (lf 140204310388927)) (node (node (lf 10403094675) (lf 8486322023603420708908) (lf 10403094675) (lf 10403094675)) (node (lf 17181425824) (lf 16845471756) (lf 17181425824) (lf 17181425824)) (lf 15504007331) (lf 3424599)) (node (node (lf 18143888236557) (lf 8412670160794827784246) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979623499) (lf 7969885227341442498568) (lf 58829979623499) (lf 58829979623499)) (lf 130307900334283) (lf 963856091224653852)) (node (node (lf 10847144907794593103878) (lf 9150548943038434689100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8855446076609906966672) (lf 127554489745446) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1153054011597586640) (lf 7895981166252251250712))) (node (node (node (lf 1253513) (lf 8486340029205837201436) (lf 1253513) (lf 1253513)) (node (lf 1458324) (lf 8855491117547673960538) (lf 1458324) (lf 1458324)) (lf 14832853149) (lf 3252619)) (node (node (lf 117108257235077) (lf 8486421102795223040044) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 1130531060154433562) (lf 1613893) (lf 1613893)) (lf 61029942616135) (lf 3424613)) (node (node (lf 4228128799) (lf 8634085132875273601078) (lf 4228128799) (lf 4228128799)) (node (lf 1053962173398212802) (lf 118756651761676) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175177901) (lf 1035930177937129530)) (node (node (lf 15570616456) (lf 9372026965513663807564) (lf 15570616456) (lf 15570616456)) (node (lf 14698569875) (lf 15972810800) (lf 14698569875) (lf 14698569875)) (lf 1126035161941164210) (lf 7896161310237346398232))) (node (node (node (lf 253969) (lf 9371900838335818137628) (lf 253969) (lf 253969)) (node (lf 1107986125593821334) (lf 9150666047623862812768) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 17114554575) (lf 3326223)) (node (node (lf 1253401) (lf 8855401020266358947884) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511622) (lf 16845717546) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407143297191) (lf 3482023)) (node (node (lf 10805829785) (lf 8412634134196832010298) (lf 10805829785) (lf 10805829785)) (node (lf 8707854109071898083468) (lf 118757322850326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192058031) (lf 1117012563415990362)) (node (node (lf 1053944579064422562) (lf 8855446078252865290324) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511405016791359471638) (lf 118761215164496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114783975) (lf 8634058094784834912280))))) (node (node (node (node (node (lf 286731) (lf 8486511163792654336024) (lf 286731) (lf 286731)) (node (lf 3020251173) (lf 8855464092651374805076) (lf 3020251173) (lf 3020251173)) (node (lf 16577650887) (lf 130857453863016) (lf 16577650887) (lf 16577650887)) (lf 16577650871)) (node (node (lf 1302673) (lf 9150548916650155622428) (lf 1302673) (lf 1302673)) (node (lf 105015911276699) (lf 8855491123045232099428) (lf 105015911276699) (lf 105015911276699)) (lf 1144037465285902494) (lf 3227943)) (node (node (lf 48929945346057) (lf 9371927868729675431980) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503843527) (lf 1130531061228175402) (lf 15503843527) (lf 15503843527)) (lf 9076843046387410583718) (lf 3375481)) (node (node (lf 10805780625) (lf 8412670162993851039802) (lf 10805780625) (lf 10805780625)) (node (lf 5302214727) (lf 7674737329858134196246) (lf 5302214727) (lf 5302214727)) (lf 131407411994799) (lf 1117015861950873696))) (node (node (node (lf 2483101701) (lf 9371999915328597213208) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 8412724221582542372950) (lf 4228243495) (lf 4228243495)) (lf 15101272279) (lf 2056429)) (node (node (lf 3288604689) (lf 9150620974244193681436) (lf 3288604689) (lf 3288604689)) (node (lf 17114325179) (lf 1130491476527284232) (lf 17114325179) (lf 17114325179)) (lf 1859683) (lf 3162443)) (node (node (lf 50031738740763) (lf 8855491092258906521644) (lf 50031738740763) (lf 50031738740763)) (node (lf 15638143185) (lf 81372987424776) (lf 15638143185) (lf 15638143185)) (lf 16712016101) (lf 123154362793995)) (node (node (lf 1351843) (lf 9371981919621785370682) (lf 1351843) (lf 1351843)) (node (lf 12396644407632502292496) (lf 118757993938976) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1657386792661942320) (lf 7822122132363240767512))) (node (node (node (lf 581639) (lf 7822239228152575868956) (lf 581639) (lf 581639)) (node (lf 1499315) (lf 8855446081551400173658) (lf 1499315) (lf 1499315)) (lf 190221619118106) (lf 17249067233)) (node (node (lf 12013756563) (lf 7896044227642150830124) (lf 12013756563) (lf 12013756563)) (node (lf 5033746499) (lf 16845553686) (lf 5033746499) (lf 5033746499)) (lf 57731139018789) (lf 3473755)) (node (node (lf 121506572230805) (lf 9371900852629469298742) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 82472767504396) (lf 129206509478091) (lf 129206509478091)) (lf 9224444023324234498250) (lf 918828891043889196)) (node (node (lf 15503581351) (lf 9371954907919625748556) (lf 15503581351) (lf 15503581351)) (node (lf 5839151171) (lf 11408900138) (lf 5839151171) (lf 5839151171)) (lf 1666396739890462770) (lf 9150359763266782461976))) (node (node (node (lf 1155085) (lf 8265060165114212745244) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 9372063002007264231514) (lf 34638307581975) (lf 34638307581975)) (lf 14832803997) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 7896161321232462676012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 117111747289283) (lf 16845668388) (lf 117111747289283) (lf 117111747289283)) (lf 56631493189671) (lf 3457383)) (node (node (lf 1319071) (lf 9150611981338590085174) (lf 1319071) (lf 1319071)) (node (lf 1495239061920104460) (lf 8560262104693537964044) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856929895) (lf 1008922873824018516)) (node (node (lf 90068884532267570048622602) (lf 8634040113371674230868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530389) (lf 111063828348996) (lf 119311307530389) (lf 119311307530389)) (lf 8121147447) (lf 8855392002071987912728)))) (node (node (node (node (lf 1106053) (lf 9371954879332323426328) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 8855473099850629562452) (lf 3288702989) (lf 3288702989)) (node (lf 53332287348821) (lf 8560199086184591867974) (lf 53332287348821) (lf 53332287348821)) (lf 206716307161192)) (node (node (lf 1433735) (lf 8412724189696705167388) (lf 1433735) (lf 1433735)) (node (lf 1126004372998013082) (lf 9372026978707803340900) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843297) (lf 3195179)) (node (node (lf 10330573011789929414664) (lf 8855446056262632734764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15637995717) (lf 16846028880) (lf 15637995717) (lf 15637995717)) (lf 62129454243941) (lf 3473785)) (node (node (lf 2617548835) (lf 9371909862027747311674) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 8560226081394077073430) (lf 14027448519) (lf 14027448519)) (lf 9372026984762366017710) (lf 1080989262411497483))) (node (node (node (lf 4630814725) (lf 6715389547731715719196) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 8634103164865969160278) (lf 12819226795) (lf 12819226795)) (lf 15101272277) (lf 1941725)) (node (node (lf 10805715085) (lf 9372026939125384740892) (lf 10805715085) (lf 10805715085)) (node (lf 17114325167) (lf 1130512367248523272) (lf 17114325167) (lf 17114325167)) (lf 7181459523) (lf 3244369)) (node (node (lf 120409073885339) (lf 9372026947921477763116) (lf 120409073885339) (lf 120409073885339)) (node (lf 1044953874766020804) (lf 93467615510536) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1974505) (lf 1008889888475185176)) (node (node (lf 15369347237) (lf 9150666026733141884986) (lf 15369347237) (lf 15369347237)) (node (lf 15101206733) (lf 8560262115688654241824) (lf 15101206733) (lf 15101206733)) (lf 141303419363537) (lf 8633778871607937433624))) (node (node (node (lf 1630343) (lf 8633895967397272535068) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 8634103167064992415834) (lf 12550856883) (lf 12550856883)) (lf 14698569931) (lf 2105593)) (node (node (lf 46731190542357) (lf 8633913990591875072044) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 1130494776270176282) (lf 15235326147) (lf 15235326147)) (lf 1603336999258325028) (lf 3408225)) (node (node (lf 720662262378037388) (lf 9371909859828724056118) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416439491) (lf 7969687071156861091852) (lf 120410416439491) (lf 120410416439491)) (lf 9224444022773874507946) (lf 1035922481355735084)) (node (node (lf 15637733541) (lf 9371972922318135263308) (lf 15637733541) (lf 15637733541)) (node (lf 14698586323) (lf 130853293113386) (lf 14698586323) (lf 14698586323)) (lf 2023603) (lf 7822257240352062128152))) (node (node (node (lf 112710479126669) (lf 7896161312436369653788) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841239) (lf 9150612004428334268512) (lf 105015642841239) (lf 105015642841239)) (lf 15101288655) (lf 3227913)) (node (node (lf 118209782161559) (lf 8634031084182186917932) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295801989) (lf 1130496976098770982) (lf 14295801989) (lf 14295801989)) (lf 108203214782563847118798886) (lf 3457387)) (node (node (lf 12819095703) (lf 9371981917422762115126) (lf 12819095703) (lf 12819095703)) (node (lf 114912724033677) (lf 118757188632596) (lf 114912724033677) (lf 114912724033677)) (lf 69826438324327) (lf 1053958868151468043)) (node (node (lf 102816082649251) (lf 8412697198885266473044) (lf 102816082649251) (lf 102816082649251)) (node (lf 972894631594852500) (lf 118760544075846) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986798679) (lf 8412679151501408124952)))) (node (node (node (node (lf 1204359) (lf 9150611964845915668504) (lf 1204359) (lf 1204359)) (node (lf 129753983303820) (lf 9371999948313946046548) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332287348761) (lf 7969930299621600002122) (lf 53332287348761) (lf 53332287348761)) (lf 140754200477928)) (node (node (lf 1695919) (lf 9150593952646429409308) (lf 1695919) (lf 1695919)) (node (lf 368669) (lf 9150666050922397696102) (lf 368669) (lf 368669)) (lf 1585320401054597152) (lf 3359031)) (node (node (lf 119307817394325) (lf 8634103141776224976940) (lf 119307817394325) (lf 119307817394325)) (node (lf 14564253833) (lf 1130531062973005892) (lf 14564253833) (lf 14564253833)) (lf 132506789404901) (lf 3219847)) (node (node (lf 11476967587) (lf 8855446063959214129210) (lf 11476967587) (lf 11476967587)) (node (lf 1695947) (lf 972862187813339162) (lf 1695947) (lf 1695947)) (lf 9372022478413690945710) (lf 1144040758250029158))) (node (node (node (lf 13221601413) (lf 8264916049926136627228) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 9150621006130030886998) (lf 16040583343) (lf 16040583343)) (lf 15101272217) (lf 1720444884563640382)) (node (node (lf 14027071633) (lf 7896026213243641315372) (lf 14027071633) (lf 14027071633)) (node (lf 17248542881) (lf 1130491476795719692) (lf 17248542881) (lf 17248542881)) (lf 15369789603) (lf 3473749)) (node (node (lf 981886983952629915) (lf 8855274924974350483510) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1044953874766020744) (lf 127552476479496) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1630363545429098570) (lf 1116976279532273688)) (node (node (lf 15369281669) (lf 9150539935839179931724) (lf 15369281669) (lf 15369281669)) (node (lf 16175079633) (lf 127554355527716) (lf 16175079633) (lf 16175079633)) (lf 1085498367919587536) (lf 6862963498122637312024))) (node (node (node (lf 1188963496839159814) (lf 7896044218846057807900) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12550824083) (lf 8634112174264247173210) (lf 12550824083) (lf 12550824083)) (lf 15101305051) (lf 3162371)) (node (node (lf 10537345173) (lf 7822338316140471222316) (lf 10537345173) (lf 10537345173)) (node (lf 14161633475) (lf 1130512368456482842) (lf 14161633475) (lf 14161633475)) (lf 1044961022799544484) (lf 3514795)) (node (node (lf 990879889489035404) (lf 9150566945342316298294) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982156300482) (lf 107761535320076) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906726061) (lf 1035927978913873974)) (node (node (lf 15570616484) (lf 8855491109851092566092) (lf 15570616484) (lf 15570616484)) (node (lf 14430134467) (lf 8781623050071129653290) (lf 14430134467) (lf 14430134467)) (lf 1859795) (lf 8633995044390051610648))) (node (node (node (lf 918828891648401540) (lf 8634031075386093895708) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855784546461073558) (lf 9371981940512506298464) (lf 855784546461073558) (lf 855784546461073558)) (lf 14698602703) (lf 3211535)) (node (node (lf 7896026202252887867526) (lf 8265105209906579554348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687883331) (lf 1130517866820010022) (lf 56630687883331) (lf 56630687883331)) (lf 131407143526567) (lf 3408241)) (node (node (lf 53328528777241) (lf 9150666024534118629430) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707800064226900869260) (lf 891795194289455126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192090799) (lf 1026938371845161046)) (node (node (lf 1053937981860438178) (lf 8412724220483030745172) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48934106488855) (lf 118760812511306) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791) (lf 9150548914451132366872)))) (node (node (node (node (lf 1597587) (lf 9150620972045170425880) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 8634058128869695373398) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 8781623070961850581072) (lf 66526426865689) (lf 66526426865689)) (lf 2056427)) (node (node (lf 5435957261) (lf 8855464061865049227292) (lf 5435957261) (lf 5435957261)) (node (lf 69823216672799) (lf 9372026982006338224234) (lf 69823216672799) (lf 69823216672799)) (lf 15101206689) (lf 3211591)) (node (node (lf 972865490711134344) (lf 8634112148975479734316) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14027366537) (lf 1130517869235929162) (lf 14027366537) (lf 14027366537)) (lf 16175145191) (lf 3408255)) (node (node (lf 15235113123) (lf 9150611983537613340730) (lf 15235113123) (lf 15235113123)) (node (lf 1958095) (lf 8560262112390119358490) (lf 1958095) (lf 1958095)) (lf 62129856716849) (lf 1144046255808168048))) (node (node (node (lf 1105927) (lf 8855211860285916020764) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795126800) (lf 9150666042126304673878) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 17114718399)) (node (node (lf 12013707411) (lf 8633895976193365557292) (lf 12013707411) (lf 12013707411)) (node (lf 17181425824) (lf 1130512367516958732) (lf 17181425824) (lf 17181425824)) (lf 15772442819) (lf 3490135)) (node (node (lf 88521223397525) (lf 8486457137089800208438) (lf 88521223397525) (lf 88521223397525)) (node (lf 99739700883462732043010058) (lf 7969903241739952013320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130307900334251) (lf 1026906486007955484)) (node (node (lf 10847144912193109417990) (lf 8855419052257054507084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728595) (lf 7453376409769309945894) (lf 1728595) (lf 1728595)) (lf 974947) (lf 8264916047727113371672))) (node (node (node (lf 106507) (lf 8633913981795782049820) (lf 106507) (lf 106507)) (node (lf 11946721428) (lf 9150639022727563657306) (lf 11946721428) (lf 11946721428)) (lf 15101305045) (lf 3318163)) (node (node (lf 14295441557) (lf 8633995055385167888428) (lf 14295441557) (lf 14295441557)) (node (lf 55531042086981) (lf 1130496975696117792) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616103) (lf 3457381)) (node (node (lf 2080595991) (lf 8855446061760190873654) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 127552744914956) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909) (lf 1116994971229945914)) (node (node (lf 15570600072) (lf 9372062994310682837068) (lf 15570600072) (lf 15570600072)) (node (lf 1531272257522516036) (lf 972891874627551280) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023543) (lf 8265096191712208519192))) (node (node (node (lf 647185) (lf 8265105201110486532124) (lf 647185) (lf 647185)) (node (lf 1107989974220062870) (lf 9372026976508780085344) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 17114521807) (lf 3490073)) (node (node (lf 13745439023113) (lf 9150548925446248644652) (lf 13745439023113) (lf 13745439023113)) (node (lf 13893165251) (lf 1130512369530224682) (lf 13893165251) (lf 13893165251)) (lf 135805189808295) (lf 3359091)) (node (node (lf 15100813471) (lf 8855355991966666555450) (lf 15100813471) (lf 15100813471)) (node (lf 1695823) (lf 127553416003606) (lf 1695823) (lf 1695823)) (lf 140203907735759) (lf 1026943869403299936)) (node (node (lf 1417261) (lf 9150593983432754987092) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713690646) (lf 127557308317776) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17114783959) (lf 8855419023669752184856))))))
set_option maxRecDepth 524288 in
private def p21448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32c4311861d056a099412086910cb219d43418083037e0bf2378c6230c3e075c57e822f042207e2365c05d103a18a42e98325065a14c41f58a97141e107c588427186d208842cf8b1b071609c2263c05d161200ac58986270c4a188c30f832b063e0ca42da84c70b3a2c1c11781f90422075a263c5c90c4a185431485d307d6189c2e884d30c46187c40e8a83141e2a5c20f8b0516462c5411781f9098e0844576440986d217242e8850b044218a431386250ba601fc195831f065216d41f586150d96167440e8409141e2a5c348841f0cb22be434182248d970da458e8b1715f60e2c1628693844a0bec34486cb0d4501fe1b485c90ba2142c31386250b7201fa204c6230c3e2a4c4d181e3047d0da6022804715e501fe03182210c46188430f807f070a167c5498a591346078c11f86910cb219d43418083044a0bf60938ace80ff188430e8af7163608941c582fc80f702b401585c90ba2142c0b78b1316120884310861d00f601fc05380ab06d2102457b8b1b044a0bf6344865f0d460bec17e82c707ea2c7c1cb848c8813189c31286210c3e18741958391188e16d40ac8ae315c2167429a8a9286d305bc02586210c3a09c41c88c47013208bc56f427182de012c311861d16062bdc58d822f056a02641328397037e2c7c34482c70cbe1a8c17d4225832606f20e0c2c705f50566310861f06d104de09b81850911032e310861d08121232021c2a9013100ae58986230c3a08cc0218cc301961a4c0ac82b504e2072458486250582089403186210c3a2af41028c4702b2189c31285b90382167c2ce8acd1642057c0e78adb15d604dc09d802a8383187c30e89210382249a349cb130196010c6618cb504660134311861d198a059415a827116122af4310861d000a0dfc04c818b091107062b7892e800b018c102809d0009032e0218cc3196a2bf2015c09d005601ac11d80818ce61c5c34940438c4a010c03ec1650581010e1198cc1019633240268b130c4a188c30e82b501320b041388141038207fc1bf86270c4a188c310861f0c3a010c03e808119962b1411d86910cb21bc4623839b072e16e4557815f159a2b2c2cf85351352049c52e4aaf95b62b6456b859f0a6a15cc0e784dd15b9010e0218b088007000c17d404380c20dfc0028043071e073455640438146189c3128621039a073c0e48aaf155a16d455a8c530b3a137452c40058442188430f823b195e1a440028043008e19645618ac90d1a26040f2853515950186030806315a12ab605580a3156507062ea8ccd04b9032e1198cc9009a2c4c31386250c4618742ea85d3042a07040b982b504e233041608099028233340658ae715fa2b1c5848ad5044a057c030837f0ba617440218caf0156028c5878aad00620e341c7807718ba0dbc16d4ac595a6057c5624ccb95a2057c5614ae79612332c5734ccd829232b2665c20115f9070611986230c3a07046524cc98c46187c0cd81fc98cf319c11d421f843e01146574cc7846609f20a0c141026d331631282c09987189c311861f042e0864117819703f9330631280af058132fe38a869c826f188c3108136994f05ac6534cbd817603ca65dc71d0dfd0da61b4835a9973197c3444cb78e3e1bae38c86ea8cf71a24041865f0cf532c63118621196132d6311861f196708bc0fc4cb1818604e2657c23b01061a4438a8674995b00d403946fb81120ad2331c6630df532ae2f08637186330c43064ca98366096a653c6230c4204e261ac5e1186932960b982b4994719142bc864099430ba434cc46507d5199e333869898f711a463d4c9f852a20e264ec3e10d721844332c6650e2119a6334871a993701740ee4c9982ee124a64bc0ef04f932562f086388cd319a438386109927091c12e4c91812e122a647c5e10c21323635a83e0991717b431c46978e3a1a5a212c3c5088903661e6842508ce03641f64c8980ba0cda643c0e904d5321632786188d6b1c3435a4c83816e0b0233fc6650cfd320635886c18e3a1b02295c52b0c291aee38e86ba98ff188c146828f04aa07da63ec01d003e130a63dc18300de054a63cc5f3082e03a41fd4c77845e07d263ac22d03ed31ce31a85a30e361c7437a4c718c1a31be2488c6d8e161c343684c6b8c86185a634c3c107bd06660cc8197052131261468291032e275611781f693a70a9c14649cb8c5a11840c68165057527261688c4893030e54168835c92ff25fc4c0850f0a2a27524c0c9db0a22274a4bfc9cd1396144c4e4497d92fa260428a897e98cf1a0c38a86908523188c1484c65810e022c24484850bfe102a631c08b012a063262ccc5918be102a630c24904b5317e0b38c590bfe122262ec0910045316e1cf809898b3059c2424c578c9e186a62aca810bfe28aa629c43f0c3a311a628c113189f02ec0734c4d886a186a625c61d0c3e188c4d64c49872a0d5a251c4a3094218c224dc1b309b1121e0b3818d0caa126c3184483890e02542414c4782ce127c622c3910911310e2f384210c2131062348630987f08c40fc4c3d833607d261dc60f099630e638486db8e321b6a61bc56108c218c21dcc33d08910eae1d583b9013130d63078c338c6e30c63838c2f8e3a1c6a616c5e508321842064c0c9026930ae61589fd082228a2615c415083627a2614c5e70c21309e1e883d3004530960cd822d0395) (ReplayFast.packedGroup 6 0x151a147c623051d0a2e311828a80c30134612405180c20142347c1630096044c65e468d897e008a344c0af00ea01cc0c68655186d1a1e0b3849d03190c36027830c8d07122424583d508a91a0631682ba8cfb007c17a467b8612102a33cc2310b2d06f602281bc8cef12742054675997e19aa339c0b100e5174e29185068ba31a7c2e4c7170d5113d630e86250c4e187c11a85930b2e13d42de43b38766026200dc35d003602622d6c3930ba2172430e861f0ba608c42c985970b5a141a337c23103f9020e33e80828cbf010432f4665806e01ca330c2cb06b90dbe043836e8cbf020c33a87150cd6014a32ec67b0379196638c87010b8d0dbe1b7807480af010402b46158d361a920bcc6770105018603081788ba7187c31185b9833608b40fe45718786107c64e44f38cca1ae2274cc6d0925138e2f0860e88831c7c204c7190d850e76386870a87131afc36b872486d31c6435942c382ce0afa140c13704cb189415d42418bd618e211ec511187508ee10f82c0844308dc002421f815e33320f4c71d0e36325203ec07d056904de09b8005046e187431286270c3e07a41ce85970b2613cc0ee83150b7907a61cf85d10b92187430f85970b26147c28341bf873e164a0c9c0b7072602620acc39f091104de00282370c3a189430f86230582059415a81c9024f0e7c2cb40a7815a029a065c087195901ee382868680c31a04015c7050cdd0016093807b16262c24110802b0c42187c0228cc50196025c117813713020d7400f82c3194e00145648ac3071613ac349400580c2187c3108981008a088457e8b0b15aa064c1c584eb02be06f40028687157a19740ac8679161e02ac0414137826e2c320a0c095056904de03d8ac7005601ec66280cb012e05940a0815f0c42187409b8ad4828300ac03d8cc5019608bc30e816516260e24584862115fa001455e814115aa311c589802b00f63314065822f15fa14d4093838900ca2c2411086270c4a16e458780ab0b3e07a2065c6230c3a17542e4816504fa0ad203dc02b162601ec06581bf161613ac57840cb8196049a0f3c7170ce5049e0158af081972c4c015816f196201ec06581e7081201841328b1309d6064c58482211632090409381e50d1a1964348823d0476167c04e8b1b02b22afa093cb1309d62c2431186210c3a15c42b3856f043e05646618abf120e235404e8126843f2c2431386250c46188430e85b9163629944d880ab024f049c10f4241962613ac26f8b1d1612088431386250c461874100820515d22afc0e981590b722c6c55683850b3e07a42b781e3136107a60c980450c42187c52e81e90cb21a4412041e78c42187c5678ad909d6260456b40cb82de32c403d802b1626079c56784eb01962b5a0f3cb13081205bc03d8b0900560a642208cb100c2032c57984e309ba0da457d853507120884311861f0c3a13a4101828103ce26b432c856b0d2208f2274c6270c42187c27481a30402085448041e78cea1a340f281e70322049c572808303a6028c5544441962610240b78cb100c201ec5848203088107a633a868d0106049c0f444e98c4e1894310861f0c3a29842b58a5d0b6a14b42928a5f149e132c64a84e5985e1b62220c4df09ca13a40c985350442189c310861f0c3a079434686590d2208f42b5892b14c2312c10a81af08820a0c0d18a8b0996171c65d86d8881305bc03d8b1300562bbc27580cb15fd01ee0b780cb00f506fe311861f045e07e40fe81bf034a0c640eb422580c601140c9822503ca1a14138c7170d1d09960b780ca8423061416040cb8736032a0e0c03700ed06fe311861f045e07e41088cc2814f00c4039407f806200cc0aa407b80560da42e485d10a1605bc6588b131612088431386250c46188403d8cc3196a018403f8abb15de2bfc04e838b014e2aac02e81c10b722c0c2cf8a59134609940df41c18c52189c31285d30b920cac18f83290b6a2c1c30a8b0507d61674507881d083e2a5a053c0250006014c0de866b0016196434e82fa80ff05bc658807b198632d4030802b0b9217442858b1316120884310861f0c3a01fc053827103820e341ad83b10812081448f89250ad22482204c36915722afc55282250716000a138c05d0811029e310861d014e02746238ab680ff01fc055809d158101ee01585c90ba2142c0b78cb116122c4c03d821100c209c432f8aad00fd197e0e08159871a05620e0c2210c42187c32f81c1014e028c5538ab118a614d452b465f87120e2c58c41c186d2188c310861f03822bcc56b8b19044a14d434389a114ae197409384c68383198411286890006197c55886a30381198631186210c3e2b3c57a8535058e268452b82fb024e1a9404186610cf9000e34186890cb2197c33586a3000509c6015821106d217242e8850b02de32c45898b0904422bbc57f8aab0716028c13880b10d96025c0ac8b01058e0bec34e86a30cb2197c335868900a600040de46cb82de012c350c3910131131e33c808284e3189c31285b904e10846311861f045e07e410881d484e32ab411086230c4201845688aff16062aac1c5859f14b2268c09380830cea19e432c865d0cd61a84001c00300a501ee01585c90ba2142c0b78cb116262c243138625015a017403d8409098e16e413886cb0de126a604182fb0cf20bf638286a084cb08bc57e41bf82de)) (q (ReplayFast.packedGroup 6 0x17ac54d47d9902a1f6416f87e693a32b5c26584ab13a111460568450998b05b45624cc3897a008a618c5e1186218d263ac2910569066e0cd8c7499830e5c22984888b1f155425f834b0a8d09d6282850104ea180c07d4195832a072a2c6c58d012e163a0f6c1ed04292b4e2548ad70ad62b4a20bc413082e10644ff4c378bc612a461b860e997f32fc3b384150ec932fe20d84110ee932f6397841b0c861cda1d3c4eb074d32ee23283f099730f0c1ef46698cd218d265ac04f009a180c2834cb18e1e184a657c5e50c2132b60f484e28d5f04bc3574c9d89621352284c5d70b96102a282c5090b961412635c5e10c691c662fe8c9c867f0b1c19f45f58bfe2bea000c00b00021c620f3c5f518d501b60f3806c994f17ec58f4afb809e012c1e6840a8c87329c048808d009e012c57d8643091612242fc83d508152bee048808d0c322bec2fa848a820b2cd40828b28994f2c3c048808d0852122a651c6390dab1b543924c9d809e01342bc8508974b0a9c15f4b7b809a012c123827c9667012c0248b7b1666040c5d24c8d809e01342588506990f013402582ad04ed32162a185450a01000e00181bc8d5f093c14643a7845206f2015c3a700561aba637c5850972140262dc6010c81314e1eb8c4b85b217722ddc11301e916de2db862b0b75312635486c6986f1c2436d84c8984b188c3184bd18bc61832589c6070bb92a4e25584c88403059410044438886170c2e08a930a6d2b8630e861f162608dc2c7444395c2110a5c2c5e10c192d563178b5382a6054401a8076969b0d341bd44d38962134a1a3c62d0c560d1c1bc4b498ace12b429b467d85ca0bc40114011802219f2591c6c30df12c862fb8b1f8c9e185a58ec1ab042514660d5826289a7146426946918bfa1a4258dc20d16a52c6606683e0962f10a457d4b15962a2d341af8b48962b0d841b18b84961f193c2fa8b0e9623193c587c5310c2d2c363838c2c961730bc31b4adf85362b7a2e3c5c70d660f7a584c6b30b8d2c1e35d8c78960b10bc1f54b038956132a580c41d15ff0f0c1f047138be6321a333c3c108260f82135c26b0cce1c4a57ec3d508a92bee2fc8618885b17e42168c84833b06740cf85dc95f317740cf829086df122c04383bc808b01140c7836e81b7036c1314af78bd218da57ac16501310dae230836b0c612bce0b3809895e3065c0fa41e983d21c1a577c3c308892bb628a8aeb89a230e430744cf8956133a574c5a515cf198c387466d8e120da41f0421d8a9e15541ab4201845e02620f2c00d0cd900f601e8022832308740c8820103c90206040823e95cb05a406180fa95c714e414c81e105152b8635c87250d8e1aa42b485370b7e18d256fc1e30ad22f4256ec2a1049e0a2a56dcc2f0c692b660c482c095af12a42654ad58782103c1f04ad389de1a4c36c4acf87822b3a568c4930d7e1c92567c40f04820f8435a8720959b193c1604acb8356096a564c0d704b92b1e06f825c8c97192c30b4ac5817a04ca561c5690c6d2b061e783ea957f15443184abd8d861bb255dc5590b792ae61b486db0992170c1ef4ab787820da41ef4ab5879e0fc2559c60704f52ac632985b4955f06cc1314aad80ba0482555c651076e129229dc6a90a752aa61e683ec954f181c077827a954b19543184a938d521c8c31a4a5798de18424e9c05d0671272e1e18c8d0d89268632982c093031b3c3688369073a0f842e0861092570e8424845818b02026248fc249051501960cb81f680c701940318448920f0e7437646a387460d9a263c39d0c211126255853a85fb0f0c2244007808a1a8c17e8cb9098e001c0de4901815e026238ec45b08a9079e0f3869e8e37029404d80a316a91c6603586758cea010238bc167016e1a8238ac4b90a8d1146018807481931144064468d817a058409f81328983130434642d385aa0b4c2ee470d8786110a385c24704b51c160b880f28e0715542a647018c92190237fc2a5013104f60b9813c8dfb039c05f825a8b67108c1e68ca08b630b1417c415b817603ea028c39f00a104f611b8c5a80a318fc3794025804a04f40ad805086e319ac020414d8b6616c431840b1816205341b880748de708dc2ca46f181a6069c01146ef85920c32374c2c500d51b9e0b780bb01e51b962548c3a8dc70ec42de46df818a097236ec0b703190b3616782cd0bb91b5e15b86308dab1afc248427f84fe03d2344c03502921a2213fc60704f109de13b85cf04fd00ae01580408cbb011432e4003808e000a365c46913950bee3118c48844b088c11240538c46274a020c04100a50156020805483cb018c0f2406b808e0bea02fc05f00d50d06032834085f3011c17c433f80ca0cfa1a1c065068501b602f806c8d931c3437246bd8e1a1af2361c70d0db91aae38c86aa86df1c541b746a78e2a1a9a35fc6d70da91ae636b86c88d671b5c35c46a98dfa1bba352c6fd0dcd1a7637e86de8caf1c7432b469b8e3a1ba2349c71d0dc5196e34d86f2801b1c5c00645c78e06171a32bc6ff0b8d003632d800c86df195c0064051814201040284037806e0dba348c61d194514ae325852a8a93187c2a441cb809a072a320c61d0c810a36311828c8a9b187c2a644558c421152079c04b01e503e602580f881f7012c07d40f7809603da07ac04b01e9152e30f854a8a9f187c2a745478c3e) (q (ReplayFast.packedGroup 6 0x2c044abc0cd04b920063e68d4f0fb63104414477d95c6014c2218d6d05fa09244ab825d04922b24400841d18c2068c31180cd0a7627046208a630efa339c51186b107822c1a3bec77d0ad2082c28786f114b625161eb84bb1a5114ee16f8d1319950bf61248aa114ce096c17d82fd04ba04fc15c42fd8252068c1248ac9105a2af44ef87a105460ecc12e812308d2051429d86b70d621a7436084cf1af60bf229dc0cd01ae2c04416444195de1104645444395c6014c50e8249025a2b246b689f508862514223cadd0542066c62d86071a79110e50a84ab11e6355409184430532247c0f08447143231044db833d0a75111e2b48d4f196e14e2221c1230492322c38f8409088e0cf44db8469188228642b48d79040e080c6b484429883194c6204d858a2a082a6c1c6490575358e02e833498730f0c6b181a3187132c634e8cb09ac7106c1248261019a19b4309420b84161bdc36d86eb1606081c57c4d019a022be261ccc390c25014e0298129025e0a9c124891f1ac6065e0cb825a9b030eec2db4d7f8c1a30e661c8b028fdb107c20887ec9a5710843ee4c418ab63102673cad51602288a0f7c6db081207bc28a8c3b1606170c22289f096172c2c37a44499496271c2248a00825b00740964a7799ce29dc53f4ae38c9e09246aa825d027e0b02568cad10c71169e2728b028887110c2b4833b0c762b8c2d3871f07421b6c69583749afb103c6344d7b85ba0cec1ba4d7995f232dc31d4cd9819a0432295c5f9085214aa55ec41d0891082e25585a50406082c55e8af89973336457cc4ab0a711af63118af913a9109607485f3078a109435e83fa87670ea41d94c4985fa312429b4c818f8203a447c4449867a0b7c65c8c810d6e048c3548449052135de36086d89aeb0b4c1864d7385be32e45a484d09ae3102c1cd84889aab09246aa4d6f8116122a6b6c2491ad704bc6aa4c33986618426b4c14504b9358e153891f1ac607da6b3c5711015358e04b82311ac535963888c429ac716ac2424d6187ae341a495c6bf1255357e1248ca89abb0e5c1ad4d5b8366135a6acc3d70bb9355e6ab8aee898f178420d84c70d8a1c845778c951aaf048c14c815a9aab0bec12d41b781c206dc1304d538d8a1ad465c4a778ace29da571c6f70dea1bac61786350c7616fc5714d518746179c52b4d4f8ad217b431a4d4d872e0d626a5c1e10a7135263018309051f141c6858235037d014e029828e9a8f070c2834d458a0e073419a4d438c0a350a28bc5590a2d350e18485069a7f18bc6a043b9938a34fc52483b914f135060a88155015e01da69fca49078627fa4f9c397091507be4f9842513d1006600c81a103de02624b7c5e10bce178c4b74d3d9a320a8409480f504ed34ee25685670a7134e62838501038e164a63fc3030a0e140416d81c719dd095e1de833284ab0954011812d825a275212ac25504ae008a1c6c38d06f50a3e32482a718fe0a3c11886409a6f15a46354af7895a15bc5718af68dab105436a8c6a920f0f344834d358bc215ac2898c7295d32ba42714d33839a141262dc24f18b60a2a1b3c2a115ba181c62d4069874601a41b34adb8bd215ac56d46bd8d7a1b124bac5e10bce25d2698c13f0269275614889d5051934be61c860c9a5b12dc0d484d49a570b742674d298c061772676c6c50e42111c6768c949a4b194c2de4d1b9a3632dc6924d2785be3202620c623188134962b785e90c69348e16f8ab89a2f072468b444983c21122689cd130dc1348621d8b208d271a4c383423d8952178c11e4d1f8546026262dc19b18b534362f18d0c98970b5c6254d1d8822106c5134d1b895a15bc29b4d19849e0a841464d178c0a316a68ac51117a1344e35983e49a23260424c45178962145c26a4d0f8bc23436288860e98d30b7c6344d0b8c061402684c41110fd341e30e85ff0bb93416301850a871b0d741c6837c98db124c636860c9a0717842634d018dda1b0c5494cff8d52112267ec01d027133ee1eb802296931acc37045918bc616445a44cf98a2633a466bccd70e4133de1ec802299eb144c5e84cf38ad6144c6554cf182d2030c09a4cef8732164a676c29902460a324e5c9cb0e1933ae37586f70b4533a62f4856b0c69046608c818c99cf15a42b78a7299cb0f642ee4c8187860bf464083de8d8f033c2b8453b888e12ac29d86c699c7106c1f240f981f2047a670c5151875337e0f4861099bb146c26a4cdb8ad232aa66cc6a90e4618da66bc39d09c533562b58af699a7058404c4abd957a132a668c7090c1930de29185048fbb10543ee402b814a00aa378c1b10de11b7e05d86de95a7143c5694b4d8a2230da313c6270d110dbe1c8836e83db155c0f644438ad2110a22dc45b16991b8e2ad86e29983117c58245bb82da33020b1c1630b7531362878ad68c9b193462647018c921c0261ec0d7192503260b680c8816300d4058422d845a30f2000c4eb0001333e2978332999b0e8c2484c2d89e630b2029c5cf00a5316e1278278964314c462b498f8bd618d2483c42307d514862908b208e030ab462d45ab8bfe1c022c8c9070c21087610e85488a8716ac573861282b7092414640f981f2056c0904003873208c42a1859080030004001488991120a544c749998a2a144c4cc4bf997f2301c29a8bcc99970b7c2674cc988be0fb22f7c5ef0bca) (ReplayFast.packedGroup 6 0x13542ec84b5096e09844b4c0d30045094e125824d00450946128825292cf0224045859684a7094c01149598bc230ca334c5e10cd1255e30383d904a617724aac607192d254e077827692a3035c131494d8bd225b24a2c6090bb902fe05f80c10bb903662f080d89283178c51c48e799ae31aa37fc2a30dfd1b16362825a90570a64561482588321f9a407c80f0822107c3de480f91ce10643dd480986020cda401c065123d200647988ff08261f1a382c705081505465728150825f04bc22a402b86be00aa3ffc4ab0a6d006e1cc801a8ff70cf44de47cb92de18323bec2a105791dbe0748b7c8753109c1d4476d8682096a360c5630c61111600c82118caa08421c4c18513410d9e2f583890c6903662f585ed1299020e52d80538a1e159c10540198492014c0418d5f00322b8c53780d908ce10340718ac9155205e64028419144d036602980831abe00645718a6f13ee107c564880480a709242228249010600646af89f701b2290c5718a6f00a629c42f08ac90d82201206ccd5f01062b8c00c8a6f00a605e4538401981062b8c6af801915120d9c20d84150842281451780d910250d9e1b3824908890d9e6af8ae3010600645448053151628141b38d5f15c6020c00c8a8900a62a2c0bcc24902f10d9e2638a4e80330924222801885fb10543be40198f960d9c3e5801900a60bf40418d5f0ede1fec3ff89ef08361db23ffcac9098e1f846218707073a30bc6768d37067a281c62089b48edb357c04182fd00a61f2c00c876f0ff62b244f7876d0e121c1c1b486eb185e2bdc52686030ffe04a4244839f0736322c04b8299123e066c0fb819f1a091ffe17d86bd04c20efc58c47fb85fa179c6af808300a61f2c00c8ac91416295436088188f97014c6b584828efb10843f7477b882a278a3b7c93d12a2131c4b4476d92a2310c3fd42fd8492111417e40838492020a366c18113411a6e03b81528893180c2ee83cb8976330a096c4bd1a8d020e22283cb08921784041812d13f62b244048d6b0d82291232dc12f051904b61e58449010604b431186cd15921db43be825b04ba068c17d813f0ede268458186d9185e1a6c57b877b083e196c405477d91d2107c3df476f8eda14443bd841f197a1dbc403477b8ece27e43b7c94506811db63f689e108321f7a366c3cb089217840418ac90d9a096c12e81a305f603346bf813f0a2a26846b389fc8d9b0f2c22481790bc2020c12d825d03460bec6bf813f0a2a268452346b9861212ec2834449888a11241e5808300a6280420f8ac9101d1126041844900a629ea224c44509561ae421f83cb0106014c224825b1882068c53f85150b911ae604180531ad6292a1c4c38907f50f2e0418ae305fa038c13084670f0e04b41e5465b8ad236122e4ccb109950ec62ad83b11a4915ce32982ba888f090468187208773178466f4255882a106c4734019825e0bec4ea829103360062041c44500a60bf41dc80830bc2106c2638179088e2b2412a87fd12a6310c384836904b6068c17d825d027e03344d083e114ba170c670444581c60972221c42315510f2e0d881a70682309c17183f08683069c0d8802284ab106c0bc84c70bc2110c2238ac908361434288851504b6068c17d825d027e03344d0853b0ef625543ff8a59137e1bc462182e109761c241b483e115aa0efc510860318fd07be30281c909760c0c28341798bc204bc146829919bd020e1dc82fd0d722b2422381ef13e21db43b787e51282108462187090e0e1c441ce8409185e1afc6768c9518d6124c2488299053a0a7c1c280a902b605e404181230b92196c22283cb06820e8c1af8b4d0ae507be35c82fd077207bc366842104a91b362238ac90f96096c0d182fb04ba2c0c09f86d9134230bc6a787e684ab178422141ef888e2b242f086230a22145412d81a305f6069c0d8825d024604fc4d08771141e250c3f38255188612ec38481ef0c063562362c2fb027e097235cc2fd07721784097828d05220bec4ea82990336098406b80191a56337a1dcc05307720bf46b6844715921ae45308975104e1b064ab85708d73111c20d84ab0d7230e44ac85e7088230ea35cc4471592106c28a86b90786096c17d825d019a04fc1f089a10d6625e46b2882a8d731454564880312b229946218c4104b61c244e181a30db6332a1dcc2fd00a6285c56484470fd6251c21085e70772110e6bf84418346096a1dcc5151436096c17d825d027e268217ec2491abe2b8c17e8a0914de014c5488d6d14a62a245648447102e259c20e86c10d621b345808493019a05d413082fb02462bbc22086b905321c946a78a8d06b3194c15f4019825e0a440cf8021051a0a9422e83d508ee115400c8c7b06b10ea6184832e85fb09242218ae300a60bf453c8d6d18c2068c17d8123075229f462089c5077235dc66543a984920bec0918ae31ada292453c84ab12221e1c54085990ad23124105833b067a143428781a70362271453a825d04aa11a40a284bb06060b841ba82db0752173469c42fd84922b8c2218053159235b422382fd1262230c3e3877d1209111e1248ac9025a111a17ec4431ada0924564805315c60bf43628a5f12e620943bec6c10d6227d2360cc2f0d82355c64546c595c6014c2218d6d05fa0924564877d18c2068c17d812315de1b1435c86c30d6a1c94665880113eb)))) (q (q (ReplayFast.packedGroup 6 0x99c2b588910392148c0eb42678e0e30bc63541af8ad2099a0d4c52f0ca6225c2f080370e0e30bc0d441a5912e178401b8707185e14340d2888f0a2a225432981a98b6a15940da8636834b225c31981a5112a06cc0d641a58a1a144c44884b10366135201bc1a9006e22540d282f9112e138c0d785151122327444742f9963e173c12d41a58a1a138c2988896806f00dc286852d09c6225a01bc633035206b44478653006e20dc2de85b50aca0e4c17c8371112e144444885750afa0694449437198ae0ca40ef42f9906e138c44b82f903be029c10441ad8ca6145c29285bd0b6a135426c83930966165c11a831f03b106a60d488910586225c68681ac8587068c1b881ac842f0c6c0dac299057506be28984e28353009c290889709c6323c20681af112a145444784d305da0b940d481b510e2008c20f84110f5621fc07583090c060f6420541af8a42225c271850d006e20dc32985bd0b6a15ec2b285750afa224c0d281ad8366223a0d2c521112e178401383bb0132069414c86ff1972078c42c41a58ca60b0a01bc027035e223c01b81a3034a06b41b8889709c6343428685151122225432985bd0b6a15ec37183bb00ea085c52e83bf8dfe0aea1b8c0270a42193c44882bb05820a640b2831b112a14b42de85b5046e064a18dccd509ca313201bc215006e225c29882f98a420be201bc215043206bc447802709c6323c686850d0a2a103444888951562194c2de857b0dc608c41dd809908a200dc0ec84fd066906be31981af042a0c6c44b84e30a1a135425884b31122144c44a8ab10ca616f41d686788637148429382f9994e0bde03081d684cf12ac34e86a911ce132a0fccceb0a6d07962088719191d076e0b08132816b02d402481730d4106ee1c382c705f1067e0fc81f5033e151a088c4b30a9102a65dd826717c900fe1e083f8804f04442e781110486176c3218787008a1e1401f87810a26178c3078707185e1c240138775009e012c0548767081610ac3978ce90f1211e43bc83c30ae2196406684a9155e1dfa088c6430f0e01143c2803f0f02144c2f1860f0e121b6c654825b0efe068c62640a988462bea050c60716f501162978041809a01240ee403f804e1dd430186430f0e013c026804b0092148c65a8c8d094e14243bf840d16361e1428a85c903460762013c04d0092009c3c0852303b900ae573860e804f00fc013802b0c861e1c027804d0092076c0d181b3177a2fc43bf83f709ce172201fc02b0c861e1c02680490a221dfc0d981da805700ac026804903a900ae28686430f0e17940d1860f0e1214bc29486db0f0a31343bf4027804e00ac3c040278c862da420687870bca184438386bb004e079427083fe80570fd4048808d0a3a009c286864316d210343c38c8d0efe145458d8784804f2da420686430f0e179430687070d76009c219876707820fea013c6430f0e2da420685e50c1a1c1c35d80270b8a0fea013c02b0f020ff417b81e509d6139c27681bb0c862da41fa843d0e5e1e1c20685e50c1a1c4433f870f0cc61c2436d804b0cb20efc1e483c50ef211640888045004e028c05085a9021a1e14066852f07e20c6c5c740278e4e012c01f8027008200a4266877f0a5206cc5b940458e4e013c024803f074202a40138041005213343bf852905da0cca013c027008a0dc2088c40d009601240878b2b019a0c841f840a9814a02a4088402b8c862da41fa8787081a1794306870f0cc61c2437586db01220234027804b0092148c5c48b2b005614762fe848a8057190c3c3851d0f0a0134291804f0a0a159464685070efe129c25c87830b9213242d187ff004e0e0c01544ed809613b43c0852316fd13b63aa81e507fa13ac26d804d00962dfc13b8b810a5e01421fec6430f0e2da420685e50c1a1c1c35d870f0d4a013c0258b8907fa0c9c29785c316ee2e1c3c2859f09d92da6321878700962da4397841916f92da6321878707ea012c59a8cbf16f92cd6025804901be04720f2c04d00962dd2020c1e500812ade2988ca68cdb19b430648e795f2068c0f082148e332adc384451d809e013428e85050e32159447387889637013c026851d0a0a1c642b286690f112b4e2f48ad2963319245d24ad58a3e2b52097c45d025d07be29181ee876314bc1d8445b8aaa116a560c4591581058e05d816286ef195456c437586ee18bc1ba4b13861210ac19b4b07849a0972577c18b15c516062bf858095c70ac4157809881ff2dbc59a80ff16f907a60f48b84812b024c04a8592896f094425b4ad58afa16da056c0ad00ed2aa622e8aa8957b053c572811a89f713ec2ee4aa988aa11dc0b6809894c318142834a5f84ce2e0252ec5750afa07f209cc1610271293e1eb82da9497093c4aa49418c0e35622f7c5ef12811c366a9870c84132edc5af8209179929263018ce4948f2f1c58d8bb0948b33f40fa4a4397962f6c1028b5c947312242dd8a2782e60a32511cbe3040a2da2510c391091505a6124825c818705a406180f293f705ac09c47fb94461fec51e49f584922b224f8c2cb004527be11b82b493870b5c1ab49bf82de03d24a6c639191625324dec5d90a122b2412e817101a603ca4d9c9f308a925e611b859692db25b4498427f987a091c13f4975848e2c4a13fc27f04ed09ae2f0826b191d25b655081e3136512de3038ce4896b) (q (ReplayFast.packedGroup 6 0x106c3ee46f598c6122a08cc50f0952046230dc1050c351ba62ab854684d70a6c12280e9083209aa0a8c15102351b8e097844b13e51b160b9848a8d530d3438146738c5a18ac1b9867306f5197e0b08a4502d202f469844fb8bb2172c13c444d846e2bd21ccc58d0b2a0e642a6423f889a04d20ffc1ff047d0e0e1c186e889f313e427f85dc89ef13dc27d444f833a07f2052c0a50cbd0b5e227821d05ad1a860b780fa807b0b3401e46938f4e1eac20d87b28cf3096c649865d8072039a325c41f084227da31bc55d0abd0b0e6868693058518ce0ca81de8c372e9c596810716e10b0e25482c283cb24c4489841b11e906b60d681e48c2f094455941338262056a063c0c7026515de2a885770b6918060e481dc8bf70e8c24c45f7878210441f045c9885e2aaa2e2c42f199116a62e785d90a01135e2ec84d6896717f425c84b28b4f06ac4a84597803e0f6c0b8871c8aeb34bc549455f835608522a9c42b1559150e40683a30fb514e662684ef034606e40ea45378a222072296c397073e151a0c9c23702ce064a01bc037113101b604f81bb06c201b2293c189134114964fc84210fc5147620d841f100d145e20d841f1015142e0c0812089fb281c2888a0e89e3106c43c44ed883e1fba273c5a715850b5e16b844f06b9138e05f802289c3192415382ba89b3331438e44d39572334225bc5231a1512ce2c18500893712dc01144798c92119e15682ba889705b451344478a2a226a056c5e518e100c601880ac82170e7c085441388ce0fc2204c50f0ad60ffe2f48c7287fb28dc40f841314210e561a482da800f138400343858c0604b435c802280030e2c000436786ce2f0c60784eb18350d9e1b38bbf09ba2f121b3c4e109be3042085c2370b250416082810b02062df2178c19d03e905c60b68132801705c46224009872a0b441864007800e01ac004800b0cb90bb61c284908223154c08842c38a2213c212fc34d0e39083e05d80f683d703bc08f41e78bc61b920d4c1eb11c6193c28681eb11c606a446d81e711ca0b0c45a86170c3617dc2fc840d11ba236428788e1087610c43dc88d701d20f041b385650ade237c2a88ab083d70b0c45a850d0e8e07ac46e85110a26236c47081b30ab2126c26a82dd05da176446b825f083e083c3dc425f98521c241b483e5019a097a0f5c2c30a1a0bc446d851503d623821fdc415088d0fde129802301a209720f5c747134215cc0b283f70af215ec2ba857d11ca0ad404c82490d8a062c0f543f79b0216dc1d6809904660dc6282831503b90be602e8b1285e314343a381b30962135c17882e504a6096a161c2c311c614342fd870b0c96238412387471952236c28788dd03de07241a086df04f90b0e12382f90586237217cc2470e8e18140e4827d03de096c36f83408587144465488da84d318041238ac90e16324c32482ad158e00e413d8c510579099e06f843307dd083e2ac81b31a5a126c26a825f059e00ec068802283db038c64941ad835a1efc20d87ba83cb23cc488841d0f8d06b6210841f11d1069640788008233168c59184c8806f00dc0d681e503da225c08c81a51129046629689a10ae6315c0ef8165016604620d2c8910c560aec14c8cd50e4606944478527163e315c0ef85cb0646135a0f6c1e5112200dc0d6862b03da22542b5820f0abe154c41b8893095a099c15d829919aa1c7c37582030a71099e289856b0b4a2b6c37a420f83ca224401b81ad03da22542b5888f04ce34320f6c55d0ab2154441b888f112615bc0f687091a1d079601b81ad03ca147c4d0857303be05940f9c0b300ba06320f2c037035a07920f6c6eb15f2078c630885883cb2254290889703da223c2a984b10c66148c26b82dd05da21c40f28d4910fd07b644b85e10c5614542718707185e07b441b8557057620ac44941ed98c20a4c42c41ad8c5e009c0d181b3111e06b44488521112e17840f6889515da145416e8c3b0956224c2ab8555106e219c16f88710362069c2918c2700f20fac5af840d06ca083c2a141ed835a224429088970c56009c15d81eb8532147c4d0816503d616dc56a85650af6256404c840d01660cdc27e81dc835b18ac3198217112a06b444b8521134215cc2a8852d02ca2c7c62b85cf04ba045c631818d12f202dc2db41eb82ca0eb405b8099031a08cc64d41ad8a222b5c34e870f1a1d06962b5850f095217a435284ef037214c40eb4037806e1c1c61781a50a42193c44882c3035a22540da8cd4835b193c29683710b7906a658f85cf1951069644b81a9111e069401b8707185e178442c81ad0c6e0a6438486eb03d606cc29484d483d7129c2ec84b30516352c44941ad8aca06b444a81b303d506b632985250b6906960d4888f034a225c31981ed186a06cc0d681eb112907b60d4888f053606bc42541eb8ad215ac4498891096633720d7c1b30e1506a644b80370e0e30bc0d78c6b112e17840d281a9112a00dc3838c2f0e12102436d85650ad215ac449889109721c542a481eb10b205a463081f30072068c26585c30c720cec013829902b6048c05e844b00460d5444541eb852620da0d7c1a9112a069444b85e1006e1c1c34b8c2f0e1e009c0d58219042a06bc44981ed03d6216417c8c3519aa159444884b90e2a2b2c38582630486173c126884b006a09a401181b905a2142a17cc29b1096) (ReplayFast.packedGroup 6 0x99a1dcc5dd06a70f741a94387870e0f5c67b435387b6008a16bcc050b3e2f6a153cb150fba2d2c1b28b8a82cf059c2524287985629f451f840f1431031e2088824813705ac14380c68003026c0004225854e0a2a091cc0b17a614d46044115809200cc2714111923624b4498831b124501fe25f83550a9d010e02e807f01660594024818d08e211bc68f8043024602cc0b2807f031a115c08a82990c420ad404b822f046e08cc3f681110dae155c0cb854f06aa0b5c236845701661a1c24f83ed00b22c84112850d0632074c33786a100d632b420885a4844b0bd4197830d0c8a09720cbc5d70a7a115208ac0b302ca0a640248621022a00cc0c6845708da065c22a8471027a0d4c38e8687093e1bfc11982a90dae02cc08a8b21031a14cc2ab85510c4e150429e822519820c9418881d70a0a09644a2422580661bf40e982250cde1a841dc81a5083e160a1dccc051486300c1dc859b125d19be33786b910de1e9c423885504d621f235cc295052e2312350c7df10c60a4c420466f8fbe21ea2c1c5830ba30a5c3d4458388220a5c3d94197879e0f74073407f8246065c02480b30ba201fc29e845d0c421b5a03fc123009202cc0cb85d108ba160c2268165013208cc1aa87ed0a9218ac2ab855100fe350408a8185077a0abc2458b170cde1bc40eb459d983e16745ef469595362a8c2878a908cdf00c41968319064a074c483866f148e080c1038bb28d17287420e8a808cdf06b403544df8a1e246a112cc0116b62f245dc8bd917fe137c102c2050449174622e858308aa175c226854e8b070d4c22a813d0bae153a0cbc45d009208041a984550bb60f741ed807f032e008a0a7c14f02ae11744fd406b980a2ed45fe8bef00d62eea2b7c8e900aa23c219fc56f0b0506ee19f85d103750ed632883b48ccb0b7c68987748c8b173c2ec850286f30de433283728bd317a431c463388362bfa30bc899083621f230ac9c91386102a128c2510c0e331c30b45ef8bde2e842ce8bac8bdf16842cd8ba28b2f29f420e8a1889d724ac39243b5876a16f226bc5cf0baa176c22740c5818a1a821fcc5d90b9e17542ed819d0b7219bc281417182e211521e2c3c507f1116e14d824087ab179c2f0894e874f12e422d43878c0619121c1c1b309ad0db61a48596867f0e1c19f40dd88660372100c04904010c2e301830a821718fc08542c78c061ae211fc52f1b0102ae30580aa80eb052403a40af827e02ba106c397147107fe1ea8aa8828f32544a640ab8bc217ba04ec63303b901ee0be82b880d7063c1d3807b0d2a1a2c30a84eb04520e2c0d181b907062fac0558b5d00d60b1c5fb836d013902ae0c783a7045208345ed409d97b60754055859f03fe00c2040c16d017a051c11f405f813a020402f44d385be106c2694701895235f42878b490ee902b620a80ac821b03a408646f983060b02274c4e9195d1bd61dd86ef86721bbc19b43ef82ce1bd206ec0dd05de0fba122c2450e251bde20c876e8d93033c61685f68d4b34e41c98d0a8d3f0644030828a8ce3299409288ae8b632f3c5b0820517b915be2d58a970ade2a722d5c5690ad62a522c1ca9b1546159c550420d841a027463344d98c06102a22dc5830e2a153c2ab822c816302c43184035869a13641ee80e7007600d422d45a593da107c3fc456d8a9a151c11885948a732c2c2d141198ad60462277c40b01761c1226ac55909a9123e0ea81918466072a02ac53100aa14342478191083613bc0f2852311da15ac57444ef8322106c2478255035a1384462829510660604138c0d70aa5079e06b8120832323cc20788ff091e06b402a82711186148c49185f103ce13bc0f2856b032113be3a986490b5611fc57182c3830e0b020f3c48f035a23cc20788ff04e2230c29189230be201542b281918a1a14a402e891b0322169202ac48f00aa106c2078531035a23fc0f388c304e31c2c0e7872e83cf0154298848f083606b429189230be2079c0f2864909c21f7c16081811081064625486f703221be20f3c41b0a46248c294891b00ba14342b58ce90952079a02ac50d091e14c4294852311e606b447588ed082a108402e805483cf1c7c39081918db61b2429c40558952178c0f38b4d1a1a068c017870f03aa1a940dc84ef058615942b3856d0ad616c40f2869f0c2a1c04138867100c2064402a8b2e8057178c01585a28fdb1aa42eb825e87031054657434387020d841a1467b8c7e0e7c028867b12f1120624085808fbf0a5c14a88d28cc30e5c33047dd962a2e0a009c013003a039a3ddc0e101a60f2a272cd4f09ca2a4a100c0b3040119d633a81ba8f73078c69d4789818233ea3c3c1c50552254a0b0c0bd026902be05e8161026901d6057803500e919ee328877e84cb094c13285dc8c8b10ac33d46418bfe1914320478580ba1e0e29181de8f0310ac6b1477f8c3e2afa3bcc6530aba16f226bcca90a52135a3bac2df09910bce1798cba8ecf1c2c01c8c928eab091c55347478612184e0e48c36821b184c086867f0e210c2e25d830b0a011cbe12389548e4f06ac38545258ac2086220bc92d12220e8c4714109882e042420f842113c1147628e85248e3b0e5c57947198c560aea084c4171456105c20e89ea82031c6440687e9081e1fda07fc0ff02022db40848b288203041c0808b268e331c643f687de8e33))) (q (ReplayFast.packedGroup 6 0x190444f851311360724224889d111e143423c88a30ad21724440860f0e8e13ee08584fa8c8318643208643852a2662320c295133918660e4860503de091c64985c7017609f2307c1c91a8517d642d82931071172620a86688b8f0a0c38544498b8e11243858c930c3e181425c81ef017e0a0a2e3c99d0b7f0a5444f44498a26266414a889a887305a4124825b034e06c40568623089a16cc22484390972035406885548b671134694458587ae11222c0c18b05811556124825b03620bec0b484cd817a039a16bc2d717f913062b989a1096b0594250c6fb0319126e0e382b4884b16142c38098824b0494212448181d22dfa1b1c2c301bd0d7e1f380d5079617720aac15506c60d841af8b5686c72f9c1b28b5882ab2d6c5fa836317d1009e0138154886b11fc21a438189e60e02007c00f19a5037e00780de8773003c1dc4353801e0d4a084c00f02110e1e007838684a3003c1284193801e064a230c00f0e39113600787888797003c1e54449801e112221cc00f0f7509960078264886b003c240403d801e00f2219c00f08990e16007838487ef003c57143df801e2bba1dfc00f077d0f5600783f68787003c2c041ff801e07fa1d9c00f09690eae00789f0869b003c37f4253801e094a1a0c00f07650a0e00783408453003c33e4157801e24020a6c00f0e2d04f600786f08273003c09e4099801e0262086c00f0755008e0078022820b003c61340dd897e3582056c249159502866918cd0812312ac19e83c305be0f5463485c70d6e0a0c67f408f8e1e33d2046c555069a1aa42a584b900a102162ee804f801e1302026c0d10097003c3b64049801e069c1a084bf0771009e09c8156802f003c0708968801f009c590800f0862009a007c0270c86012c013864f002e003c21a86190092173c0c280e704b9012e01384390c8501265668026800308a4000404588320432020c65503120af2013c04f004e19541608281008212840a682110a1a012402681d5034606cc322808f0a4616fc30787090db61d0414b874d0ea231343a74027808214340278091011a0214013804b008a0c9c18e866f077a104c0c685b30159012e027808f004e01042868049009a07540d181b30742011419385230b7e0284248802700960124210841b0e56047c0ba849481431b3c36886db073a183420d87690ee231343b5404f80820284047850d0caa013c026804b00921914294852f0a46075434382110b7e0b040d180dd0ee609740b485db0b9e19dc2e4860d0e121b6c1b48741020a0a5456b875c823315542308aa4820b1cc43b4849b0eed0376108804f009210bc19882dd15d61d3414b873e8143023c027804d0092009c0508331066e0b7428685290a5e148c0ea81a30b7e0f7c17480dd020a108420a87350e621cb43998729074617d408c8738820b012c024860d0e121c4436d86bf09a21e343988761020a17ea1efc5230a521434013843307be1cac3b484211a5e13421efc04b0092106c30687090db60da41ef83e50b86033426680ff0e6116fe2ef8b7b0ea510ce322850d004e012c0248641023a0334219841b19c61adc359869d0e2218345e885bf099a1e2a219c749052e1cea050c0a106420102050c08f009e013402483330142190421586450706333c29181d508661cf414b874a8867068c320850d081a179430687090db61d0439b840d0a1a1794306870906d210cc3b28169019a045c2fb82b90532196a3a0c7430e7e31343a047378c1a1c2436d81a30ede0a543ae8c4d0eb5028620680a10846012402783330a1a009c047808d010a013400786450706333c29181d50826068c0c6807305820ae4315862d0c920a641be80ab0e6e18343b78b330e120e8c36d876115ae1d8a050c40d087a023c024804f0666143405087530c1a1c1c61787090db6009c0268c6d02ea0e0c667852303aa0b0415c81a30c920a640a387930f2e31343cf47538bce178c2918756811f0134025804903ba075402285290a46068c3ce87910f2a023c3ac8277190e0a6418d87a0811f1e543ce8049009a07540d18091011e012c3a98299057619243d085950ad6297c56947538c8a1d4c026804903aa068c18d87a109c20a4c3af4773802e003c32a821115b2039a3b7c7430c8a0a5c3a8476582d2045c58c47378e6e1cd439c8cf30e6502b6027804b0092186c19887370e5a0e8405645ed8bda0a6c5684687809601240c48437023d1906025804903021902322c04d0092191221cc439009601240c4811e8b93172439684110e550896124822488d711ac318452588b22ad2038c0710a4919be2198b348cb7068c3b9876b036614bc3b4831b0ee119160d581d48c83035c08d40a981522df2313c2490cb5172620f84190ec9104e07184130bb609722d0c29b09cd029601480a48b0712a428784c88a83117c2e4453d88660372252c5e50bce22dc14b884881bf2b8c6c140dd81be0374024804b0239037656385db094a0372178c5470a9a08c417844d7845e135a271c33b05b5099e465829710b5037606e83f705c6099a252c24b158d126e06785f689031204571864084ab095447b841111d111c600f801719261bc4385446f8b3616845f143dd8b7208521eac33d1a4d0b162f283d4808f0b1402341099282126a080c10902010e2e18185a8808f011c1c589a8877318841dc4267984e) (q (ReplayFast.packedGroup 6 0x118e01b88a3113a220421ac5690da90f760bb8d1081d70c242868781025a0b84175802301d60e1a1e1c5e50bce252a1d9c56915090eb609389430a2a24f217bc3930b2506566158515032907660ec8031024e14340d582f70c6d098657f85f714490766018850d0ef200c428680ad016315740d582190c6e07642dc83f9062a141413085ad0b5e02c2164c06104290afe18a8d3284370cdc19c830305e907661ee81d8836f0eb42bf85b682cf10d40c189a08063059c01881270a1a05ac2b9805b07660ac41e141959a3a11e20c2c5e30e5100c601881950ab214340db405f926a0a4c45e4031832a104c0b381950a1a00c42318651076e061415f867b0b6d00c60b382c909ee065400c813b024e166428683b1134215cc0bd816b19660ad4018821b046e16dc194831f14862d745ed8beb005a017a30bc7d305261f0227bc51d0a2207ca1dac42b10110b2636681958a1a065432883b7157606541db84f70a1a06541da83b7024e0b2430b46919416107c40c464b9426107c41042c9876e143421b89d319120044164828301b60bd227bc4f70ae5185e4d085730aaa16dc0bf89ee8b6b259c11f457d8afa20ec14a88cc8afb0a5c149885c855b185c14b81e483e7192c156419582ce049c28689a10ae605940f9816b83be07740ca8235046616d204dc09b02d62b1412e441381c6104c12e83c585de0b8c129438989aa06c40d384a082cf059c1c483c483cf01740f3457b889a13ba26cc5db049a1c1226ac25b04c60384129449b8a1a180c184812d0935128600b825304b9126e286830b0b52005c12e43c582ce0064093850d09aa0dc632985730582059415a857d038e0dc456a435992f626144c98ccb13290326044808703060ad41ac40c38c060c2409689d50186032426c406584923184032828a82cf049c28684d5134215cc0b28193034e06c42bd83c502ce0414631818d01120eec02d849a878b15cc4d08165078a1554250457b8ca6143402e82c303ba071c263871d0131150604981f70a4f0a9448f449b856a07741248470878b26842b98165076e149c56a85550569064e0eb8c610935062e1e28681032616f20b3c6530a1a0edc217854108be059c56a85b7031615ea26ac5790d220ece0b9850d055e131c2db41b783660ecc26a85d9036d1ca62f285e7129115ee2bd80988e3b15ec2db46718ce226c238bc90f0526265a2e8c5d10f791bfe3df86fb852e00da378c88f052e242236fc29313111b4614c8d828d93230414989368d8f025415a46a991820a5c428468781260a9440143df9b060f7c160467d92320a4c4ce45b38c4609246308169034e06c406883cb0b6519de2bd814d829a16da337c0bf01cd049e0d781268a2f145c4fe84210fcd19a604480970779199e64183bc8c4f05cc24444ed9a1221c2224c44909da278a2dfc5bf13ca10643f145bf883e10443f844e998fa255a156c80508361f820f6c9250526269a093c1ed0c3213a42df850d05520ab432986270b7a154409346278ca6064e0c982c08b7f15cc0f644e983da14342df84e90b6d09de0b182768b9305ec22e812b16a516fe0f6850d0b6b194c38c85b489ef143427b8540879f0f3c22c817182e202f422a40bb817609f22d2c1050bb9156e0438d6e89ef062c27ac1390b6d13a615582a9098d137622c848287e718841e785dc80670bbc19c803307e5131e1d683bb013111c623885b688f31dec4fb447189ea13da05dc24701ea02ec12e43b58ab60ed2221c0e50c4d01be0378098878b18bc31685b48567169420884190fd5093e13e86df0cf107b612782b303da145428884dc83db0acc12785150a22110c50781ed0789110e12785110a2a0acc22183c5878a2292221c2b3049e144428a8a730886181c23c8a99048e1c9c385876708e224842df8a59098e13a22dfc9210092111427444fb85c6008a159c2b30887093c28a85110886186426ec7271242137439389210caa06143be84e98526268a26ec2971149110e12785110a2a186451a8a7308f22a641fd8299082a13a40ba82b8878b1c9c14b8920858f0b1c514841910150b1e21084150fe9093e12783c50b92186416384dd0b7e117c483844305c613ea2dfca830bc6227c50388150d8e11b452844fb81aa171a26ec42700ba06240f543c58b920f1423c8a8e878b172451885bf102a106430c8a83058e093c27d8a51161a179461786bb18d613741e244fb902a227c36484fb140d196e16983348c4f035401145bf8b92093c32a81890efa267416385be8b93144c30c82c711361c9c2e444fb992610bc06a8ac105c6171a224c41908221f821c0c2e315810b1e108824f8702093c5368513058e29a21c0c24f0702324c0718a0708f22a3c224899d0542131c3138a5088931c9c1498918858f181461e82470a1a324c238870b039204f413c827d058e26fa1c0c24f187a091c2898c9308e21c9c38580cd01c204f407181ef122a280c1c08a2d0c0e0f5c14989990c46021400c43818a2620441c08666856714340e4860f0e8e12e427d424f88920acc5368513049e29a2322c2a11a2d0ace159889f0e4e190614b89188567112432085131136072468b82990566228c1fd88810e8e292c2b287ad08422562320c4490a261c9c12785c9852e2452127cc610362093c311850d0c0a072413e86df00960f2c1698a608893) (ReplayFast.packedGroup 6 0xb8417582648187006420680c302010b1e23f8362853f068c6bf428f8796169213ac2110aa906d60da8cda801b0f24006426d88860a0c13141e38496110c179825281e3091c30281c904fa07bc078804a83b30c0c25d85230c060a3a085c5fd1b06042c28041c3861206a629186030d4a0be20d0c3931a7104b621e8c0281db129c2ec84410995039629183090c0604b200ec2530039006e30e86490d820ba4232861d00660fc407283eb0bfa006c076836d04a500ce2ed83d307a2012a00dc5230bfa360c15882af068200cc07685db0bb2092c65d844306060b6c280833300b6006a076c25b04ba06c41af40338a46328401985d70bb60f4c1e88023050603b20cac2ef05c6110c08285c481db070c0d08c3f0a05029607680a482f311bc2ce40ed8a1a0f32009c275002503ae4d18511133902960ec80ed01d602940d48211088d03ae07680a503b2049c286821102f203ac0c740ed81da084405240ed8a2614540ec80ed03c6111c14f899881db02940ec81270a1a03b40bcc1ab0caa03e415d82c102fe064a076c26701d70b9421c855500ba10dc02040a5814a03ac0ec80ed024e25944b884ab0afe143414e841302f21b241d683c31296089c56583c10b5e090c58440ed83b2049c3548851052a02b449b40eb814a03ac09385150a26258c286829d12660a4c13688ba81d7049c28a884d052a0a5c49980ad11750296093850d014a03ac02e80ed032a0b1a0a8c15108d210ba163c1d9088e06a614a82970706144417e40ed814a03ac02e81270a1a03b40cac181013a077411982b881db07640f189990a26145414f844681d702940d482c701d6076409380ec81d7076429e859901d606540c7824918c205a402681a305f61a1c0668161072a0e1c1e3853b11520a5c49343c790da0a5c470438790f20a5c47842c7835207640528387133a09241638ac9113d0b1e14b82c6870f0a4c2cc8918835302940ec812701da145417680ad0b6609246308169009a069c17d84e10a8205841ca86f103520a5c43483a308c506a628a88f9122e06a448e83a308690bb62cc826784ce0a4c64f40eb8a7a143407541bd91d60a5c43940a583b2029417685ad0312310c3848369037a14440ec81890b5a10841c188a5070e0a744d143878a22182c1c188a5052624842098519035613f4066807107ca0b7c4bf4383852a0a5c4d180ad124106f60ec82ed014a06f44ce8a83150e06242d68c430e0e30bc38486eb04922bdc54781bd09c226720dec1270a1a0a4c14a81bd12310bb605281d903c62664176829d088d0bb62898515053f0a5c056891483c7144c28a81270a1a0a4c14a8915037b111c0d5838903ae008403081910e32157a052c1d90a1a182c052841302f210f414e8195037a145413681d903c61f1414987d483c70e2401081fb03b20e1c5e58a3b131a078c47e429d815a00620dec1d902f214340de826d82de1464565862b07f20b040a48b1c837b0e2401081fb0c2e0e1c5e58a2f11f2078c4c5417987120c0c00a801f0a1a126c1c2857b019f071c0df40a583b2143405281790aaa033c0c7c18f10c20a4c41f418f852a0a5c46840cf814a14340bc85550a2a07cc0de80cf0be905e60d58519021f1bf402c81de819f14540ec850d0c160a5414b89870fa6232c0678177044e26042fd897c814b0764093850d031e05e40878227014a07640bc8515037a179c3088707185e091444088390526216c27084631146166c4c742458bce1844388867f052a0a5c46587c1190205a40bb8cd8844f15840b7410f83b21434093818f02f2089c052c26d0bce076430887090e0e1c4436d86eb185e1a5c33f86bf07060f1c3d888a9110a227c074824510c213840b48c61115e03340d183fb131e0a7c14e810f099e0bb40528a56848b116c12286d1115d0f1e2f386110e221afc33f8295052e0f1c0568c990f890f1e3ea898d11a203a40bb8cd90a310bf64ce82c7815a2462136c895052a0a5c4cb80ad121d089e0ec850d024e063c0bc860b0a2a06f46a88869052a0a5c4be80ad035106f64478295052e264c056890882f30b1c28a8178831f0c243018423025b04b429b417985fa05e20a8c18102a1003634b80e90e2609b40c78227037a1a1400684af078e195a1cac4bb06060b841ed83948af7042c6c1453789b2096c12e81b10af511d604385c8885f060455e811b00ee2b94161862d1a8103b6564824d01ae01740c080ed0572031408d43d58836243a00ec3d5003a012a1b1c64906c50f7e36f88f0879b06cc114825a870f049c1c486f7003e03da07cc64701f10e0e3cc80630f1d08a62ec824b049a08a46ad4275955e32a41c180e104e9004e5578ca90706004c126822885ef0f34211860306121364277825c85cb117c2178655184a02b46308563034e06c40828ca0831314dc40a416f835602b456583f9042903e623a83de809b01340b440418312010407c816f023d09d6172825281d70c2407580ed00221e02076c50d05f203ac3348603061204b406d8387079603b417b82748b5f257c4b2894b1afa24ea17bc39305ee192433340db8362036a2ccc1ab0f09111e2cc8513088d031e06389e9083e1fd22d6ca6d0a2229ca279c3e509e6310a2ccc8a50a22227a2bfc12712ca14444b5455d90ea106c01b45598c82227a23cc8730bee2202075c60301d5))))) (q (q (q (ReplayFast.packedGroup 6 0x56a1f8c24913aa15040b04237824208dc28243ed8ff21fd466d87f280fb2bc42a6862b00fa1c621dfc1dd05de02740c8865507c505fe0bf82c08177072405d41f783ee07ec092c089012e0efa04ac7c7120a230c46988ff024a210203ac719058201d404a821287c70d8c15c435b95820fac34c835b0c5a318c160428384a60a0a1e9c34b0039041e1a68c770a9a153c3158433058100061e983e3020e2de45a3800117010f8e5ae8bef000230121e9cbbb020e2dd21d3c1c707a2026438c8351074e05021e8c425038e1c541a8809880af1c6c02b43cd873215221e4c3510a8d0f0e02785488783128c36e43ad97562e6c5b1802516750e962b981dd046626840be8653058619dc04c404180820af2176c25b04960bb2114c8230452206a1c1c7e510261ff46b987d68703074c601437199261d9c2668d1886c70224049818c85fb1c241b483e500250be612483b8824312ec2828cef05b502ee123860504f20aac1238605017503ee12e8121023a09340be80fa823708dc363404184ba010408d42f796622d1429a8b3e85df07740c882ba85db123c15d42e781ce09340608c7d0bba0afe09b82ba853f0b0425a82ba850b19542c0410f8ad214e2025c46500661a641f682e701aa043c025417982f2308c5f0859f1839081e1248169040e176425d84bd0507110c12e42758fee28ac0bb888681d32034074896084df0a544d2426b91420a544cf4269852626ba12ac2971259093e4568295135d050604b8140848b05cc36280970569090e05b83bc8073096c12e8039189d08ae184860309b2102c12d825d07b21972114c813042e209a0aeca0d140a085c50b412d941a0c6c50b4047867e04b201fc53d142a0f043cd83e10d6e1ac41b4869d185e1aec3678295135613846308aa1034617ac567898f09a2124401f849302ba08ac1d2856b008d083e45582971251081e1f385dc83cf143c0f1c4a90cc9076636d83690992170c1f1408b811614bc37a41c38f5610543d441b5869211520cbc5c30cd9064e4da83a313ed05be49f85e9128d059e17e889c825b163460241198b9e13641808252821f176c0f1410b8a520f3207bc52904510136124804c81e30cac15f40e58a46183a062c61f0231030e3178196812b0a1426b404184de031201dc2470cf100a60148674803716fc1fe400d814a003429e801b0c0a091c0e48727035e1c2c6498c3d12aa09a4322827904fa068c06681130026018c133829913422c0c0c786e10d6617dc44485e109cd006e00680db003a00ec00d840d001a01040c081e68083006c206800d0a7a166402e8041008b095414b84ed08361054437401b801a036c00e801b007716cc17584bb0a46070c185863f1b05006e00680db0b32017400d802f81ae054200dc00d01b600742cc82ef0a7a0294252801b05da018c6bf81a30f09006e052860d0e120da4010824918c205a44ea8541034603340b0801b072a35fc1c182fd0bee0a5c477401b837a11e42fb829711f1003630c800d081a0394006840d012a182c058801b005e084420981008037003404a824918c20bec00d82750185006e6308169017a0a0c343840d01c60e040b0400d801a006c07883628037003402283890976148c181801b00760dc40ec403b82ce042a00dc00d0036084429180a50c1604b200dc413001b006c0068605048e0724127400d812a011400d803b04ce004c03180a5001a148c184810f03462c0c6bf86e10b8217842f386b301ee0f84066825d0b5215e42bd410f821e098a01dc51b096206cc6ad8aaf00761bf2009c6b910aa0a4c419400d803602540228063014a182c25280b1005e10f432a80f90a46004c1338d7f0346096c12183f90019006e30c8523008a025400d83cd04cd006e04a82f7094a011403180a5053e131401982f70a4602540228063014a096c13185cf0bb2092c1e28443041e0c0c017850105b60fa42b2833b0ffe1bb41ce860d058a15e400d40f790a60a5449c40b1841e2c1c07b402f805e0a5c14987a5108a1bdc42b402f805e0a543db88c70dee22ca017c82f106a1bdc3d1400d858a0254022806309b602946bf800d005e0a5c149851f10ca06d40c7406381620a5c149885e805f029400682071799003605282c50c1a1c243758707016215d42558063005e196400688b3052a20ba006c16f052a1d143db800d118d05be41888350f4609ac42140b1919e0a5441e4045812a11141248169012a318417d80bd0096191421c820f019a068c65480a50aaa138401982c50c1a1c2438386db0d76148c1718cc1008a1bc405882970f5a2204240884c816322ec1228838808b029458184cb0b8601144278297117d011602282971126220c63c87ae808b02943e1890d107a011447d409583561c9c56580ad0496089c26a852301620c0c0b781df0b521c6402d82f3012a064a113c523015a2b2c0d5822705f1030e305852301850e0e1b489e71a462bfc4dd8395143d01160bb804486c7181412381c9192609e413e80d3137d0d7e1af8411083e1f421afc7cf0832260a17ec0a510d6028443b41fd85b6173428340b18c6e02c456a81fc851f17f430e828e85f3077c1fc845116390bce2c580de85df32a428d822885d7147c4d08573029a0dc2174c195198102ce28f8c63031a02cc05b847103b90b9628f8370829b15e4157814c84cb) (ReplayFast.packedGroup 6 0x16c09c801f053e193c0d9862b082235341de854904aa03ac27b86a081d705e40754255894e000c0d981ab034609546014227800606c40d3829f0c5a087c07381ab0366096401c81f90456032c23d801f0c9e189431580cd034614340e9826f006a130c05f85df080e0a0416e833107420f0430d86a107f2089c0f9851d005610242b38826850301c4350851715da07ca137c00303a606c40d3829f0c5a087c07381ab0366096401c81f90456032c05e844d08aa007c31580111a9a09bc28483310cd22bc41e6426f800606cc0d581a7053e18b410f850d0362096401c81f90456193c31281a3080e19bc25381c704ab1a844b78c3b03e5080e10181ac844f145c41440cb81ce007c14f864f0c5a18ac20880cb077e016c24480a701262bc42ca822704de0c7c18a8255071909be053837d06f20c441ae82558a120f32113c3bd06ae152c2278179031d032e073864f0c5a18ac065848884470cfc2d840cb803e024c04380cb15e216541118227061e0c742848379079a1982113c38d06fa0f3418985088447007c1de83570a96113c16b818e83f30a7c32780030366069c316821f036218940d5840d080619bc11181f9038d088e14f864f0006069c0d881ab04b20fc4220421f81aa09b41718906836b14542898811140615c452641298252054a095c3db08ba04ac0da84748433296c57f8a10842b0b841a08332842735fc56b881a82072cdc5d4810316fd082618384b90439080e14b86928243048413541fd9236075e14b88a081d707440758295088d074612a88ac838f06cc0d58267035603b434e811482a70a940ad41218a1e145413788a6822b1c3c3e586a081ef06242d684fd09e615fa070c1890b5a0f7427e40a38222025414b88a711420c6c4584095852e22b203ac3e5141501c617e86a080d70c0c16a860905021772030c01f0796141409081fd07260d2c1de40038e163184131825b0baa173c2ec824b01c2045400185730a5e075c0c882e50af20e2a001c26304b617542e785d904961c2c070811500b603dc2ed8c61000619246c182af01be0b0417f84110296052431880a318ee124c2b182e1068a0b6a001c26304b617542e785d904961c2c070811500b6318404a800303ae01ac0388075043208540a485b900c20ae40b983a680d7075c131825b0baa173c2ec824b0e16038408a80590bb6318414f86fd07fa18ac1e282270606085464282da80070254131825b0baa173c2ec824b0e16038408a80591622176c630832d0a46074419583250632046416d8153082601c40808075042a000c03540758c5601d20a9c29f0dfa18b41f5409584c6096c2ea85cf0bb2092c38580e1022a016c04a81530406075c10481c70396024c64841c7838e0c0c2d4839508ea0e7c04c420982a6120a101c0950826096c2e78b1102a6040421e82630baa176412580e1022a176c29181d106560c9418c82db09060d542c6806a82bf2f8c1018bd682a7096c2e78b110e1603dc04a82630baa176412580e1022a016402d85db18c20c0408c840d06520c8c19682db03ae0cec116815303960644049823505721c64340821f02ea1a242a4815f014a1a542318d1b0949057e104829b067e105c61041538bb2071c0a9409584b6173c58882630baa1764125870b01c2045402c80f70bb6318420880a7053e1bf4109862d078a0fac2068317065a0b6c0eb822d07fa34e42d483550aca128c04a4069914624744e7806914e1025610480951862210c14a88d4812328644bb8a8d135e298c54b8a9d0be20242041c09f067a24140418a52813f285454a81e71511001e5e08bd5173a2d946068b8d182e088c0af809f000d120605286a083f31a840efc4470c86063a070c0e10a5e077a070c25b0b9e2c4438580f70496098c63081df03aa148c0c8806107fa072c15c87190d02360c10a80e10126025c11a8175027e0524245824d078614342ea848102321034190868306fa0cec14d833f057a118c25284ad1a3607e44ef83a3150112964d282931245118e5508973135617b453c429b92de1f2c6368707185e1c243758717088a0a6c53b87fe853729ec4ae89950536118a210c345069e357215ec269125905b624d871707be0a4c319899082a716a417981bf084a05ec09c816d057a18ac316854d02a60d2c03b4419883210844dc44a38d42063c28a8266893723c44e58902892717642c483970a9d11fe23f80de8903173c193831309b1113e0d68053831e099c03180530af9084e12d82630e16046421186fc8147084c10c8557089d00a65ee8bf316722fb45fd80a3005111c60b4801902961dfa237c91b08d30a4c4cf446594de07a45384463828e29ea0ccc0e10bf22b342ee813f0332113200ac0150bb2293c2dd848908ba0d246a0445b845a01f411a854e88a3258453e8a7915021394537444592b6264c535890915be29c203ac55700e9110e09b857288830034350418b8ca6062a21bc42f0d4110d619f8c0686e70dcc1ba862b0ac208ea10fc2b90e32087c1be42fd85fa1f2a217c96f07f1104663182c1057219240a043fd83220f8c0e54361964a2d0459f8b3d06c206ea1f8c61f09720fc21fdc5510b790fc65248585004500965a18b91175e2d9c5cf81030049067606b850a8083060406b804082c30fc4311819d0d7a149c0b043f980c635fc13340af815e)) (q (ReplayFast.packedGroup 6 0x6c420180488053000c0d881ab034e113403080170602038c0698085036600a459089bd0e0a177c04a813d0e320ae40bd8c5f01d2056404b8397035a06241408227033e152452785ab0c6a0b7438f86db0b0611a2074c047034603a403e8089012e041c38c856c81d303341a8815b02ea189c15c40958052018407180030366034c0d881ab034e113400b83010e0a26f404281a3012a05dc0528301019a1f2c38486db06d21bac0748a4f05ba13441f2867d130e23ac50187b9140903a6066833b027e0a6415c839718bd00a600181b10356069c030801701c6034c0428259036603a409e80288293100c629413b8a1e0a4c4d240298852103422683010276033415d87190d020ae4312817b0292100c01441618a8e1534118807c82b70cec1a5815b14322a344ed8a6305be1c320adc06d010617ec36786db06d200b2041c9c1139626da036c9ff138a29bc0f38a74805b08640168c4d102d00b610c8c4d14a629bc5808a0880530fd42ee82cd18a6013c1bd848902b2311c15e833f094a025c0e5802903a60d9c016808312fd00b65ff8c0b16d63054016806c81d310340428095014a1f2c38486db080603a20a3c3230642077209fc0a50f961c1c617870906d21b6c4b7816d02de065c0f68591151503a600181ab034e02540fd80850b1a25bc0d8844d04b206cc074813d8282189a074c0a505760ae431281750bba03b433e80a798da111204ac0030362069c226825900c2034c027861f0bba04f404281ab012a050463b86f30a9218ac62f82c0812b0ae438c817b18be05641e440858006018409e80d3082609640d381b10a420f2c2918303010a10f40538623012a17343718482814f000c0d881a704b20184069813d0a460c0c04281ab014e11741ed812b136604fc070c2450571029e03080030362069c12c80d3027a148c18180850905025618182cd1a8902161c283f1019e0c2a030c00304b2069c0d981b1014e018407380c1017a02140748609012a0ee40708c7d0522151422a862d07de0b02098c673068208ec1ba40e98006069c3278acd0a620aec14f82ef18c608041484085800606c403080e7017a029c12c81b30356148421e809501c2056c0a982fb017a0a441178621018212e412f80bf00220212070c41107de1b1415c4095814e120a042c523012a016c0428099060e0cba04ac52303ba13fc19a408580b610940784061814e000c12c81a7035600cc06a826d05c601840428b2107d62b04304862d0c520a7c2ee84bf02c1021603080d50006069c13682e30066029c0588259036606ac0d881a3081a10c41f48609010a120c1f9804905b2163419f83cf08aa03ac09883ef0ab6288414c807306e6044411581470e3e1c8c39286db0cc61afc04a80e112fe17bc1538ccd01d209d2070c0030366168c076854314de32644504085814e0184218860907d2103406a8003034e09b4171803304b206cc0d581b1034602141f9804905b202941e7845501d604c4510829906e609ba042c0e10c4602140b040e1853e18942ee84bf014a10ba030c0d50006069c13682e30066029c0d581b10a420f2c291830305b6018420680e10d42188c10380eb0bbe0a642418355046e073419983a105fa08ac49842fd85fa328c48842fd99461bea030c3030a460b8c01981b100960cd4197805b039a19a403040eb87de0ae2070c0d50006069c136830300660b8c0d883cb05b6029c00680cb86aa120a057c0af0571029e0018259034e06cc0d581b1089a032c21c80eb01ce00e42aa80bd0522056c0a9822f0532029c59080e10a1a0efc02d8099031a0c1416085090c5614b2070c1a301c2028a140c81f1422107453a42278d1620b20c4c597105103860d180e102ef07cc11e851c81c302f406681a30632097c11340a78196000c0d880eb01ce02f40ad829904b20a4411781530356155421c81a7019a06cc0d1840d08520a041df805b014e0ca404c818d05820d1c17e897f08ee038434a811105aa0252070c96f088e06d407b81890b5a03840bb836516a10bf606681a305f90a060758003036610a420680cb0362039c05e815b053206ac2aa8439034e113406681a30a1a0a0412f80a3044f25bc3e587090e0e1b6c1b48c2f064a0cac0cb822714150cae4b7816e864b1f2c38486db03d207e217ec3190222078c17e82d585aa0c6c0eb41e393b62a3454b81e314310c6606681a312de1f2c38486db062607a40cb88a3052e24720cbcc4d0996065c5094313870e0f1c050855885fb2a6c5488a1d03ce277a16ac297114d0a0600181b3035603ac2868429081a032c0d880e7017a056c14c84390c46068c201866f04de044411581470e3e0a5c36d80ed114109be0d981a30f9607a438487110db61afc07681f908ca095666689ce84570a5c458422795fe29520fcca9915ae2a3a034c7cb0e0e30bc38483690d561b6c0fc816f00d2132c62685c307c2284a0b7ccf302de19b457f85c3099629320b7cc8b02dd07e63e5870906d2126c14b838715fe2232075c0030362069c22680d504da0b8c211821f06022b04316868105821b9c6318c588197000c0d881a7089a09640d981ab03460a7c312862d0c9e087c0738039003e02f40fc822b0196115423d8227077e016c0c680eb006a130c05f85df0902300c35081f30dca1472075c0030356069c15c8c77077e) (q (ReplayFast.packedGroup 6 0x26b2047c58d035606cc0d1808f02220cfc0af408f8b1a06ac0d981a303d203940478a8b150a24742b3815e811f06ac076869d011e07b2072ca9f151e286c29d89dc810b0cbc0e9833080db000c05b81a70362005c00c80d30552032400282590211013e00180b7034e06c400b801901a60aa4064800504b2013c084402d881a000c0d381b1002e006406980b70552032415582990c0e038c55b8259019a06cc0d581a3010a143409386950b8e044418080e1007a0424629804f067e00b40ff805b042a0ccc31d84eb00d900b631d871f0db60da4016826881c3187c19f8ae0810b103400181a70362005c00c80d3016e0aa406481ab05560a6430380e3156e096406681b303460014202827d039e0734084804f09860c0410a808500c3078c19f811100c2027a042c0850c1a1c2438787070db6198c61780ed025a0122002c61f0b1a0012064c30901ca07242918505097612e462e8592816f005c303801901a6000c12c8279039e073415d86250172000c00b860704b2101413d40858bc2178c0f64081897e0f0c62e859480c3082c2344019800606ac00b806106e2096401c801901d60a6455b8101087a02ec0d981a3010a020413e85df016d020600181cf1805018600b80d500c234642e3803305c6032404083ea8193005c150842301d5018603080d5002e006400181b1034e03242e684dd09f60faa064c00304b2009415580f504fa073c0e681370173069c2e3803d0cb5020e1a5870280c310c41f383e9081a005c00c80bb000606cc0d580610bbe020c05bc1a301671a84050c18f011b183438486db04ce31342be408987f21a82030c003002e006412c80250556026c4d98482804b0ae40b1827a8033005c0018259036206cc0d581a70346181c5888019007600e400f83d904a209f413d81f5039e07340e482ab004a063409b80b709d201842068d710672023417a4061802e006401d83d90006181c12c803904fa09ec0d58b11039204dc4ba8083000606cc0d5803584ce03b434e870f0d4234542be4025855600ec00f825103ea0f6405e8607058218ac312897509d2129c01a861b1ae2023403c82030106009201ac0bd00c200d40288489072e152a042c127049e044416a869480c3103403c801108020ccc1d080610107049c350406d80da29f2030c103075a1f6437f84910d9e1b4c36d86630996168c40c856b1021006600b8003034e006463180610556087c22c848880c3000c0d38681043d00660d382c10c5a087a00bc0030356006432989a10ae6005c03084710489018600c85731342059400182590362069c26080610c4617342eb81050cdd005e00c8573053226840b281750ca60ec42978003035609640d881b3034e068c1fa844d0a56018400b80d301c611c4064814b06020504172877f086605ac2db83a106521c142ef8083035a02141138691047a192a042c6390e4a1afc24a86390e3e1b6c14983588107177c041808509321b3c36d808908c6277c50e8ccb152102260188c6c810b177c62a89c7140229c401880a0810718e438f87210e4a1b6c1ce86bf092e0d6414988b918522442030c52f031a0d8c059805b0139006600182590362069c0308019010a020c1a986e2810b006400181ab034e018400b81b101061174095835313661a3407040838032120a033c4bf0a9d00a625f81608033000c0d581a700c2005c0d8844d005200640338355025d019e03080290c46000c0d58259034e005c00c84bf033206c422685dd0bbe034c09480f3010a1a7c18080e3019a06cc0d180af0532019c2448c6502b208341c8858f0a9e151c527828916aa0b740ba808301120624140822719d20c6c38f8a5314de205c50483691601022628e8b4d03e5020e16e808305ae29f45688aa28107020c0da87cb03d231b43848a7103b22802041c0f703d231b453f4067803212fc180840d028e293c19d834b06a202241a6805b03060774286832703c602e4036806701061a8c35686c30d6a00b2044c29906a20d3402d81dd0a1a1f2c38487070db60da461780490656065c52a8a7114162c0440c40498c7207e2014c003036206ac0d3844d00c2005c18080e301a6021406681b3034600a422e808900922c844de87050bbe11dc0ad82bd0b1a0cfc0fd813b0502089c31a871f0db631345378817083a282209dc43f06020fd46098bd712da18d438f87250dd61afc09d8a4f18320b840dd8ccd00d904ee19d834900da027c66687ff1399012622e86210356069c07180d3002e096406681b3034610342148049057a0cfc09e8afd028a1a3420182b905820b3414c862b02220dec04f84690276082a04fc09f13b10226030802908ba000c0d881ab034e005c18080e3010a06cc0d18149137a11dc0ad81fb02ee117423b815b014a182c4b7847b06021f2c38487110db61afc0448afd149e1a3416e82e10572134404a829908ca07a412a408988ba188419d834908a6158c0b682b50dae022434d416d8b1a029430582b902ea0a6a0adc3550ada2bf4315868d05810526305845d0c4206c40d380d3002e09642068049014a04f457e81450d1a100c15c82c107720b3414c862b06f609ba09ec621029104b6096813d027f159c1d9413d93360a4c48b412d8b4632ac4e783a314e103a636d80a51afe2744691812c812b029438b83df0cfa134c6bf89d68093) (ReplayFast.packedGroup 6 0x2940368229024602543ec407d875e158c1e0406d831e01b40bc4059800a009c00081ab03a6193435080050caa0b0424f803912de009c0d98005034e00c432a82bb053206ac14282c1028210cc63b81b101ce007c066805900fa0214186846d043a063c0da808680fb001432a849d0581016601c8027000a069c018865500020aec160814103a606c4073801f00b20c3424e832e80b300e44b78027036600140d380310caa000415d81ab050a0b040a0843318ee074c32681b101ce007c066846d043a063c0da807c8073001432a802700020aec1608285028210cc0d581a718ee00c40e9864d039a06c4073823b01e214141d480390881010e50a84e7141100e618b84db017a007c2998209008600e40d286a105260d7a01ccb97169e2e541028b928003009c0d98005034e00c412c81ab0002155406281b101ce02f414881f102a604340088039050a0a341a6839b066500e60028027034e00c40d580010aaa06c407380bd050a0964146834d0522188c32a85230a620b04243853f017e11cc3044001804e06c400281a70062039c06080bd0356195412c81b305760b0409b8c7702ca31d411981dd0a4614c4000846d08ae182455282e701861772000c059000a009c0d380310366195415d81b101ce02f412c81ab18ee0b040b28c750466077429885230a1a0a140a08433053208ec09b80c1003e00e40d1848d01260bd4187836b018a13bc2ef807705760a6400080978452063c04ac26709ce014c3e44001800201b417b80628127001432a82bb004e06ac09b82c102820594246849f00b206c40d3803101ce02f412c8c7718ea08cc0ee85310a46143414c80c1010a101c2ee86a1036606ac03e808784ce03b436c8c2f192a1ed414b87c880fb00140d38031035601b40e3401b8036031c1598217089101de111811080db107c0094059800a009c0d881a70062195415d80e7017a09640d58c770582059463a823303ba148c29884270c12030409b85dd081a14340e3403188be06540198b04804f001432a825b0bb617542e785d904960ba4108866f00b20066385878305d900562138118800b000c0d381ab03620014649825d02d2173c1298b11003214bc1d88653134215cc260817b03060a6463b814108260b9415a8077086605ac2bb85b707420c7c1948315002a04046018031148623fc48888c3126217cc6514019800a324c0b48019048a009a016c1410bb2173c18185230b5234e403785870106073415a807d010e0b2c12b4027800a324c00c80b104ba173c588824d000606ac0d882530bb2176c0b481b3034e00b4209843d00da009c17f82b902f6122a013c43d05721c64340817502f6060c04981fb0b1a009c04b8239039e0734377833505c219a2013c58d03f6040421e81cb013200240548077004e0d3c16d82dd144202540bc86c8812b068c28681d3012a03fc3e6409380520d541a58077004d01b62ec85cf0606148c00b85a900de34e41c981cd066d00b60758019800a097400181ab192606c412981690366069c08c8301005a00640a0806d02e6051c00a4061810601fc1e189fb1a7d006600181a7035606cc0d88005192609740b48253049a046401685cf1622108c20683010bb2176c0d18061003207ec2c680b70126025c15c8239002a05d40dc81cf05ba099405380a5057a1a542528ad308dd029e2c68435012b16344b787cb0e121b6c26880a7012902de03081cb06020ae40a3817b0306293c21080988033176400c8093012e1c6400a83ab0ad9018618085230a0e005c06784b6805b173c58883010bb201840168c77028201b403786f3016e1202016cb1106020f8c01681bf014a12dc09082bc80c3173c588840d060217640d1806118ee0504036806f0de610dc05bc141015f01fc313406f8bb2173c2e9406d84663292030cb11081a0c040d183e3005a06fc25b8436805b0f8c1808017003307d401640178a46141c63781cd045a116c15c80830596090c1994005802e001429786530ae60aac1548019098e02641cf85b680572a844ef8a1d0a762a42012ca6713be2a446b98a1c803314bc1dd805b07f618042da4005802e006400282a10d5e02ba002c01901c6034c00b8ab7000606c40d981ab034e068c01580bb087a040400281270b8e009414c82ab18ee0444241845d06a6023c4d9858d067e05145118bd6804b02ec0698ab704b206ac0d38061004a011a030c093038a09fa012c1f50049001600180cd002e006406980e3005602ec55b843d020201b415580b503560aa414c81b30346171c0048061000606cc0d58019002e02ec55b80e3087a0aac15480d30b8e00242b180f5000a0a6408080cd034602dc024845d0dae0e0430d400985c20d04042800905fe01bc1ba40b7815618343838c2f0e121b6c1f682130482206205ac1ab034e31dc2e38483011f014403f4049815618343838c2f0e120da436d804903d209840cb8a0a80db300c027c1cf04ee0ae2012c0250b9600b638c83cc805700640698017156e000c12c81b1034e181c05b82a9019200b4015850d024e171c0708301059a02e405a832e805700b400181a70362005c00c80d3016e0aa406481ab18ee0aac14c8607156e06cc0718259019a0014027806d09860c04166808507420d0404781ad005606241408227067e0ffa015c5170a3a34d401585670526)))) (q (q (ReplayFast.packedGroup 6 0x15e180840b00771a3c15c40318d4200960c782670026014c031841b03ca139445c401b800210ec0858005004a06ac215801b007500be15c868100f6076c4d94025800210ac13182450049006e06d805d005d003e18185230b51001600080db00ba187c0028249015a27d40268c6102d2008425f801700360a8456e8d190212013c0f8802500620d54099803900b2061c00782ff00ad016615082b88063197c678811e804b045c15c401b800a000402684bf0042042c29e80db00ba006c590802500620be43048523072a01461b7821a80630094241402984560792012c0050002013425f802102d2036c21c844d004a0d54018808f0512115431780510a8d009600280010492013422584bf0c3e036c0b48021089a177421c8025003631840d1801f021627d4056853d026a0a44146822f00520a6459080a30532177c590805d013a0ab4286803700920c6c2b585390326106c37840498aba0a5c02a890a806f00dc14b83d50add00de2788036804b006c59080050002013425f802101b60174012804905f218241818523072a015e1b7833680930094241403985c204c2012c01b000a000402684bf004227d405682490a66036c02e80fd07ea10e4180869f004a10fc1aa8a4f05c201e464d831d06c2015c33586a716ba2ff41a18bf680630924145828d03e20ae40c38477001d00b630687090db60da426883e503790096002800104920134225801f02d227d405680db026a0a44146822f004a00a617083d3026100960028249000227d4026801f089604d414682990872006c590810b18c2068c05680a3000200144fa80ad01b60924026801f0602112c09a828d053212fc30f8169004211342ee85df08721a7c29e810b019a31840d1805d004a009e28681dc804b01a4306833b0e121c1c52786db06d20c4c61782dd0656134403a401b800a05a40668c610346000402684bf0042042c4fa80ad0492187c29e80db00ba1034215811708760b0415c862b05320a94151801b0d3e182404e814705f2312c2868131009204440f182d50049006e29181dd0ab60f42002c005002f14bc329877f0aa2062a002c001000a324c068870b034e036c0118017000a1c2c0d38c930e4e000402e801b045a31dc02781dc80370004002870b002e006c0f78c9301a2017401380b50e31009e25f80830a9a0f3416882cb0cd20cc200dc001000a324c068870b034e036c0118001000a324c08b870b034e1c9c0f784bf05820ae43158c7705520f3200bc001000a324c068870b034e091c61e87270c3e036c02e8607085607ac3aa878701de05f40ed8c77019204242eb8081018635c2002c00101b6017400a80050b4e060406b855302a1005602e852f05d605aa002c00100ba001400a80fb000a0054000810b04ba173c58882630346146406d801d0042017420680170c561c6463b802d00360bba00bc40d000a0054000810b04ba173c58882630346146406d801d00ba00a41688017045a0774037801a802f00a416885cf1622068c25f8549002e0e6411a81dd0037143408a869d0036129456b826a80370b1405040178b9e12fc0168016802b09742e782630a32000406d801d0042154c180842b030e005415d8c77028204e405740158002036c00e84bf0c560adc00b8014800b000406d801d097e008402e80050356006c16182bb058231dc0a081170106199c08382d105960cc200dc005003606ac00080db003a18ac0658028803709640d5800101b6007425f801f0042187c2c28301089a10ac2ee80150c561c641608c770282023c62f40158356000406d801d097e008402e802907a60b2c00a8330800b000402e80050b32155c16481d4800b000402e801904b6173c2ed800101b6007425f861f00ba18ac17883d305a20b2c1aa8351000a120a00ac66903ea0f32002c5cf0856185400583308003001414280010a5e15cc1db84f48003001432a8001155e1464649826304ba05a40d381b10b9e005401882531622009c01c82110346195435080a5058a006c1fc403b8346103435080a5058a0fe201cc5d90b9e0c0c291850102360aea013c0010a32001413181b1192605a412e82110b9e2c4455781a70062005412980270d42068c32a801b058a068c0ef80a0804f17642e782850caa0c0c291850102fe1092000c0050422000455b8027036606ac0d381a3000a0a1432a823b007600e40fb806d05760a6415582a9013206fc239839b0c2601dc00d812701560fe201dc03106e100e600280c50002009c0d982850caa0164036803b00220aec15582a90132043401c406d800a009c0d3803080b3009c0d981ab000a000455b81a3081a109c05d86a1024e02ac0504001800a08440028027034e00c40d881b303560a1432a80e705760b040b280010aaa0a8c1a680c5021a004424e803987360212000c005004e069c01881b30002074c326865505760b040b28299039a06c407380c1017a007c0d5823b03460a1463b8141056a10cc110803906460bd418f83110d9603141b5850518fa05c405f85df00ee0aec14c80a5012e029415d8299173201640bc841f17f2057202cccad0ce100e60028655004e000415d82c102ca0ad41108285028210cc0d581a718ee00c40d981d30c9a0a640d880e7003e08ec0d1803900b231f405f85df0c12109c236835d00fa01dc15d829906ea) (q (ReplayFast.packedGroup 6 0x68c587801f06020f5c382847f081a108c31f805b0df208fc073825d001e0efc28686a1031e02342f385e300bd00160008649000a036c161801d097e008406f800b0b120d4437440058002192400181a7035600141c486f9001713846c180df18ee009a002c0050a1a000c0d3800109c2002c2fe800d077d001600181ab034e000401480050712138432486f9057618f463b801b07ed00160028003035600042708b0f0d41001600181ab000200a427085fd0bbe06cc0d18005002e2c3c0158101014100ae00181ab000206c401485cf04ba13840d981a7002e0a0c06a82e30bfa177c2e681a3031e360c31e8c77078618bc1f5840d011900a600181ab034e000432484e11b0631dc00583890df2037c013c58900370d44033400b8002000c2708d8301360ac40d581a718ee001400587ed00271044242400b80022c3c002800b087a0404001801309c2360c15881ab034e31dc0d881b3002e192430e801b0c7e1044333848500fe05e412982f50a4635d4198401b89c2063a005c0011b060ac400181ab034e138463b81b1000a1874141803305c612fc2ee82590926149424240058002360c15782c700060014005850d0026027418484b2800b00042708b0f000606ac00586a10006002c002401389c2003602d841101bd002e0d5800109c2360c0d38c7703620e2400f84bf01ba096431f8060800b000c0d981ab0002069c0d88005034617fc270861d001609741f8866f02ee000458780348017000c0d581b10002005c0d984e11b06068c2ec825302320c04206863f096e063c2be85e301190016211828302320372000c00106ee000402e8005001609240568c6102d200341508add154e013c014400d800214f4005810b1a42001414e80ad01b6013463081690d0e007c12482fb026a006c0108353019a068c02e801300d6009c006850d014a0744014828b053200ac06c802d07960b54088402b94822a0450e840f005500b6107856915861c7c36d86eb03fa133c3ff82dd09c500a60cd81dc804f017429783a5004900360068013000a002c14e8001015a036c0268c6102d21a1c00f824905f604d400d802106a6042c690853d00ba009c63081a3003e00840b482490c4601ac304833f03a200f4016840d00520cc406c83a10cd214e414c8064805b03340158047013e036408b82b90532044427381d6804f0034000800b0216001405680db053a013463081690d0e007c12482fb026a006c29e802100ba148429183cb0772177c0e88027081a086c1d0866900ca0a64014810f041d009e00680130002002c0858005015a036c14e804d18c205a4343801f04920bec09a801b0a7a03340d1802b1806045c15c82990086009c5378acf1465009e01386d90dc230bc3598ac307ca0b7c4ec4027960629e4455803f14790036009800100160014056829d0a7a0114000853d000a002c14e80ad0216318406d804d02d21a1c00f824905f604d400d8013001a25bc02e8025004e182c010860905f2033430687090e0e1b6c1b48c2f01da11e414b89171a6e2472013c60b050e0c4a009c00100160134124802100ba10e434f8027000210b402e800b087200940858005015a036c14e804d18c205a4343801f04920bec09a801b0346004c19f81d1005a0a6408882971156082c450402d800a002c14e8001015a10b402e8439004a14f406d804d18c205a4343801f04920bec09a801b0026042c19f81d10856011c010869f06020a2c03281e10cd2077404282dd08a2015414b88ab1a022282012c52f02d5006e1a482e1007219cc0924013800214f4002800b053a02b4216805d021610e4215804d060225bc00982ad0042092434f81dd006e33e4024401382d2033463081a3005a183416e87090e1e0cc41898663074219a42d18065053203a409f8167052e245a005c001001630f43938ab70d42004c000800b1926034438581a3000a1c9c1238c3d035e14f402e800d024e006c29789a10ae6110c0ee811704e602e200dc0ab031e011404640138002002c64980d10e16091c02e8607085607ac3aa872f056e073c15f80b88017004c0d580310015004e0128001002a0014085805d0036067429e8b21002600ec005c0250002036c00e802100160d4c02e801b033a007c0ea8191005d00ee0028001004a0054085805d0036067429e8b210062004e0d186a1014a25bc1fc818f12de0294133801300a6018c20d81e51192168445c40318002036c00e8301004a017400d800b00420d4c131825b0b9e102c247803a804b000406d801d00ba006c0ce800b06da042c00a80050a7a148c02c80508017000400a801b164214f4085805d033a001402b81a30356110435080a512de0fe4012800b0532063c13380530afa0c6c0f24025814a0b1402283f88017000400a810b000a015c0d580db003a068c29e805d00360674590830100b200c408e800b076a0cc428682dd0d4225bc01283f880630004002801501b6007402c830100ba00c41da878105c219a404e4031819a000400a800501b6007402c858d0602042c02b81ab004207ec29e805d00360674590850d039e0ae411c8187022611842848a4f05ba00c40384059860212ec0d440578036000406d801d00420054002805d04b60164247800101b6007400d825b0b9e176c1318057090501662ec85cf0606148c00781a1066d) (ReplayFast.packedGroup 4 0xcdc27c81dc8023004410d8335098e003e1c78666800f002c0008d830c92000c0d58005034e07dc11281b1161e187400f800f08261be421e80df06fe0bfc1c8808505c20b3c1d5803d038209640a780130322001c29781b6800f000432486f9000606ac5878413087a02140e08101016200140d381f7044a06cc30e85630c6211740a18017180602944bf80070ff6290c04884df1245005e21e8101034614340e980ff00360e0c0c28d7f0c2d004e29182f30a01003e00580011b060ac41578649000606ac00281a703ee0894587800d001e10f400982e106820cc416882ff06ea055c1604013800606c400f800f01ce09742ec800b01620004587843d0c9206ac00281a703ee08940068d830366068c20882c107ee004c297814d0115004e324843d003e039c07f810100260efc286801700371fdc40687e9102e207c3ed87011051005e0c283f88027148c181821b0a020e4c333400f8002000c32481ab000a069c0fb8225001a002c6c182b105c6003c2928012801f0b8c00f80011b060ac415781b1036606ac0d386490c3a096414782d31896009401c85630c620fa404283c10581002e0008649000606ac00281a703ee08940d881b3161e002c01184a104a60f64683844118f9002e0008d830c92000c0d58005034e07dc11281b10366))) (q (ReplayFast.packedGroup 3 0x2ca004c007000217fc2fe864900062c3c00584130df210f400882bb001e0abc1588008802314bc2b981b707ed003e00080070016173c12e8649000606ac00281b30c3a158c318814b0581002e00f8001000e17fc2e7825d0bfa177c2e68649000606ac00281a703ee08940d881b3161e003411d80e7004a0b8c005804b00220ce400783348023068c286841106b6199c350818f011a00440e185d100a60a5420a88c88023055420c400b801a0efc20681a30a1a0222003c0010c92000c0d58005034e07dc11281b103662c3c30e8d83055e0ac4005800700460a0c2508253087a003412e866f018231f429180110682) (q (ReplayFast.packedGroup 2 0x138400a80db003a1924161805d000a00240d58073000e0b8406f8391068a0dd2003c05d0a7a000432482c3021600240d5861d000e11f406f40098002192400c40078ac611aa001c005000219245878003034e06ac0d981b103ee089400385fd00120a0c250800d077e17f400680250bfe04042ef81a30a1a) (ReplayFast.packedGroup 0 0x43248467000203e4000864900060174002818104e20102002c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21448 : (runProg 6 (evenMask 217) (s21448,get4 s21448 0) p21448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h88 h90 h96 h100 h111
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u96 (R u90 (R u84 Z1431 84) 90) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s21448 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z5773,Z1077,Z1077⟩,⟨(R u111 Z2220 111),(R (R Z7762 u28 28) u92 92),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z314 7),Z5023,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1455 30),Z5852,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u111 Z2446 111),Z3471⟩,⟨⟨Z550,Z5288,Z550,Z550⟩,⟨(R u100 Z1793 100),Z6472,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2660,Z3835⟩,⟨⟨(R u96 Z796 96),Z5540,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u7 Z1981 7),(R (R Z7256 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2860,Z4654⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4897,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z5793,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,Z7848,Z2261,Z2261⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z339 7),Z5045,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1580 96),Z5871,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2495,Z3645⟩,⟨⟨(R Z598 u92 92),Z5304,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1858 100),Z6684,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u84 Z2701 84),Z3883⟩,⟨⟨Z859,Z5577,Z859,Z859⟩,⟨Z2030,(R Z7439 u88 88),Z2030,Z2030⟩,Z2897,Z4730⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4935,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5816,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2313,Z3259⟩,⟨⟨(R u65 Z422 65),Z5219,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z6084,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,(R u121 Z2551 121),Z3733⟩,⟨⟨Z680,Z5469,Z680,Z680⟩,⟨Z1894,Z6874,Z1894,Z1894⟩,Z2755,Z4102⟩,⟨⟨(R u84 Z945 84),Z5730,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2086 57),Z7619,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2940 57),Z4778⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4976,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5834,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u126 Z2388 126),Z3328⟩,⟨⟨(R u90 Z483 90),Z5265,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u100 Z1739 100),Z6328,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2623,Z3782⟩,⟨⟨(R u71 Z733 71),Z5492,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,(R (R Z7000 u28 28) u92 92),Z1928,Z1928⟩,(R u126 Z2818 126),Z4530⟩,⟨⟨Z1023,Z5754,Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7728 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3019 57),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z5777,Z1082,Z1082⟩,⟨(R u111 Z2233 111),Z7806,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3069⟩,⟨⟨(R u71 Z321 71),Z5028,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1487,Z5858,Z1487,Z1487⟩,(R u111 Z2451 111),Z3505⟩,⟨⟨Z561,Z5292,Z561,Z561⟩,⟨(R u100 Z1799 100),(R (R (R Z6496 u28 28) u88 88) u92 92),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2664,Z3859⟩,⟨⟨(R u96 Z803 96),Z5548,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1993 7),Z7276,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2865,Z4670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4901,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5799,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2276 100),(R u126 Z3198 126)⟩,⟨⟨(R u7 Z343 7),Z5051,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1584 96),Z5980,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z2509 57),Z3663⟩,⟨⟨Z628,Z5308,Z628,Z628⟩,⟨(R u100 Z1862 100),(R (R Z6754 u28 28) u92 92),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u100 (R u84 Z2708 84) 100),Z4006⟩,⟨⟨(R u84 Z894 84),Z5581,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z2057 100),(R (R Z7451 u28 28) u92 92),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R Z2903 u64 64),Z4742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5821,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R (R Z2320 u46 46) u61 61),(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u65 Z431 65),Z5228,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z6208,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2581 u54 54) u58 58),Z3739⟩,⟨⟨Z689,Z5476,Z689,Z689⟩,⟨Z1902,Z6909,Z1902,Z1902⟩,Z2767,Z4214⟩,⟨⟨(R u84 Z952 84),Z5738,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2099 57),(R (R Z7647 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2954 121),Z4783⟩⟩,⟨⟨⟨Z267,Z5006,Z267,Z267⟩,⟨(R Z1363 u28 28),Z5838,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2394 126),Z3341⟩,⟨⟨Z503,Z5270,Z503,Z503⟩,⟨(R u100 Z1749 100),Z6376,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2631,Z3801⟩,⟨⟨(R u71 Z742 71),Z5498,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1954,Z7033,Z1954,Z1954⟩,Z2827,Z4566⟩,⟨⟨Z1049,Z5758,Z1049,Z1049⟩,⟨Z2175,(R (R Z7743 u28 28) u92 92),Z2175,Z2175⟩,(R u57 Z3029 57),Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5781,Z1108,Z1108⟩,⟨Z2245,Z7822,Z2245,Z2245⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z329 71),Z5037,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1498 u94 94),Z5862,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3545⟩,⟨⟨(R Z571 u28 28),Z5296,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u100 Z1848 100),(R (R Z6556 u28 28) u92 92),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2668,Z3863⟩,⟨⟨(R u1 Z817 1),Z5563,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7288,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z2874,Z4686⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4923,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),Z5804,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2282 100),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u71 Z364 71),Z5056,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1589 96),Z6008,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u121 Z2535 121),Z3707⟩,⟨⟨Z641,Z5312,Z641,Z641⟩,⟨(R u100 Z1866 100),Z6825,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u100 (R u84 Z2712 84) 100),Z4026⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z5585,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u100 Z2068 100),(R (R Z7502 u28 28) u92 92),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2916,Z4748⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4963,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),Z5825,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u111 Z2334 111),(R u126 Z3304 126)⟩,⟨⟨(R u90 Z469 90),Z5232,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u65 Z1698 65),Z6248,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2586 u54 54) u58 58),Z3760⟩,⟨⟨(R Z701 u94 94),Z5482,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1909,(R (R Z6936 u28 28) u92 92),Z1909,Z1909⟩,(R u126 Z2800 126),Z4242⟩,⟨⟨(R u84 Z1006 84),Z5743,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2117 121),Z7659,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2958 121),Z4817⟩⟩,⟨⟨⟨Z293,Z5014,Z293,Z293⟩,⟨Z1384,Z5842,Z1384,Z1384⟩,(R u111 Z2430 111),Z3359⟩,⟨⟨Z535,Z5274,Z535,Z535⟩,⟨(R u100 Z1754 100),(R (R Z6412 u28 28) u92 92),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2637,Z3818⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5503,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1965,(R (R Z7192 u28 28) u92 92),Z1965,Z1965⟩,Z2837,Z4578⟩,⟨⟨Z1064,Z5764,Z1064,Z1064⟩,⟨(R Z2187 u122 122),(R (R Z7752 u28 28) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3033 57),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5786,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2252,Z7839,Z2252,Z2252⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5041,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1553,Z5867,Z1553,Z1553⟩,(R (R Z2480 u46 46) u64 64),Z3579⟩,⟨⟨Z590,Z5300,Z590,Z590⟩,⟨(R u100 Z1854 100),Z6632,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u100 Z2695 100),Z3875⟩,⟨⟨(R u65 Z845 65),Z5572,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R (R Z7360 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2878,Z4711⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u88 88),Z5810,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2287,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z386 u88 88),Z5215,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z6052,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,(R u121 Z2544 121),Z3713⟩,⟨⟨(R Z651 u69 69),Z5430,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1870 100),(R (R Z6847 u28 28) u92 92),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R Z2741 u54 54) u61 61),Z4046⟩,⟨⟨Z917,Z5718,Z917,Z917⟩,⟨(R u100 Z2074 100),(R (R Z7592 u28 28) u92 92),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z2928 u88 88),Z4773⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4972,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u90 Z1322 90),Z5829,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u126 Z2380 126),Z3318⟩,⟨⟨Z479,Z5259,Z479,Z479⟩,⟨(R u65 Z1704 65),Z6272,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2612 u122 122),Z3775⟩,⟨⟨Z705,Z5487,Z705,Z705⟩,⟨(R Z1920 u69 69),(R (R Z6995 u28 28) u92 92),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 Z2809 126),Z4362⟩,⟨⟨(R (R u84 Z1019 84) u88 88),Z5748,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u121 Z2125 121),(R (R (R Z7692 u28 28) u88 88) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121),Z4856⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5018,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1389 u92 92),Z5848,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u111 Z2439 111),Z3385⟩,⟨⟨Z544,Z5279,Z544,Z544⟩,⟨(R Z1787 u36 36),Z6436,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2655,Z3828⟩,⟨⟨(R Z779 u32 32),Z5507,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1974,(R (R Z7250 u28 28) u92 92),Z1974,Z1974⟩,Z2856,Z4622⟩,⟨⟨(R Z1073 u69 69),Z5769,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2210 u47 47),(R (R Z7757 u28 28) u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3047 121),Z4875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1078 30),Z5774,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u111 Z2221 111),(R (R Z7764 u28 28) u92 92),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z317 7),Z5025,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1464,Z5854,Z1464,Z1464⟩,(R u111 Z2448 111),Z3498⟩,⟨⟨Z551,Z5289,Z551,Z551⟩,⟨(R u100 Z1794 100),Z6476,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2661,Z3840⟩,⟨⟨(R u96 Z798 96),Z5542,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u7 Z1984 7),Z7266,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2862,Z4658⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1141 7),Z5794,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2270 100),Z7851,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z340 7),Z5046,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1581 96),Z5872,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2500,Z3649⟩,⟨⟨Z599,Z5305,Z599,Z599⟩,⟨(R u100 Z1859 100),Z6696,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u100 (R u84 Z2702 84) 100),Z3884⟩,⟨⟨Z864,Z5578,Z864,Z864⟩,⟨Z2044,(R Z7443 u88 88),Z2044,Z2044⟩,(R (R Z2899 u54 54) u64 64),Z4734⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z5817,Z1235,Z1235⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),(R u126 Z3291 126)⟩,⟨⟨(R u65 Z424 65),Z5220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,Z6188,Z1659,Z1659⟩,Z2556,Z3735⟩,⟨⟨Z682,Z5470,Z682,Z682⟩,⟨Z1895,Z6879,Z1895,Z1895⟩,Z2761,Z4110⟩,⟨⟨(R u84 Z947 84),Z5731,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2089 57),Z7621,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57),Z4780⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4977,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z5835,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,(R u126 Z2390 126),Z3335⟩,⟨⟨(R u90 Z485 90),Z5266,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u100 Z1740 100),Z6344,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2625,Z3784⟩,⟨⟨(R u71 Z736 71),Z5494,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1931,Z7014,Z1931,Z1931⟩,Z2821,Z4534⟩,⟨⟨Z1032,Z5755,Z1032,Z1032⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7729 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3020 57),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1087 30),Z5778,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2239,Z7817,Z2239,Z2239⟩,Z3071⟩,⟨⟨(R u71 Z322 71),Z5029,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1495 u94 94),Z5859,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u111 Z2452 111),Z3506⟩,⟨⟨Z564,Z5293,Z564,Z564⟩,⟨Z1805,(R (R Z6544 u28 28) u92 92),Z1805,Z1805⟩,Z2665,Z3860⟩,⟨⟨(R u96 Z804 96),Z5553,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1996 7),Z7278,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2868,Z4674⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4902,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z5800,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 Z2277 100),(R u126 Z3201 126)⟩,⟨⟨(R u7 Z344 7),Z5052,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1585 96),Z5984,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u57 Z2512 57),Z3672⟩,⟨⟨Z629,Z5309,Z629,Z629⟩,⟨(R u100 Z1863 100),Z6762,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u100 Z2709 100),Z4010⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z5582,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u100 Z2061 100),Z7466,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2904 u54 54) u64 64),Z4744⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5822,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2321 u47 47) u61 61),(R u126 Z3301 126)⟩,⟨⟨Z436,Z5229,Z436,Z436⟩,⟨(R u65 Z1692 65),Z6212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2582 u54 54) u58 58),Z3756⟩,⟨⟨Z691,Z5478,Z691,Z691⟩,⟨Z1903,Z6911,Z1903,Z1903⟩,Z2769,Z4218⟩,⟨⟨Z969,Z5740,Z969,Z969⟩,⟨(R u57 Z2100 57),(R (R Z7648 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2955 121),Z4803⟩⟩,⟨⟨⟨Z268,Z5008,Z268,Z268⟩,⟨(R Z1364 u28 28),Z5839,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2396,Z3351⟩,⟨⟨Z523,Z5271,Z523,Z523⟩,⟨(R u100 Z1751 100),Z6384,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2632,Z3803⟩,⟨⟨(R u71 Z745 71),Z5500,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1956,Z7036,Z1956,Z1956⟩,Z2830,Z4570⟩,⟨⟨Z1056,Z5759,Z1056,Z1056⟩,⟨(R Z2183 u122 122),(R (R Z7744 u28 28) u92 92),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3030 57),Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5782,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2246,Z7829,Z2246,Z2246⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z5038,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5863,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3546⟩,⟨⟨Z573,Z5297,Z573,Z573⟩,⟨(R u100 Z1850 100),(R (R Z6568 u28 28) u92 92),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2671,Z3864⟩,⟨⟨(R u1 Z823 1),Z5566,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),Z7328,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2875,Z4690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),Z5805,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2283 100),Z3211⟩,⟨⟨(R u71 Z365 71),Z5208,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1592,Z6012,Z1592,Z1592⟩,(R u121 Z2538 121),Z3708⟩,⟨⟨(R Z646 u69 69),Z5425,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1867 100),(R (R Z6843 u28 28) u92 92),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2719,Z4030⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z5586,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u100 Z2069 100),(R (R (R Z7512 u28 28) u88 88) u92 92),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2921,Z4749⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4965,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u121 Z1277 121),Z5826,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u111 Z2336 111),(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u90 Z472 90),Z5233,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1700 65),(R Z6252 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2607 u122 122),Z3761⟩,⟨⟨(R Z702 u94 94),Z5484,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1911,(R (R Z6972 u28 28) u92 92),Z1911,Z1911⟩,(R u126 Z2803 126),Z4246⟩,⟨⟨(R u84 Z1012 84),Z5744,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2119 121),Z7665,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2959 121),Z4820⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5015,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1385,Z5844,Z1385,Z1385⟩,(R u111 Z2432 111),Z3373⟩,⟨⟨Z540,Z5275,Z540,Z540⟩,⟨Z1756,Z6424,Z1756,Z1756⟩,Z2645,Z3825⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5504,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1971,Z7213,Z1971,Z1971⟩,Z2848,Z4586⟩,⟨⟨Z1067,Z5765,Z1067,Z1067⟩,⟨(R Z2188 u122 122),(R (R Z7753 u28 28) u92 92),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3034 57),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4894,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z5787,Z1129,Z1129⟩,⟨Z2254,Z7842,Z2254,Z2254⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,Z5868,Z1566,Z1566⟩,(R u111 Z2484 111),Z3613⟩,⟨⟨(R Z593 u92 92),Z5301,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1855 100),Z6636,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u84 Z2696 84),Z3880⟩,⟨⟨(R u65 Z849 65),Z5573,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7375,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z2884,Z4715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4932,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5811,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u100 Z2288 100),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5216,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z6056,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,(R u121 Z2547 121),Z3716⟩,⟨⟨Z652,Z5461,Z652,Z652⟩,⟨Z1871,Z6861,Z1871,Z1871⟩,(R (R Z2744 u54 54) u61 61),Z4082⟩,⟨⟨Z932,Z5721,Z932,Z932⟩,⟨(R u100 Z2075 100),(R (R Z7593 u28 28) u92 92),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2929 u88 88),Z4774⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4973,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z5830,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,(R u126 Z2382 126),Z3319⟩,⟨⟨(R u90 Z480 90),Z5262,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1706,Z6276,Z1706,Z1706⟩,Z2613,Z3776⟩,⟨⟨(R u7 Z707 7),Z5488,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1921 u69 69),(R (R Z6996 u28 28) u92 92),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u126 Z2812 126),Z4398⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5750,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u121 Z2126 121),(R (R (R Z7693 u28 28) u88 88) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121),Z4857⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5019,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1390 u92 92),Z5849,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u111 Z2440 111),Z3388⟩,⟨⟨Z545,Z5281,Z545,Z545⟩,⟨(R Z1788 u36 36),Z6444,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2657,Z3829⟩,⟨⟨(R u96 Z787 96),Z5535,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1975,(R (R Z7252 u28 28) u92 92),Z1975,Z1975⟩,Z2857,Z4638⟩,⟨⟨(R Z1074 u69 69),Z5770,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2212 u47 47),(R (R Z7758 u28 28) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z3048 121),Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,Z5775,Z1079,Z1079⟩,⟨(R u111 Z2222 111),(R (R Z7765 u28 28) u92 92),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z319 71),Z5026,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1484,Z5856,Z1484,Z1484⟩,(R u111 Z2449 111),Z3500⟩,⟨⟨Z553,Z5290,Z553,Z553⟩,⟨(R u100 Z1796 100),Z6480,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2662,Z3854⟩,⟨⟨(R u96 Z800 96),Z5544,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u7 Z1987 7),Z7267,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2863,Z4662⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4899,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z5795,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2272,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z341 7),Z5048,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1582 96),Z5956,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2506,Z3651⟩,⟨⟨Z609,Z5306,Z609,Z609⟩,⟨(R u100 Z1860 100),Z6727,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u84 Z2705 84),Z3885⟩,⟨⟨(R u84 Z891 84),Z5579,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2050,(R (R Z7448 u28 28) u92 92),Z2050,Z2050⟩,(R (R Z2900 u54 54) u64 64),Z4737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),Z5819,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),(R u126 Z3292 126)⟩,⟨⟨(R u65 Z427 65),Z5225,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R Z6192 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2560,Z3737⟩,⟨⟨Z683,Z5471,Z683,Z683⟩,⟨Z1898,Z6880,Z1898,Z1898⟩,Z2764,Z4197⟩,⟨⟨(R u84 Z948 84),Z5736,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2095 57),Z7622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57),Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4978,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5836,Z1341,Z1341⟩,(R u126 Z2391 126),Z3337⟩,⟨⟨(R u90 Z486 90),Z5267,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u100 Z1741 100),Z6352,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2626,Z3787⟩,⟨⟨(R u71 Z739 71),Z5496,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1937,Z7023,Z1937,Z1937⟩,Z2825,Z4554⟩,⟨⟨Z1046,Z5756,Z1046,Z1046⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7737 u28 28) u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3021 57),Z4864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4887,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5779,Z1088,Z1088⟩,⟨Z2242,Z7819,Z2242,Z2242⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),Z5033,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1496 u94 94),Z5860,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u111 Z2453 111),Z3517⟩,⟨⟨(R Z569 u28 28),Z5294,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1817,(R (R Z6548 u28 28) u92 92),Z1817,Z1817⟩,Z2666,Z3861⟩,⟨⟨Z806,Z5556,Z806,Z806⟩,⟨(R u71 Z2007 71),Z7279,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2872,Z4682⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4903,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z5802,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2278,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z361 71),Z5054,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1586 96),(R (R Z5992 u28 28) u92 92),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u57 Z2518 57),Z3674⟩,⟨⟨Z631,Z5310,Z631,Z631⟩,⟨(R u100 Z1864 100),(R (R Z6783 u28 28) u92 92),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u84 Z2710 84),Z4014⟩,⟨⟨(R u84 Z902 84),Z5583,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z2062 100),Z7482,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2910,Z4745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5823,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u111 Z2325 111),(R u126 Z3302 126)⟩,⟨⟨Z440,Z5230,Z440,Z440⟩,⟨(R u65 Z1694 65),Z6216,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2584 u58 58),Z3758⟩,⟨⟨Z696,Z5479,Z696,Z696⟩,⟨Z1905,Z6912,Z1905,Z1905⟩,Z2770,Z4230⟩,⟨⟨(R u84 Z999 84),Z5741,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2112 121),(R (R Z7650 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2956 121),Z4811⟩⟩,⟨⟨⟨Z269,Z5009,Z269,Z269⟩,⟨(R Z1365 u28 28),Z5840,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u111 Z2428 111),Z3352⟩,⟨⟨Z526,Z5272,Z526,Z526⟩,⟨(R u100 Z1752 100),Z6388,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2634,Z3805⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5501,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1957,(R (R Z7043 u28 28) u92 92),Z1957,Z1957⟩,Z2831,Z4573⟩,⟨⟨Z1058,Z5760,Z1058,Z1058⟩,⟨(R Z2185 u122 122),(R (R Z7747 u28 28) u92 92),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3031 57),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5784,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2248,Z7832,Z2248,Z2248⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z331 71),Z5039,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5864,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3547⟩,⟨⟨Z583,Z5298,Z583,Z583⟩,⟨(R u100 Z1851 100),Z6616,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2677,Z3866⟩,⟨⟨(R u65 Z840 65),Z5568,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),Z7339,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2876,Z4702⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4928,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z5808,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 Z2285 100),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),Z5211,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1605,Z6024,Z1605,Z1605⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R Z647 u69 69),Z5426,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z1868 100),(R (R Z6844 u28 28) u92 92),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2735,Z4038⟩,⟨⟨(R u84 Z906 84),Z5711,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2070,(R (R Z7527 u28 28) u92 92),Z2070,Z2070⟩,(R Z2926 u88 88),Z4750⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4969,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u121 Z1279 121),Z5827,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2346,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u90 Z476 90),Z5234,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1701 65),(R (R Z6256 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2608 u122 122),Z3762⟩,⟨⟨(R Z703 u94 94),Z5485,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1914,(R Z6987 u88 88),Z1914,Z1914⟩,(R u126 Z2806 126),Z4342⟩,⟨⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5745,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u121 Z2121 121),Z7674,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2960 121),Z4823⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5016,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1387,Z5845,Z1387,Z1387⟩,(R u111 Z2435 111),Z3382⟩,⟨⟨Z541,Z5276,Z541,Z541⟩,⟨Z1763,Z6428,Z1763,Z1763⟩,Z2646,Z3826⟩,⟨⟨Z758,Z5505,Z758,Z758⟩,⟨Z1972,(R (R Z7217 u28 28) u92 92),Z1972,Z1972⟩,Z2852,Z4594⟩,⟨⟨(R Z1070 u69 69),Z5766,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2189,(R (R Z7754 u28 28) u92 92),Z2189,Z2189⟩,(R u121 Z3045 121),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5788,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,Z7844,Z2255,Z2255⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u7 Z337 7),Z5043,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1571,Z5869,Z1571,Z1571⟩,(R u111 Z2487 111),Z3642⟩,⟨⟨(R Z596 u92 92),Z5302,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1856 100),Z6648,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u100 Z2698 100),Z3881⟩,⟨⟨(R u65 Z854 65),Z5574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),Z7384,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2885,Z4722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4933,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5812,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,Z2291,Z3255⟩,⟨⟨(R u65 Z418 65),Z5217,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R Z6064 u28 28) u92 92),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R u121 Z2548 121),Z3719⟩,⟨⟨Z654,Z5467,Z654,Z654⟩,⟨Z1879,Z6865,Z1879,Z1879⟩,Z2751,Z4086⟩,⟨⟨(R Z940 u20 20),Z5723,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2080,(R (R Z7595 u28 28) u92 92),Z2080,Z2080⟩,(R Z2930 u88 88),Z4775⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4974,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z5832,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,(R u126 Z2384 126),Z3322⟩,⟨⟨Z481,Z5263,Z481,Z481⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,Z2619,Z3778⟩,⟨⟨(R u7 Z713 7),Z5490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1923 u69 69),(R (R Z6997 u28 28) u92 92),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2813 126),Z4402⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5751,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u121 Z2128 121),(R (R (R Z7696 u28 28) u88 88) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u121 Z2964 121) u122 122),Z4859⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5020,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1391 u92 92),Z5850,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u111 Z2441 111),Z3390⟩,⟨⟨Z546,Z5282,Z546,Z546⟩,⟨(R Z1790 u36 36),(R (R Z6456 u28 28) u92 92),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2658,Z3830⟩,⟨⟨(R u96 Z790 96),Z5536,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1976,(R (R Z7253 u28 28) u92 92),Z1976,Z1976⟩,Z2858,Z4642⟩,⟨⟨(R Z1075 u69 69),Z5771,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2213,(R (R Z7759 u28 28) u92 92),Z2213,Z2213⟩,(R u121 Z3055 121),Z4879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1081 30),Z5776,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u111 Z2232 111),(R (R Z7768 u28 28) u92 92),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z320 71),Z5027,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1485,Z5857,Z1485,Z1485⟩,(R u111 Z2450 111),Z3501⟩,⟨⟨Z555,Z5291,Z555,Z555⟩,⟨(R u100 Z1797 100),Z6488,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2663,Z3858⟩,⟨⟨(R u96 Z801 96),Z5545,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u7 Z1990 7),Z7273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2864,Z4666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4900,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5796,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2273 100),(R u126 Z3197 126)⟩,⟨⟨(R u7 Z342 7),Z5049,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1583 96),Z5972,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2507,Z3661⟩,⟨⟨Z615,Z5307,Z615,Z615⟩,⟨(R u100 Z1861 100),(R (R Z6738 u28 28) u92 92),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u84 Z2707 84),Z3947⟩,⟨⟨(R u90 (R u84 Z892 84) 90),Z5580,(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R Z2052 u36 36),(R (R Z7449 u28 28) u92 92),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2902 u54 54) u64 64),Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5820,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),(R u126 Z3293 126)⟩,⟨⟨(R u65 Z430 65),Z5226,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1672 1),(R (R Z6196 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2576,Z3738⟩,⟨⟨Z685,Z5472,Z685,Z685⟩,⟨Z1900,(R (R Z6907 u28 28) u92 92),Z1900,Z1900⟩,Z2766,Z4210⟩,⟨⟨(R u84 Z950 84),Z5737,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z2097 57),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4782⟩⟩,⟨⟨⟨Z247,Z5005,Z247,Z247⟩,⟨Z1358,Z5837,Z1358,Z1358⟩,(R u126 Z2393 126),Z3339⟩,⟨⟨Z488,Z5268,Z488,Z488⟩,⟨Z1743,(R (R Z6364 u28 28) u92 92),Z1743,Z1743⟩,Z2629,Z3789⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5497,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7032,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2826,Z4562⟩,⟨⟨Z1047,Z5757,Z1047,Z1047⟩,⟨Z2166,(R (R Z7742 u28 28) u92 92),Z2166,Z2166⟩,(R u57 Z3022 57),Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4888,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1090 30),Z5780,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2243,Z7821,Z2243,Z2243⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),Z5036,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1497 u94 94),Z5861,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2454,Z3519⟩,⟨⟨(R Z570 u28 28),Z5295,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u100 Z1847 100),(R (R Z6552 u28 28) u92 92),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2667,Z3862⟩,⟨⟨(R u1 Z814 1),Z5558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),Z7285,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2873,Z4683⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4922,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z5803,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 Z2279 100),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z362 71),Z5055,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1588 96),Z6004,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u57 Z2524 57),Z3691⟩,⟨⟨Z635,Z5311,Z635,Z635⟩,⟨(R u100 Z1865 100),(R (R Z6819 u28 28) u92 92),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u100 (R u84 Z2711 84) 100),Z4022⟩,⟨⟨(R u84 Z903 84),Z5584,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z2067 100),Z7484,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2912,Z4747⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),Z5824,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u111 Z2332 111),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z453,Z5231,Z453,Z453⟩,⟨(R u65 Z1695 65),Z6244,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2585 u54 54) u58 58),Z3759⟩,⟨⟨(R Z699 u94 94),Z5480,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1908,Z6928,Z1908,Z1908⟩,Z2771,Z4234⟩,⟨⟨(R u84 Z1000 84),Z5742,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2115 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2957 121),Z4816⟩⟩,⟨⟨⟨Z288,Z5012,Z288,Z288⟩,⟨Z1379,Z5841,Z1379,Z1379⟩,(R u111 Z2429 111),Z3353⟩,⟨⟨Z529,Z5273,Z529,Z529⟩,⟨(R u100 Z1753 100),Z6404,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2635,Z3806⟩,⟨⟨(R u71 Z748 71),Z5502,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1963,(R (R Z7133 u28 28) u92 92),Z1963,Z1963⟩,Z2836,Z4575⟩,⟨⟨Z1060,Z5762,Z1060,Z1060⟩,⟨(R Z2186 u122 122),(R (R Z7750 u28 28) u92 92),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3032 57),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5785,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2249,Z7833,Z2249,Z2249⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R u71 Z332 71),Z5040,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5866,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2479 u47 47) u64 64),Z3572⟩,⟨⟨Z585,Z5299,Z585,Z585⟩,⟨(R u100 Z1853 100),Z6624,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2693,Z3868⟩,⟨⟨(R u65 Z843 65),Z5569,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z7349 u88 88),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z2877,Z4706⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4930,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z5809,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2286 100),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),Z5213,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1642 96),Z6044,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨(R Z649 u69 69),Z5428,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u100 Z1869 100),(R (R Z6846 u28 28) u92 92),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z2740 u54 54) u61 61),Z4042⟩,⟨⟨(R u90 Z910 90),Z5715,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z2073 100),(R (R Z7529 u28 28) u92 92),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2927 u88 88),Z4770⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4970,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u121 Z1280 121),Z5828,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2377 126),Z3317⟩,⟨⟨(R u90 Z478 90),Z5258,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u65 Z1703 65),Z6268,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2610 u122 122),Z3763⟩,⟨⟨(R Z704 u94 94),Z5486,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1919 u69 69),(R (R Z6993 u28 28) u92 92),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2807 126),Z4350⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z5747,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R u121 Z2123 121),Z7684,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121),Z4855⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5017,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1388 u92 92),Z5846,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u111 Z2438 111),Z3384⟩,⟨⟨Z543,Z5278,Z543,Z543⟩,⟨Z1779,Z6432,Z1779,Z1779⟩,Z2652,Z3827⟩,⟨⟨Z771,Z5506,Z771,Z771⟩,⟨Z1973,(R Z7241 u88 88),Z1973,Z1973⟩,Z2855,Z4598⟩,⟨⟨(R Z1072 u69 69),Z5768,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2198,(R (R Z7755 u28 28) u92 92),Z2198,Z2198⟩,(R u121 Z3046 121),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4896,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z5792,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,Z7845,Z2258,Z2258⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z338 7),Z5044,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1572,Z5870,Z1572,Z1572⟩,(R u111 Z2489 111),Z3644⟩,⟨⟨(R Z597 u92 92),Z5303,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1857 100),Z6656,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u84 Z2699 84),Z3882⟩,⟨⟨(R u65 Z856 65),Z5575,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7393,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z2888,Z4726⟩⟩,⟨⟨⟨Z88,Z4934,Z88,Z88⟩,⟨(R Z1205 u20 20),Z5814,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,(R u111 Z3257 111)⟩,⟨⟨(R u65 Z421 65),Z5218,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z6076,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,(R u121 Z2550 121),Z3722⟩,⟨⟨Z679,Z5468,Z679,Z679⟩,⟨Z1893,Z6870,Z1893,Z1893⟩,Z2752,Z4098⟩,⟨⟨(R Z942 u20 20),Z5729,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2083,Z7612,Z2083,Z2083⟩,(R u57 Z2939 57),Z4777⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4975,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5833,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,(R u126 Z2386 126),Z3326⟩,⟨⟨(R u90 Z482 90),Z5264,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1729,Z6304,Z1729,Z1729⟩,Z2620,Z3780⟩,⟨⟨(R u7 Z716 7),Z5491,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R (R Z6999 u28 28) u92 92),Z1925,Z1925⟩,(R u126 Z2816 126),Z4414⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z5752,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7723 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3018,Z4861⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5022,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1392 u92 92),Z5851,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u111 Z2444 111),Z3437⟩,⟨⟨Z548,Z5283,Z548,Z548⟩,⟨(R u100 Z1792 100),Z6468,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2659,Z3833⟩,⟨⟨(R u96 Z794 96),Z5539,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1977,(R (R Z7255 u28 28) u92 92),Z1977,Z1977⟩,Z2859,Z4650⟩,⟨⟨Z1076,Z5772,Z1076,Z1076⟩,⟨(R Z2214 u47 47),(R (R Z7761 u28 28) u92 92),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u121 Z3056 121),Z4880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21448 ok21448)
