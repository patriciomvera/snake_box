import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s27468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14227767320) (lf 90117) (lf 90117)) (node (lf 11342749833) (lf 8855355989767643299894) (lf 11342749833) (lf 11342749833)) (node (lf 14698602707) (lf 5903651732698609958920) (lf 14698602707) (lf 14698602707)) (node (lf 14093884496544902398014) (lf 7010555475006696325162) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 81000834017446539126980612) (lf 8412526031313100505116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 122060489179290) (lf 6493920523659648335884) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 18143619768341) (lf 119858042454056) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325179) (lf 1144037459110920264) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 7969849205141493235732) (lf 15369789605) (lf 15369789605)) (lf 3359067)) (node (node (lf 12013838499) (lf 8634103141776224976940) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 9371999954911015813216) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735787) (lf 7453223284083444187168) (lf 140203907735787) (lf 140203907735787)) (lf 15033171979))) (node (node (node (lf 1597603) (lf 131948912115736) (lf 1597603) (lf 1597603)) (node (lf 128655344099490) (lf 131953878499386) (lf 128655344099490) (lf 128655344099490)) (node (lf 119311307415701) (lf 7305649318299359805448) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 7231979457584931782704) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 119857237147676) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 7010456379322219577356) (lf 15101321435) (lf 15101321435)) (lf 3424565)) (node (node (lf 5972893705) (lf 8265096200508301541416) (lf 5972893705) (lf 5972893705)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7969714098252183502870) (lf 16577781927) (lf 16577781927)) (lf 3539301)) (node (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 720658412006014998) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124760752) (lf 8781505950983259668512) (lf 132507124760752) (lf 132507124760752)) (lf 837761893560287256))) (node (node (node (lf 10000375941) (lf 1035945568885194776) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 8043744288718243676218) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 7305703361494888349704) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 7674737351848366751806) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 139654083887216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025179345) (lf 7453340366678639755276) (lf 123710025179345) (lf 123710025179345)) (lf 3244351)) (node (node (lf 15944730714125) (lf 102266124582956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 8855464092651374805076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609034) (lf 7674701301061115166742) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023)) (node (node (lf 56628540203047) (lf 9371900851529957670964) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 909831586588475454) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 7453277329477995986980) (lf 135255098540210) (lf 135255098540210)) (lf 1080958476085461016))) (node (node (node (lf 79791760605864921497911300) (lf 1053968763756265496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 15033172040) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332425) (lf 7453376393276635529224) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 8781623064364780814404) (lf 3391773) (lf 3391773))) (node (node (lf 810733704834072708) (lf 98967321215016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855786745484361882) (lf 981902372551442504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 7453178241490100633620) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 1826967) (lf 963864884029227052) (lf 1826967) (lf 1826967)) (node (lf 126458200121538) (lf 9371981935014948159574) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584194637) (lf 7453205266386399789082) (lf 7584194637) (lf 7584194637)) (lf 3506557)) (node (node (lf 2751782949) (lf 116560447045686) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298454544) (lf 5903624711100845686792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783927) (lf 7969786164642314584102) (lf 17114783927) (lf 17114783927)) (lf 963870381587218456)))) (node (node (node (node (lf 155659) (lf 15301640216) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 8486529194683838267446) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 6493974564656153624584) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 7969849217236121141290) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 112160656171140) (lf 100066027552796) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 2214797335) (lf 128654135607336) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 1144039658134208584) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7453367392674450538516) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 15235080355) (lf 819754093060210740) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 9371981942711529554020) (lf 129206375243971) (lf 129206375243971)) (node (lf 131957436268774) (lf 7453250305681208459296) (lf 131957436268774) (lf 131957436268774)) (lf 10469212184))) (node (node (node (lf 1409359877) (lf 1080976068271767576) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 981886979388538938) (lf 59926672416811) (lf 59926672416811)) (node (lf 118761551593620) (lf 7231871349203642138632) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 128653330300956) (lf 5436088337) (lf 5436088337)) (node (lf 7986405415) (lf 128657893703776) (lf 7986405415) (lf 7986405415)) (node (lf 14967070935) (lf 7010483400919983849484) (lf 14967070935) (lf 14967070935)) (lf 3424567)) (node (node (lf 10404368996933625331722) (lf 8486466136592473571368) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 6494001593950499291158) (lf 135805189808295) (lf 135805189808295)) (lf 3457383)) (node (node (lf 125906229469349) (lf 918833285130944564) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124497688531337228) (lf 855771898385514528) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007699) (lf 7453376406470775062560) (lf 1007699) (lf 1007699)) (lf 810742494416699416))) (node (node (node (lf 13221666949) (lf 1008926169741606936) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 9371927876426256826426) (lf 3288719403) (lf 3288719403)) (node (lf 135804250415255) (lf 8191147077034557440008) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227925) (lf 7674755366246876266558) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 8855401011470265925660) (lf 1220629) (lf 1220629)) (node (lf 3691323417) (lf 1008918473160097864) (lf 3691323417) (lf 3691323417)) (node (lf 123709958062288) (lf 7453367388276404027404) (lf 123709958062288) (lf 123709958062288)) (lf 3547567)) (node (node (lf 10805813397) (lf 9371783753541599313964) (lf 10805813397) (lf 10805813397)) (node (lf 56630151028807) (lf 9371981933915436531796) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 7305793441184017317910) (lf 131407411962027) (lf 131407411962027)) (lf 3473779)) (node (node (lf 88859811120685952419553286) (lf 8855401024664405458996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 999913474338046032) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 7453340379872779288612) (lf 2023543) (lf 2023543)) (lf 12080021528))) (node (node (node (lf 1122436) (lf 6346436651858344083484) (lf 1122436) (lf 1122436)) (node (lf 11879678120) (lf 16107044936) (lf 11879678120) (lf 11879678120)) (node (lf 14564384981) (lf 7674755336560062316552) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 8191327255104513048646) (lf 3178785) (lf 3178785))) (node (node (lf 7822230220957683957892) (lf 8264952085320225423400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482925) (lf 1053959967663112264) (lf 1482925) (lf 1482925)) (node (lf 15772442819) (lf 7305631310497920057364) (lf 15772442819) (lf 15772442819)) (lf 3244369)) (node (node (lf 1297054836503805968) (lf 8412634126500250615852) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 48933703852103) (lf 8486529214475047567450) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 7453250302382673575962) (lf 7315497005) (lf 7315497005)) (lf 3408255)) (node (node (lf 2751782921) (lf 125356540198966) (lf 2751782921) (lf 2751782921)) (node (lf 16107839692) (lf 7453151213295266594824) (lf 16107839692) (lf 16107839692)) (node (lf 2023641) (lf 7969849215037097885734) (lf 2023641) (lf 2023641)) (lf 1080963973643681816)))) (node (node (node (node (lf 548883) (lf 17046683672) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 112162668904506) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308436063486623812) (lf 7453205256490795139080) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1148553160883421374) (lf 7453367404769078444074) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 139275) (lf 102265050841116) (lf 139275) (lf 139275)) (node (lf 3557187605) (lf 125358687682646) (lf 3557187605) (lf 3557187605)) (node (lf 69825498701911) (lf 8781316788803793485836) (lf 69825498701911) (lf 69825498701911)) (lf 3457325)) (node (node (lf 5972893719) (lf 954855485617012776) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 1080992560946430024) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 8191264177221939052564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3440993)) (node (node (lf 1351717) (lf 8043618184630142189620) (lf 1351717) (lf 1351717)) (node (lf 128656552321218) (lf 8855491124144743727206) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856716849) (lf 7674638256163890004000) (lf 62129856716849) (lf 62129856716849)) (lf 981870486713761816))) (node (node (node (lf 2483134469) (lf 1026937269984591896) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1080966172667084858) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 7969741112153366380552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7674737344151785357360) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 954848888547246108) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 128658162139236) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 7010501415318493364236) (lf 1843297) (lf 1843297)) (lf 3309881)) (node (node (lf 120407060603027) (lf 9371954888128416448552) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 8634112166567665778764) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892521) (lf 6494019608349008805910) (lf 1892521) (lf 1892521)) (lf 3457387)) (node (node (lf 8412526040113757855906) (lf 1026919677798449204) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724033677) (lf 972865488294707232) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 6494001601647080685604) (lf 679987) (lf 679987)) (lf 94562832187416))) (node (node (node (lf 319495) (lf 1144034160575987736) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8634103149472806371386) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 7674701293364533772296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 8191291221909447508030) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 8855473069064303984668) (lf 46732801187861) (lf 46732801187861)) (node (lf 171527438139416) (lf 1080976068271767624) (lf 171527438139416) (lf 171527438139416)) (node (lf 1859683) (lf 7231799298206673846292) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 8412697199984778100822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 7674737329858134196246) (lf 130857655943338) (lf 130857655943338)) (lf 3449251)) (node (node (lf 127005875298467) (lf 8412724202890844700724) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 6051162634893771505672) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 7453376408669798318116) (lf 7986798679) (lf 7986798679)) (lf 1008905279020367896))) (node (node (node (lf 106507) (lf 6641602571436743295004) (lf 106507) (lf 106507)) (node (lf 131953275011240) (lf 119860458373196) (lf 131953275011240) (lf 131953275011240)) (node (lf 1794139) (lf 8191291192222633558024) (lf 1794139) (lf 1794139)) (lf 3293473)) (node (node (lf 10256632912558071889926) (lf 102265856147496) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 1035947767908483144) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 6493992585651732906004) (lf 55531981545509) (lf 55531981545509)) (lf 3473749)) (node (node (lf 15100813469) (lf 8855392013067104190508) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 9372026973210245202010) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 8191210137324945391642) (lf 69826572574823) (lf 69826572574823)) (lf 3539327)) (node (node (lf 3288670217) (lf 139650191573046) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 7969876236634862157862) (lf 1007707) (lf 1007707)) (lf 954865381221548056)))) (node (node (node (node (lf 1335429) (lf 123151745351704) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 123157785346106) (lf 102266125508770) (lf 102266125508770)) (node (lf 12544308436063486509076) (lf 6125057697579801018376) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3219847) (lf 8781541985277836836906) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 10469572636) (lf 1140957193) (lf 1140957193)) (node (lf 12148170901) (lf 139652339056726) (lf 12148170901) (lf 12148170901)) (node (lf 69825364451407) (lf 7231799293808627335180) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 5972893717) (lf 1053934678895558696) (lf 5972893717) (lf 5972893717)) (node (lf 15235342531) (lf 8265096220299510841420) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 7010483406417541988374) (lf 16577847527) (lf 16577847527)) (lf 3391845)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 855760903269236748) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 7453340377673756033056) (lf 16175194321) (lf 16175194321)) (lf 1080949679992307736))) (node (node (node (lf 9463472261) (lf 1144030862041055256) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 9371864826031473524794) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 7453250292487068925960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 7674728344649111994430) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 1053928081825792028) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 131956831289446) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287299617) (lf 7453250294686092181516) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 981886983818403986) (lf 100067101294636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974441) (lf 7674638250666331865110) (lf 1974441) (lf 1974441)) (lf 3375473)) (node (node (lf 8412526040113757855876) (lf 8855355988668131672116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114362968211596) (lf 855777395541000234) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 7453250307880231714852) (lf 2023603) (lf 2023603)) (lf 981879282806915096))) (node (node (node (lf 40134926016521) (lf 1035953265466703896) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 13690830920) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 7305793433487435923464) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283283) (lf 8412490009113151242280) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957909034) (lf 1026937269984591944) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913024067) (lf 5903651739295679725588) (lf 6913024067) (lf 6913024067)) (lf 3424585)) (node (node (lf 1269911) (lf 128654404042796) (lf 1269911) (lf 1269911)) (node (lf 14362927298) (lf 8486529212276024311894) (lf 14362927298) (lf 14362927298)) (node (lf 7315742821) (lf 8781559988681230073878) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 126456052383911) (lf 8043618185729653817398) (lf 126456052383911) (lf 126456052383911)) (node (lf 62128917192781) (lf 7453115184498247565320) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 7231916401692590342182) (lf 2023639) (lf 2023639)) (lf 1144013269854748696))) (node (node (node (lf 1155085) (lf 8855211860285916020764) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 5903624713299868942348) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 12282159251) (lf 11274879016) (lf 12282159251) (lf 12282159251)) (node (lf 1432213954964701230) (lf 1026943867054456904) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 13134604253569890156580) (lf 7453277320681902964756) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408215)) (node (node (lf 2885984291) (lf 9371927868729675431980) (lf 2885984291) (lf 2885984291)) (node (lf 12101460469257547055112) (lf 8634112177562782056544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826438291535) (lf 8191264180520473935898) (lf 69826438291535) (lf 69826438291535)) (lf 12214255627)) (node (node (lf 11879653543) (lf 1035927976699035702) (lf 11879653543) (lf 11879653543)) (node (lf 14430150867) (lf 7305586267904576503816) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 7674755353052736733222) (lf 2089087) (lf 2089087)) (lf 1026922976333217816))))) (node (node (node (node (node (lf 155653) (lf 14362001432) (lf 155653) (lf 155653)) (node (lf 11879653513) (lf 8412679167994082541622) (lf 11879653513) (lf 11879653513)) (node (lf 14430134467) (lf 6493947543058389352456) (lf 14430134467) (lf 14430134467)) (node (lf 140204310388959) (lf 7453277332776530870314) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 112710479093893) (lf 8486313007608072929308) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (node (lf 120410617757850) (lf 7010429357724455305228) (lf 120410617757850) (lf 120410617757850)) (lf 3424553)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 1035953265466703944) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 8191210134026410508308) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 15235063971) (lf 8855464070661142249516) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9372026976508780085344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 8781388857392947822624) (lf 140203907735783) (lf 140203907735783)) (lf 774704900767711256))) (node (node (node (lf 106663500726404) (lf 139646433034264) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 118761551708356) (lf 7453223270889304653832) (lf 118761551708356) (lf 118761551708356)) (node (lf 3482023) (lf 7453340386469849055280) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (node (lf 4228309031) (lf 139652607492186) (lf 4228309031) (lf 4228309031)) (node (lf 140202833862871) (lf 7231817308207136849932) (lf 140202833862871) (lf 140202833862871)) (lf 3473717)) (node (node (lf 1269787) (lf 8412670153098246389800) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 9371900864724097204300) (lf 55530236715075) (lf 55530236715075)) (node (lf 15503777959) (lf 6272631657866327261206) (lf 15503777959) (lf 15503777959)) (lf 3359079)) (node (node (lf 125906229436579) (lf 128654940913716) (lf 125906229436579) (lf 125906229436579)) (node (lf 59928820162573) (lf 909811794976522266) (lf 59928820162573) (lf 59928820162573)) (node (lf 974947) (lf 7305793446681575456800) (lf 974947) (lf 974947)) (lf 11274616856))) (node (node (node (lf 11074117765) (lf 1053959967663112216) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 8412697184591615311930) (lf 11879686285) (lf 11879686285)) (node (lf 122610110881943) (lf 7453277314084833198088) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326223) (lf 7969885257028256448574) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 8486457122796149047324) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 954875276826345544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179297) (lf 7969849200743446724620) (lf 123710025179297) (lf 123710025179297)) (lf 3277119)) (node (node (lf 18143888187405) (lf 8043618180232095678508) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 9371972926716181774420) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 109412288176133265261609002) (lf 7969849206241004863510) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506545)) (node (node (lf 88858040197222780681601030) (lf 8043744285419708792884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 936853183950094398) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 7674638258362913259556) (lf 958565) (lf 958565)) (lf 1144008871808172056))) (node (node (node (lf 79791760605869319544422404) (lf 1080990361923141656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91882494582086001678942224) (lf 15301640264) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287332377) (lf 7674737322161552801800) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440925) (lf 7969930297422576746566) (lf 3440925) (lf 3440925))) (node (node (lf 954848892909928580) (lf 7822230227550390878248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532085) (lf 1008923970718318664) (lf 1532085) (lf 1532085)) (node (lf 15772475619) (lf 6493974571253223391252) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 1827007) (lf 1026915279751938092) (lf 1827007) (lf 1827007)) (node (lf 44535120453701) (lf 9372026971011221946454) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194605) (lf 6493992588950267789338) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 22542605918217) (lf 117659958689846) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353741) (lf 6124985639985762959368) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 7231979452087373643814) (lf 16577781975) (lf 16577781975)) (lf 1008906378532012056)))) (node (node (node (node (lf 286731) (lf 15435874328) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 8634103147273783115830) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 7010483398720960593928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204243271870) (lf 8191210146121038413866) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 112161729912964) (lf 819740898920677404) (lf 112161729912964) (lf 112161729912964)) (node (lf 6863008549520194945170) (lf 139652204838996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332690034767) (lf 7674512144379207122956) (lf 53332690034767) (lf 53332690034767)) (lf 3244331)) (node (node (lf 48930482233367) (lf 131952670539816) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 1053968763756265544) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 8191237155624174780436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163)) (node (node (lf 12013887651) (lf 7822239241346715402292) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 8855491123045232099428) (lf 129207314784459) (lf 129207314784459)) (node (lf 139654084813034) (lf 8781415878990712094752) (lf 139654084813034) (lf 139654084813034)) (lf 85766739034136))) (node (node (node (lf 2483101701) (lf 963886874261880856) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1026922976333332538) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 7453367408067613327408) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 131951865233436) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 131956428636256) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587355) (lf 7231844329804901122060) (lf 17114587355) (lf 17114587355)) (lf 3178809)) (node (node (lf 10404369013426366930954) (lf 9371927866530652176424) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 55531042054213) (lf 8634103159368411021388) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 7305658333195195957270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 125905692565637) (lf 954862082686779444) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 891800695001890848) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 7674737335355692335136) (lf 1007667) (lf 1007667)) (lf 819749693805658136))) (node (node (node (lf 13221798021) (lf 1026940568519524376) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 8412724206189379584058) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 7231979435594699227144) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 7969903271426765963326) (lf 3162391) (lf 3162391))) (node (node (lf 29139004497941) (lf 8855464061865049227292) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557105689) (lf 1026932871938015304) (lf 3557105689) (lf 3557105689)) (node (lf 123709958062240) (lf 7453376395475658784780) (lf 123709958062240) (lf 123709958062240)) (lf 3227973)) (node (node (lf 10805813389) (lf 11543314476) (lf 10805813389) (lf 10805813389)) (node (lf 56630687899719) (lf 8855491114249139077204) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 7453367393773962166294) (lf 131407411765419) (lf 131407411765419)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 9371909858729212428340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 5460866824533992112136) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7969849213937586257956) (lf 8523800679) (lf 8523800679)) (lf 98960878764056))) (node (node (node (lf 11275411588) (lf 6641584557038233780252) (lf 11275411588) (lf 11275411588)) (node (lf 131953275011240) (lf 17046683720) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272279) (lf 8191264170624869285896) (lf 15101272279) (lf 15101272279)) (node (lf 3211553) (lf 8781623065464292442182) (lf 3211553) (lf 3211553))) (node (node (lf 954862087519248516) (lf 8486313014205142695976) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482909) (lf 1144031961552699464) (lf 1482909) (lf 1482909)) (node (lf 15772442787) (lf 7453205263087864905748) (lf 15772442787) (lf 15772442787)) (lf 3375445)) (node (node (lf 10625756950164750401552) (lf 8633995055385167888428) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535120453641) (lf 8855464095949909688410) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7453277323980437848090) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 3288670245) (lf 126456051843126) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430988) (lf 7674512142180183867400) (lf 131956429430988) (lf 131956429430988)) (node (lf 2015448) (lf 7305793449980110340134) (lf 2015448) (lf 2015448)) (lf 1144014369366392856)))) (node (node (node (node (lf 548899) (lf 112155286896664) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 116560715481146) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623764) (lf 7674566185375712411656) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 7674728333653995716650) (lf 3162371) (lf 3162371))) (node (node (lf 385041) (lf 837755297430192156) (lf 385041) (lf 385041)) (node (lf 3557072917) (lf 126458199326806) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701903) (lf 6051207673089068548108) (lf 69825498701903) (lf 69825498701903)) (lf 3522861)) (node (node (lf 18143619751945) (lf 963862685005971496) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 1144042956669141064) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 8781559987581718446100) (lf 16040911075) (lf 16040911075)) (lf 3490145)) (node (node (lf 29140078370853) (lf 12080185396) (lf 29140078370853) (lf 29140078370853)) (node (lf 128657491853515) (lf 9372026982006338224234) (lf 128657491853515) (lf 128657491853515)) (node (lf 1657386792662171728) (lf 7969786161343779700768) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1026906483658555416))) (node (node (node (lf 4630618117) (lf 1035944469373550616) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 7822338323837052616762) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 8191102041038283653128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 7969885249331675054128) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 963856087936204828) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 131956697071716) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 7453223273088327909388) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 120409073885339) (lf 98967589650476) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 8855473095452583051340) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974501) (lf 7453250300183650320406) (lf 1974501) (lf 1974501)) (lf 3162479)) (node (node (lf 8412490009117514285188) (lf 1035926877187407924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362968260804) (lf 999887086058979360) (lf 114362968260804) (lf 114362968260804)) (node (lf 111830139851395718072385586) (lf 7453232293481722200100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918828887084204056))) (node (node (node (lf 581639) (lf 1053965465221333016) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 8855464078357723643962) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7969849198544423469064) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 8781587032269226901566) (lf 3293463) (lf 3293463))) (node (node (lf 83417800140907063963435012) (lf 94569274638376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 963886874261880904) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 7453160227091591118868) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 1319063) (lf 123156845821996) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 8855419057754612645974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 7969885235038023893014) (lf 129207784521898) (lf 129207784521898)) (lf 3187075)) (node (node (lf 100066833784994) (lf 9371954894725486215220) (lf 100066833784994) (lf 100066833784994)) (node (lf 62127843434569) (lf 6272523563778688778248) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 8191246171619522560036) (lf 7986798647) (lf 7986798647)) (lf 1026919677798285336))) (node (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 8191327221019652587528) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195173)) (node (node (lf 10256777027746147745798) (lf 8264979106917989695528) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216705591) (lf 1053962166686400584) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930162274341) (lf 7453223277486374420500) (lf 59930162274341) (lf 59930162274341)) (lf 3490133)) (node (node (lf 15033704604) (lf 9371909854331165917228) (lf 15033704604) (lf 15033704604)) (node (lf 48933166948361) (lf 8634103170363527299168) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897103) (lf 8781541976481743814682) (lf 62129856897103) (lf 62129856897103)) (lf 11274616843)) (node (node (lf 10920688686960707141640) (lf 918834384642572342) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 7453376409769309945894) (lf 1007675) (lf 1007675)) (lf 963872580610506776)))) (node (node (node (node (lf 1597573) (lf 125351037042712) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 125356808634426) (lf 128654404575394) (lf 128654404575394)) (node (lf 119311307530437) (lf 6272631650169745866760) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 7674755355251759988778) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 112160655638556) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 123159932829786) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913153249393756520526) (lf 7453160222693544607756) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3260721)) (node (node (lf 2214797321) (lf 1080956277062434856) (lf 2214797321) (lf 2214797321)) (node (lf 14161633475) (lf 8412670172889455689804) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 7231844335302459260950) (lf 16040911047) (lf 16040911047)) (lf 3424613)) (node (node (lf 88253503491431971867082756) (lf 119858847760436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 909804098395127820) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194289) (lf 7674701306558673305632) (lf 16175194289) (lf 16175194289)) (lf 1144000075715018776))) (node (node (node (lf 10000343173) (lf 981902372551442456) (lf 10000343173) (lf 10000343173)) (node (lf 11879686315) (lf 8412670162993851039802) (lf 11879686315) (lf 11879686315)) (node (lf 103367511432038939215052822) (lf 7674611221371986198536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211535) (lf 7969876249829001691198) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 1080949679992668188) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 139653412798566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315920) (lf 7010555458514021908492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 1286173) (lf 819749695013699628) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 9371909876321398472788) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131956832239784) (lf 7231979443291280621590) (lf 131956832239784) (lf 131956832239784)) (lf 3408241)) (node (node (lf 1368103) (lf 8412670159695316156468) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 909820591069544490) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7010555471708161441828) (lf 1859795) (lf 1859795)) (lf 1008900880973791256))) (node (node (node (lf 40134926082057) (lf 1053967664244621336) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 14227767368) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348809) (lf 7453367386077380771848) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 7969885260326791331908) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 8633850937998068514856) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909018) (lf 1053958868151468104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 7010456383720266088468) (lf 15504023779) (lf 15504023779)) (lf 3457353)) (node (node (lf 1564827) (lf 131952938975276) (lf 1564827) (lf 1564827)) (node (lf 15436669122) (lf 8855464093750886432854) (lf 15436669122) (lf 15436669122)) (node (lf 7315742797) (lf 7010483408616565243930) (lf 7315742797) (lf 7315742797)) (lf 3416479)) (node (node (lf 126456052375714) (lf 9371783759039157452854) (lf 126456052375714) (lf 126456052375714)) (node (lf 62128917192777) (lf 7674476113383164837896) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023607) (lf 7305703377987562766374) (lf 2023607) (lf 2023607)) (lf 12214255640))) (node (node (node (lf 42334217805837) (lf 6715425576528734748700) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 139651667968076) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 6051198665889813790732) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 118209782145171) (lf 112161460944936) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432213954964668462) (lf 1035951066443415624) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 107598678076771388835266596) (lf 7231979442191768993812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 2886000675) (lf 8412724198492798189612) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095304) (lf 8855473106447699329120) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 110621361578709332567638062) (lf 8781559990880253329434) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 14227767303)) (node (node (lf 11342766217) (lf 1080963973643829302) (lf 11342766217) (lf 11342766217)) (node (lf 14698586323) (lf 7453160220494521352200) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 7969903258232626429990) (lf 69826438225983) (lf 69826438225983)) (lf 1080966172666970136))))) (node (node (node (node (node (lf 286725) (lf 14630469656) (lf 286725) (lf 286725)) (node (lf 792726454291169416) (lf 8412724203990356328502) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430134419) (lf 7453178234893030866952) (lf 14430134419) (lf 14430134419)) (node (lf 140204310388927) (lf 7231979454286396899370) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112711552835717) (lf 8855247889082935050268) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 7231790286609372577804) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522857)) (node (node (lf 1677910037) (lf 125355600674856) (lf 1677910037) (lf 1677910037)) (node (lf 139650796044470) (lf 1053967664244621384) (lf 139650796044470) (lf 139650796044470)) (node (lf 125909249589412) (lf 8781505944386189901844) (lf 125909249589412) (lf 125909249589412)) (lf 3440987)) (node (node (lf 11476983971) (lf 8855491092258906521644) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8634112179761805312100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485287) (lf 7453232291282698944544) (lf 140203773485287) (lf 140203773485287)) (lf 819740897712504856))) (node (node (node (lf 1089541) (lf 954875276826345496) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 918836583665827898) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708308) (lf 7674584199774221926408) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178761) (lf 7674701315354766327856) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (node (lf 4228309015) (lf 125359358771296) (lf 4228309015) (lf 4228309015)) (node (lf 17114603743) (lf 7305604284502109274124) (lf 17114603743) (lf 17114603743)) (lf 3506485)) (node (node (lf 50031738724379) (lf 8634031081983163662376) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 8412724216084984234060) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 6493992586751244533782) (lf 127008828350631) (lf 127008828350631)) (lf 3408231)) (node (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551661581) (lf 909811795379175450) (lf 59928551661581) (lf 59928551661581)) (node (lf 974899) (lf 7674728328156437577760) (lf 974899) (lf 974899)) (lf 92363808899096))) (node (node (node (lf 13221601413) (lf 1080981565829988376) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 8634058113476532584506) (lf 11611185293) (lf 11611185293)) (node (lf 135804250415303) (lf 7674638242969750470664) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178773) (lf 8191246185913173721150) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 8855392004271011168284) (lf 14161240211) (lf 14161240211)) (node (lf 3691421737) (lf 963882476215304264) (lf 3691421737) (lf 3691421737)) (node (lf 123710025113761) (lf 8191210129628363997196) (lf 123710025113761) (lf 123710025113761)) (lf 3309887)) (node (node (lf 1279039888305635348) (lf 8412553061706957799468) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 8634112170965712289876) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 8191210135125922136086) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359091)) (node (node (lf 88859811084653856798556166) (lf 8265105214304626065460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 936856482887630916) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 7231979450987862016036) (lf 958549) (lf 958549)) (lf 819754091852234776))) (node (node (node (lf 79791760605869320014209030) (lf 1080992560946429976) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11216124826914795094032) (lf 15435874376) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972287513) (lf 7969885227341442498568) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 8191291226307494019142) (lf 3490077) (lf 3490077))) (node (node (lf 954862087519248530) (lf 7896017203845363302440) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1532077) (lf 1026938369496236104) (lf 1532077) (lf 1532077)) (node (lf 15504007363) (lf 7010483405318030360596) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 1318945) (lf 1053936877918814252) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 8412724223781565628506) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 7453223280784909303834) (lf 7315693645) (lf 7315693645)) (lf 3359103)) (node (node (lf 3288670247) (lf 119858981978166) (lf 3288670247) (lf 3288670247)) (node (lf 131956429430988) (lf 6493920521460625080328) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577781943) (lf 7305766428382346068006) (lf 16577781943) (lf 16577781943)) (lf 1026920777309929496)))) (node (node (node (node (lf 548875) (lf 15704342552) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 8855464076158700388406) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 7231844327605877866504) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 8781505956480817807402) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 112161730035853) (lf 7822239228152575868956) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 7969660049559096819724) (lf 69825498701915) (lf 69825498701915)) (lf 3260715)) (node (node (lf 1677910025) (lf 139649252048936) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 1080990361923141704) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 8781541973183208931348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375457)) (node (node (lf 15235113123) (lf 102266661453876) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 9371999957110039068772) (lf 129207314768067) (lf 129207314768067)) (node (lf 139654084813030) (lf 7010555469509138186272) (lf 139654084813030) (lf 139654084813030)) (lf 918820090991050776))) (node (node (node (lf 4630585349) (lf 981901273039798296) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 1035930175722291258) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775721031) (lf 7453232278088559411208) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 139648446742556) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 139653010145376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114587351) (lf 7305631306099873546252) (lf 17114587351) (lf 17114587351)) (lf 3211577)) (node (node (lf 10404369013426299748362) (lf 8412724196293774934056) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55531042086981) (lf 8855464088253328293964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 7453232285785140805654) (lf 1892581) (lf 1892581)) (lf 3391851)) (node (node (lf 125906229436549) (lf 963869282075738164) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 891800695404544032) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 8191291205416773091360) (lf 811091) (lf 811091)) (lf 837764092583575576))) (node (node (node (lf 73735) (lf 1035947767908483096) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 8634085135074296856634) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 7305766411889671651336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 8191264200311683235902) (lf 3211543) (lf 3211543))) (node (node (lf 46731190542357) (lf 9371972895929856196636) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405152774043533336) (lf 1035940071326974024) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123709957996704) (lf 5903633724897170210836) (lf 123709957996704) (lf 123709957996704)) (lf 3162439)) (node (node (lf 10537312397) (lf 112161729380396) (lf 10537312397) (lf 10537312397)) (node (lf 47834057990211) (lf 9371999948313946046548) (lf 47834057990211) (lf 47834057990211)) (node (lf 130857656139978) (lf 7674728322658879438870) (lf 130857656139978) (lf 130857656139978)) (lf 3539315)) (node (node (lf 100616656707747) (lf 8265123228703135580212) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712209) (lf 5682227753418909384712) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 8781505953182282924068) (lf 8523800663) (lf 8523800663)) (lf 954862082686615576))) (node (node (node (lf 11275411588) (lf 92369446043676) (lf 11275411588) (lf 11275411588)) (node (lf 16107577516) (lf 116561923440716) (lf 16107577516) (lf 16107577516)) (node (lf 15101272277) (lf 8781559980984648679432) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 8781650089261079969866) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (node (lf 1417373) (lf 1008926169741606984) (lf 1417373) (lf 1417373)) (node (lf 8634112179769926238370) (lf 7969714097152671875092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829)) (node (node (lf 1297089471455658000) (lf 8855355984270085161004) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933166964745) (lf 9371981937213971415130) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 7453340374375221149722) (lf 62129856929895) (lf 62129856929895)) (lf 3473791)) (node (node (lf 26940786647049) (lf 128655075131446) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107962577) (lf 7969660047360073564168) (lf 16107962577) (lf 16107962577)) (node (lf 1040507) (lf 7453367402570055188518) (lf 1040507) (lf 1040507)) (lf 12482723864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870278680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974708232082422267924) (lf 7969714090555602108424) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075))) (node (node (lf 385035) (lf 7822257242551085383708) (lf 385035) (lf 385035)) (node (lf 11363716796102272647188) (lf 128657222615126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909938767) (lf 6272568601973985820684) (lf 52232909938767) (lf 52232909938767)) (lf 3178801)) (node (node (lf 2214797333) (lf 1008898681950765096) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1144046255204073544) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 7453178242589612261398) (lf 15504007367) (lf 15504007367)) (lf 3514795)) (node (node (lf 55528357437477) (lf 112162266251316) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173263995074) (lf 909801899371872264) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792662171696) (lf 8781442900588476366880) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1035913683047514136))) (node (node (node (lf 2483200005) (lf 1053958868151468056) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8412634134196832010298) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 6494019600652427411464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7305793463174249873470) (lf 3260685) (lf 3260685))) (node (node (lf 5570256915) (lf 1026906483658915868) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 7453232280287582666764) (lf 53332690018337) (lf 53332690018337)) (lf 3391803)) (node (node (lf 14698111123) (lf 7822230229749414133804) (lf 14698111123) (lf 14698111123)) (node (lf 125908377247941) (lf 8855491109851092566092) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 7010555464011580047382) (lf 16175112361) (lf 16175112361)) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 1080962874132201524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114362968260748) (lf 909818392046288934) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 7674593222366639472676) (lf 2023651) (lf 2023651)) (lf 954857684640038936))) (node (node (node (lf 1122313) (lf 1080987063388209176) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 9371972912422530613306) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 8191210127429340741640) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 8191327250706466537534) (lf 3326231) (lf 3326231))) (node (node (lf 83418980840614172431630340) (lf 7822194198753371848744) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 981901273039798344) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 7674521155976508391444) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 1564833) (lf 125355869110316) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848774) (lf 8412724221582542372950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071985919098699946) (lf 7674755344256643710998) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3219847)) (node (node (lf 126455112851618) (lf 8486529193584326639668) (lf 126455112851618) (lf 126455112851618)) (node (lf 53331750395977) (lf 6493884492663606050824) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089207) (lf 8191264186018032074788) (lf 2089207) (lf 2089207)) (lf 1035926877187244056))) (node (node (node (lf 352267) (lf 7822194192156302082076) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002650) (lf 5534689831825006821388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227941)) (node (node (lf 10256777044238889312262) (lf 8633913988392851816488) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 69823216705583) (lf 1080983764853276744) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134604257418382426180) (lf 7453232284685629177876) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539285)) (node (node (lf 1335331) (lf 8412697176895033917484) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 8855464099248444571744) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574799) (lf 7674755346455666966554) (lf 69826572574799) (lf 69826572574799)) (lf 11543085063)) (node (node (lf 11342766245) (lf 1008906378532159542) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 7010438362724686807048) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 7674737338654227218470) (lf 1007725) (lf 1007725)) (lf 981886979388424216)))) (node (node (node (node (lf 1335443) (lf 126450682888216) (lf 1335443) (lf 1335443)) (node (lf 128655344107691) (lf 126456320278586) (lf 128655344107691) (lf 128655344107691)) (node (lf 119311307530389) (lf 6493992579054663139336) (lf 119311307530389) (lf 119311307530389)) (node (lf 3252619) (lf 7969903260431649685546) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 116558702215196) (lf 3288473613) (lf 3288473613)) (node (lf 12148056213) (lf 125358956118106) (lf 12148056213) (lf 12148056213)) (node (lf 123710025195735) (lf 7674521151578461880332) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 48930482233353) (lf 7822338313941447966760) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 8486457149184428113996) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 7305631311597431685142) (lf 16040911015) (lf 16040911015)) (lf 3457381)) (node (node (lf 88255274414891845003001860) (lf 123157382692916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 720657312494387220) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 7969849211738563002400) (lf 132507191877809) (lf 132507191877809)) (lf 774711497837576216))) (node (node (node (lf 11074084997) (lf 1008923970718318616) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 8855392020763685584954) (lf 11611234469) (lf 11611234469)) (node (lf 119311441748167) (lf 7010555456314998652936) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 8781532989073698357310) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 7822338307344378200092) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 131957099724906) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457315872) (lf 7453277316283856453644) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162431)) (node (node (lf 18143888236565) (lf 8412535047308448284716) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8412724220483030745172) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 7305766419586253045782) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 56628003282983) (lf 8486457135990288580660) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465223) (lf 909820591472197674) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7231916400593078714404) (lf 1859763) (lf 1859763)) (lf 1026915279751708696))) (node (node (node (lf 79790579942186610048679940) (lf 1080989262411497496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1450033) (lf 14362001480) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 7674728314962298044424) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 8781541999571487998020) (lf 3277083) (lf 3277083))) (node (node (lf 117110136348821) (lf 8855211866882985787432) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104749883086422042) (lf 1080980466318344264) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772459235) (lf 7231817312605183361044) (lf 15772459235) (lf 15772459235)) (lf 3490121)) (node (node (lf 1826971) (lf 139649520484396) (lf 1826971) (lf 1826971)) (node (lf 126458200121538) (lf 9371972927815693402198) (lf 126458200121538) (lf 126458200121538)) (node (lf 7315742765) (lf 7231844337501482516506) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 1384489) (lf 12214403126) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 5534689829625983565832) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114783975) (lf 7453277330577507614758) (lf 17114783975) (lf 17114783975)) (lf 100060390408216))) (node (node (node (lf 80999653353768227677749252) (lf 98966515908636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (node (lf 122060489244874) (lf 6124985642184786214924) (lf 122060489244874) (lf 122060489244874)) (lf 3227943)) (node (node (lf 14429905047) (lf 116559507521576) (lf 14429905047) (lf 14429905047)) (node (lf 11732696719070832541742) (lf 1053965465221333064) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 13134604257418382180388) (lf 7305766418486741418004) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473751)) (node (node (lf 11208532131) (lf 8855446056262632734764) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039078920) (lf 9371981940512506298464) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 110621361578709332299202606) (lf 6493992592248802672672) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 14227767307)) (node (node (lf 97318121808009) (lf 7822338321638029361206) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 8191264187117543702566) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 589848))))) (node (node (node (node (node (lf 548869) (lf 15033171992) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 8634085132875273601078) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 6051252706886319079432) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 7453340383171314171946) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 94568470126724) (lf 9371756723147742019612) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 128657088397396) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 18143619768329) (lf 126455112319016) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 1080989262411497544) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 8855473108646722584676) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144046262788374758) (lf 7010528447911373914144) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 837755296490422296))) (node (node (node (lf 872488965) (lf 1008918473160097816) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 954865381221662778) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112082825364) (lf 6494001586253917896712) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211529) (lf 7969849220534656024624) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (node (lf 3691307031) (lf 126458870415456) (lf 3691307031) (lf 3691307031)) (node (lf 140202699612375) (lf 7453178237092054122508) (lf 140202699612375) (lf 140202699612375)) (lf 3522869)) (node (node (lf 10404224881745549475850) (lf 8043744278822639026216) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 46734412161093) (lf 8486511192379956658252) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 7453223278585886048278) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)) (node (node (lf 99517145063557) (lf 139650057355316) (lf 99517145063557) (lf 99517145063557)) (node (lf 12249124497688531386436) (lf 855771897982861344) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007715) (lf 8191237162221244547104) (lf 1007715) (lf 1007715)) (lf 1008898681950502936))) (node (node (node (lf 11074183301) (lf 1144031961552699416) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 8855419042361449857082) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441649815) (lf 7969786148149640167432) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 8781541996272953114686) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 9371900838335818137628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421721) (lf 981896874993221704) (lf 3691421721) (lf 3691421721)) (node (lf 123709622460577) (lf 8781505939988143390732) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 88521223348365) (lf 8855274919476792344620) (lf 88521223348365) (lf 88521223348365)) (node (lf 56629748359235) (lf 8855473099850629562452) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962059) (lf 8781505945485701529622) (lf 131407411962059) (lf 131407411962059)) (lf 3391859)) (node (node (lf 88859811120682653817520134) (lf 8412679166894570913844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 936857582399258694) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 7305766427282834440228) (lf 958517) (lf 958517)) (lf 837768490630152216))) (node (node (node (lf 11275411588) (lf 1144046255204073496) (lf 11275411588) (lf 11275411588)) (node (lf 132503030833321) (lf 15704342600) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287234073) (lf 8191246156226359771144) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 8781587036667273412678) (lf 3522845) (lf 3522845))) (node (node (lf 954862087049461892) (lf 8043591156435308150824) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1532061) (lf 1035945568885194824) (lf 1532061) (lf 1532061)) (node (lf 15504007331) (lf 7231844334202947633172) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 53328528777241) (lf 1080958476085690412) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 8855446081551400173658) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 7453232287984164061210) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034097868) (lf 7010429355525432049672) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 7453340380972290916390) (lf 16577650871) (lf 16577650871)) (lf 1035927976698888216)))) (node (node (node (node (lf 286739) (lf 16107044888) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 12482838586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 7305631303900850290696) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203706269886) (lf 7305793452179133595690) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 918828892453707908) (lf 8486322014807327686684) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187621) (lf 123159664394326) (lf 3557187621) (lf 3557187621)) (node (lf 53332690001999) (lf 8191020978444014092300) (lf 53332690001999) (lf 53332690001999)) (lf 3309867)) (node (node (lf 48929945346057) (lf 918826688061177896) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 1144040757645852744) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 7674755343157132083220) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 7822257255745224917044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860459299010) (lf 9372026978707803340900) (lf 119860459299010) (lf 119860459299010)) (node (lf 1974385) (lf 7453277327278972731424) (lf 1974385) (lf 1974385)) (lf 954848888546885656))) (node (node (node (lf 1409392645) (lf 1008922871206674456) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 1053944574500208698) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232775720983) (lf 7674593206973476683784) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7969876242132420296752) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 918820090991411228) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 126459138850916) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621479638) (lf 7453205258689818394636) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277113)) (node (node (lf 14698127515) (lf 8855446054063609479208) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 9371972922318135263308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974503) (lf 7969741119849947774998) (lf 1974503) (lf 1974503)) (lf 3441003)) (node (node (lf 6641602578041397330052) (lf 981883680853655604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 936836691678330912) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 8781650066171335786528) (lf 811059) (lf 811059)) (lf 11543085080))) (node (node (node (lf 188423) (lf 1080983764853276696) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 8855446063959214129210) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 7453340364479616499720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 7969930293024530235454) (lf 3227927) (lf 3227927))) (node (node (lf 46732801155093) (lf 8634112140179386712092) (lf 46732801155093) (lf 46732801155093)) (node (lf 171527438237736) (lf 1053954470104891464) (lf 171527438237736) (lf 171527438237736)) (node (lf 123709555343520) (lf 7010438369321756573716) (lf 123709555343520) (lf 123709555343520)) (lf 3227975)) (node (node (lf 720662262378037388) (lf 116559775957036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687948871) (lf 9372026969911710318676) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857656139946) (lf 7453376400973216923670) (lf 130857656139946) (lf 130857656139946)) (lf 3252619)) (node (node (lf 127004935774371) (lf 8855419039062914973748) (lf 127004935774371) (lf 127004935774371)) (node (lf 53331750412365) (lf 5903588682303826657288) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 7453367401470543560740) (lf 8523800631) (lf 8523800631)) (lf 963869282075574296))) (node (node (node (lf 1376393) (lf 756690504137375772) (lf 1376393) (lf 1376393)) (node (lf 16107577512) (lf 117661435084876) (lf 16107577512) (lf 16107577512)) (node (lf 123159866687700) (lf 7969930263337716285448) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277089) (lf 8191327260602071187536) (lf 3277089) (lf 3277089))) (node (node (lf 47832447000599) (lf 819747495990444072) (lf 47832447000599) (lf 47832447000599)) (node (lf 102266662387868) (lf 1026940568519524424) (lf 102266662387868) (lf 102266662387868)) (node (lf 1876069) (lf 8191075026037589147668) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 1297089471455625232) (lf 8412670155297269645356) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 48933703852101) (lf 9371999951612480929882) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 7969849208440028119066) (lf 69826572574827) (lf 69826572574827)) (lf 3506559)) (node (node (lf 2751766537) (lf 131953610063926) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 7674728331454972461094) (lf 1007723) (lf 1007723)) (lf 102259413696536)))) (node (node (node (node (lf 1204357) (lf 117653516124184) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (node (lf 12544308434414017740820) (lf 8191075019440519381000) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 7674737340853250474026) (lf 3195139) (lf 3195139))) (node (node (lf 9961593105863934033926) (lf 9371783744745506291740) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12148170917) (lf 131955757547606) (lf 12148170917) (lf 12148170917)) (node (lf 69825364451415) (lf 6493929530858903093260) (lf 69825364451415) (lf 69825364451415)) (lf 3211569)) (node (node (lf 1677893641) (lf 1026913080728682536) (lf 1677893641) (lf 1677893641)) (node (lf 14161600707) (lf 8043735291414593568844) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 6493974572352735019030) (lf 15504007335) (lf 15504007335)) (lf 3375461)) (node (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (node (lf 128657491845314) (lf 909801899774525448) (lf 128657491845314) (lf 128657491845314)) (node (lf 1657386792527724592) (lf 7231979448788838760480) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1053928081825431576))) (node (node (node (lf 4630814725) (lf 1080980466318344216) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 8855355991966666555450) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038939215151126) (lf 7231889363602151653384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 7453367415764194721854) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 1035913683047874588) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 128658296356966) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 7010528436916257636364) (lf 53332689952801) (lf 53332689952801)) (lf 3440955)) (node (node (lf 14698373275) (lf 8264952087519248678956) (lf 14698373275) (lf 14698373275)) (node (lf 117111747289221) (lf 9372026965513663807564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876137) (lf 7453277321781414592534) (lf 1876137) (lf 1876137)) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 1144013269854912564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713499443340) (lf 909818392448942118) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 7010528450110397169700) (lf 2023635) (lf 2023635)) (lf 963864884028997656))) (node (node (node (lf 40133852209157) (lf 1144037459110920216) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243495) (lf 9371999934020294885434) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 8781505937789120135176) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 8781623061066245931070) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670547) (lf 8264916056523206393896) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 1008922871206674504) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 7969669061156398088212) (lf 7181492323) (lf 7181492323)) (lf 3408201)) (node (node (lf 1826977) (lf 126455380754476) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 8855446079352376918102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194667) (lf 8191264178321450680342) (lf 7584194667) (lf 7584194667)) (lf 3375485)) (node (node (lf 1035927981128999074) (lf 102266795671606) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62127843418185) (lf 7231754255613330292744) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 7453250308979743342630) (lf 2023655) (lf 2023655)) (lf 1080962874132037656))) (node (node (node (lf 614411) (lf 8412490002516081475612) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 5682263784414951669772) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309861)) (node (node (lf 10256777044238822162438) (lf 9371783751342576058408) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1432179320012849198) (lf 1144034160575987784) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 13134604257418382426148) (lf 7453250299084138692628) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359063)) (node (node (lf 2617548835) (lf 8855419034664868462636) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 9371972933313251541088) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438324327) (lf 7969903251635556663322) (lf 69826438324327) (lf 69826438324327)) (lf 12214255623)) (node (node (lf 97318121824393) (lf 1026920777310076982) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107586627) (lf 7231799291609604079624) (lf 6107586627) (lf 6107586627)) (node (lf 208915397509228) (lf 7969885243834116915238) (lf 208915397509228) (lf 208915397509228)) (lf 1008908577555300376)))) (node (node (node (node (lf 1597587) (lf 128649974579224) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117112149942421) (lf 7010501413119470108680) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 8191264189316566958122) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 117658213859356) (lf 5435957261) (lf 5435957261)) (node (lf 99517749035156) (lf 126458467762266) (lf 99517749035156) (lf 99517749035156)) (node (lf 140202833862875) (lf 6272586616372495335436) (lf 140202833862875) (lf 140202833862875)) (lf 3391797)) (node (node (lf 5972959257) (lf 8412634124301227360296) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 8634031101774372962380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 7453205264187376533526) (lf 16577781959) (lf 16577781959)) (lf 3506533)) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (node (lf 42336231399437) (lf 936830094608564244) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174948529) (lf 8191210140623480274976) (lf 16174948529) (lf 16174948529)) (lf 810740295393411096))) (node (node (node (lf 13221568645) (lf 1026938369496236056) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 9371900854828492554298) (lf 11879686309) (lf 11879686309)) (node (lf 119311441748119) (lf 7231916385199915925512) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 7453376422963449479230) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 7896161312436369653788) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 139653681234026) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401054597152) (lf 7231979437793722482700) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211583)) (node (node (lf 18143888236557) (lf 8633895976193365557292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 8634103163766457532500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 7453340372176197894166) (lf 61030076604459) (lf 61030076604459)) (lf 3457393)) (node (node (lf 56628540153895) (lf 8855392017465150701620) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 909831586185822270) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691)) (lf 1035922479140667416))) (node (node (node (lf 79791760533807327459983364) (lf 1144039658134208536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695672361) (lf 14630469704) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106505241) (lf 7969876220142187741192) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293467) (lf 7969930296323065118788) (lf 3293467) (lf 3293467))) (node (node (lf 117110136283269) (lf 6862999535715749363752) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325099) (lf 1144030862041055304) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 1564823) (lf 918828887084433452) (lf 1564823) (lf 1564823)) (node (lf 15436792007) (lf 8634112172065223917654) (lf 15436792007) (lf 15436792007)) (node (lf 7584194661) (lf 7305631313796454940698) (lf 7584194661) (lf 7584194661)) (lf 3473789)) (node (node (lf 26940786663461) (lf 112162400469046) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553310987325458780586000) (lf 5682263782215928414216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783959) (lf 7674638259462424887334) (lf 17114783959) (lf 17114783959)) (lf 954863182198259736))) (node (node (node (lf 81000833945388945089052676) (lf 810733699665920028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244826) (lf 6272559594774731063308) (lf 122060489244826) (lf 122060489244826)) (lf 3260711)) (node (node (lf 117659959222418) (lf 117659019165736) (lf 117659959222418) (lf 117659959222418)) (node (lf 140200551866551) (lf 1080987063388209224) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789637) (lf 7453340371076686266388) (lf 15369789637) (lf 15369789637)) (lf 3490135)) (node (node (lf 11476967587) (lf 9371954890327439704108) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8855491120846208843872) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 7305649331493499338784) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 15033171975)) (node (node (lf 11879653541) (lf 8412634131997808754742) (lf 11879653541) (lf 11879653541)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 8781559997477323096102) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 13690830872))))))
set_option maxRecDepth 524288 in
private def p27468 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e7c081412d80ea084c108817904463c846d941038166028c02682d500ea0934081812d05fa37f424a810702ae361224ac04d049a3d2c327874f0d823db217ec4951e5203dc24c86530d8a0bf224ac497092a3d8c17e4103809a01d432d865d0e9e1cd4327868d1e96084408381030446361477f8cf49ee73e747cf8f729f63131c1f64f7384ae01447b98c051ad635a468a80a303ce01d40bd8f651dc23bb46b0867d02061d3c670868b1dfe088c1074f7384ae01cc7b982d502f63ebe10986890eaa1afc7b64f739c06095c6998c3903ce3dca7d6c12d1f573d141094fa38802120a307c5810c1d3d167a2865c9f3b3e747d48f9f1f4637746eb8c2d1a5a09340f880a3021a3db478286c58e161b127d1c2571f423e8c6218d37197a043404c8eec9f47095c7d18d331ee630e27d1c25700a23db47d18ee09f4307947d04fa99bce388c6278d3f0496028c0f38fa7821a3e961538eec9f4719f43a786c09f4307a46214f9f85460a946964f9d9ace35b46028d6b1a2a095c0f382ab1ee7028c7b94f9b8ea6195a080c0af020203c27ccc01f002e0d027cbc03d1d253e5601f80689f2702ac1df80969f2318fc04b4f8f8276049a7acc0511eb13e3600c806b840601aa366c6cd0c493d1e7a3816e8393072404b4f8b84a23b8236fc7550dbd3e260f48f87809a025c31c87530c4a018400281b89e0f025c78380f29f0301cc7c04f8585463b827c1c2ab1dd93e0605982ab1e513dfe109800f024d3df62b68b128103009c0404f7b9e561a2a31ec0970c7a3cac0304f39809a00ac0bc8f390425190e32180969ef3013408380f287c312dc1f046e99e561ba27bbc22504c13dd631c8096837306e40e24f73821a3bb27b1cf63012d1d1e3ad87470b653dc62cf826e9edf01340f1802b00b93db616a82f69ed73cac34c4f69876202227b3c30d06b13d9608380a103ce092c7764f158bf615f42c7826e9ddb0134782870b0d02070c00780051dd93c16026862d0ca63c520e4cf0503913d8e31f86c38e6a1b0a7b0c2411ebf167c1354f5d896e025c778cef102dd3d6e11182689eb302cc03a82d50556049c7a58f579e16196a7aac70b0d1d3d460af82ba8dab01cc7a846cb8e9e1b2a363c6c70da93d4e2cd826e9ea30bdc09386c50e16197a747c63b012d0f8604b83e11d1e18e27a7cf2d02d13d3679586329e9702cc078420d85aa08327a4c3f5091211d235ac75b0d693d1e785866c9e8b1cd43464f4380fa3d06347870b0c6d3cfe12082689e7b148c1af4f3b84823c8279cc68f002a1c2c30f47038eb61c0a79bc641012d3cd637f87150edd1bb63ad86ec9d4f1a1c75382608c03173424886009e6709e417982da9e631d4c3434f2f8e9e19f2796c66d1e571d3c3144f2780a2079c7934f29809e025c78380f68d671d9c3594f2780520172318c7550c613b7676e82629d0b16cc2fb8e850e893c9630087658bee3a143b24f239cf21c5a773c5b31dce1c5a790c043010d3c7e03a805102f63c64107867b1e3b1d543444f059e0a19f2780c0511e31188601c80868c2b19e434086150c4218943698f009e3718f404b4f019e020182367c74f0d9d3c660bd81c49e2f00ec034461d809e028c0f8810d012e18e431e86150c3a18943278f1580ba000c0784f13807a3a42788c07d04c218c4787c7550d2d3c3601d80669e073c0c04b4f0b8e9e193a784c0a71dbd3c1e3278f058e9e18f2781c63f1d4a03c234ec6210d393c0600383529dff051c76c464b8ea6192a30cc04f0c313bf6027802b0142041c76dc05d012e3b6c3124efb8e6a1972774cee90cf13be63a986788d9b1d4c3664ef78cd205aa779c0750492029c7794ef580a207940e181690cf21d4c3344ef382d2025c778cedb0cd1186605980970c7218ec31e86150c32187433486590c9e05ac094848901e53bbe32887350cfd3bb6078805d1dd7192c774c7530c49191e3aa86469dcf1d9c3a24ee5807201a2771c6210d011cb63ad872c83731a0404b86210c8106c60d8801903713b860bd81c29dbf098476ec0970d2a3b6e3a986389db301040434ed782fa074a39fc17d03a9188e311873e9dab121c2664ed3803600840d74ed1807e01aa767c4690bd53b360c381890b813b2e1ed84ba9d93059c25e4ec7824a051234fc75b0d3d3b162e8834b08693b0e2ed85ea9d8306040114ebf8b9e180275ec6ed0eb61c3a350c5ed0c01060e2fb81830d41399e2b8834b1ccd198e33186ef8ea21bba75dc5d50c151c063b387009d7310d437586f78ece1bda75bc7510d413ad600e801f09d93ace1c583b29d6317b42fe85930eca1d9c39c4eaf8b8a115c1f884109d5b005c00f833c82ff05fc11e82189d570c541c74ea981c200740da4ea78ea61a5235ec7530d793a9639a86508a3f0d6c28a851f0b813a8e2af8ea18b8613f474fc5f70e36060e3a8875c830306040c185c09d3b02f42054e9b816e038a74cc5d50bd53a5e26283ec9d2b175c2f54e9383fa01aa748c20100d53a3e3a986e69d170c3c7454e8d861a0d6a745c3ab071d3a260d681a300453a1e2f883810ab611cc2fb87011d0b1d9c3ab4e83830a086238cc75b0e313a062f885691cff08cc348c5f70d221d043af4e7d8b7e16dc0ac815b057939ee2f8838108ed39e63b387649cef0ff41ff80229ceb06140ed4e7388b60f54738c34b06ed) (q (ReplayFast.packedGroup 6 0x1b6e3a086da8e3b1d0438e461b8ece186a385c7670e551c263b387228d631c2c39b46af8e161ac233bc70b0ced1a6e39a87088d1f1cd4357466f8e6a19ba30bc7550c2d19ce3aa86728bef1d8c2fb46898ec217da343c7590bed19e63ab85f68caf1d7c2fb464f8eba17da2d9c74d0b6518ee3a585b28c731d242d9461b8e8a16ca00ac61b0029185e30b80148c27184c00a462981420134630461f85aa094c17b460180a23e2a2bcc0b301e3013c078444b8072019a1a6c5f11e91098e2f68600845317647674103862a0d6204bc103069a379c7118d6d1c0e092c039817b02a6366405380971982089c0f28696812f388c0a98d991ada381c0398bc1177e3b94627811319fe02dc02081e7014e05ec125805101fe0584726822904463b6409d811b014e098c31286290ea61d3c31c866d012e05ac1e384b5089508a60f3817b049601441078f1f0d161a24283874f0eaa18a431d8097078e38fc74684471c6e15e4725411383ce029c0bd8073049601440588113027a00a479386250ea6184c32b86790d0e0054114863e8897392c2238e3e845304a478c8ee1041e13641fb82d70ba608a4742434d8206193c225868f049a054c1a68d67180a329c6b48d6103ce01c4113817b041e187c340434d869a014434d8c391972362405181e7004e04fc08d8c619e9e017234dc073049a0b540bd82130d36079c787469b849a30447b18bd8869b01cc1268dd7185a361465a82d5014604fc013822706991a5e753820e8897193c225868f9ad637742b9ce0300e60b5412b817b0ae518fe03980b1027a049a225c64f0206112c6b48dd7187201cc02881e702a6362432f863f19ed196627480228c7f02dc02080ff0236058470f80a3049a18fc0b78169096e12d409d8e1b1c3a3da432c802d1c2118fe051824d0cda19bc3a787350c5218fc34d805d1f2609940168e1b0b1e384433ec3b107d1197e0518113027a3d3c79346598146111c2218e151c3e0f1c04b8edf0c72088c3a9808b0c4a01841b583671c360ec4708444b8c9e040c7ce844a8ae7084c345874f1f09112e32c844b180a3584151811b0fb51266051817b00ea09340898f270c4a18a43a9874f0d0e19b410781690446089409d8f211ac9112e0bd805100ea093416a82130d161a24347874f0eaa1c2c33e863b0d2e1afc32f8da90ae602dc07f81610896028c0f3809709323c622bcc02d06e6018224cc507049a0be413082650bf215e4111858f1db2163409d8e6d093204aa225c161016e01041268c1118d6029c7c9809705f231a41e3849918c204ac223844b0276038c7b484229b53093403a817b05aa084c345874f0cfa18a430d80510162194409e8c110146079c0148f19002a01842838307068e344e1ad8da88ae7093403a817b05aa084c34487550d7e1a5c31d868b0e9e19f40288be90146079c04b8f1904ca0be4283858f0ae617e42c68d128cb301d41268c2d1ace361405182d51f5e33d405b80ff02c237f47d987550cb21a24109812d001e3e3a7d9c04d0c7619ac35f809705f20f1c2498df302de111c08e8dfa9f5f044c09e8fab8c8205a27cec15302053e1633e805105463e847704f7f81463c9a7b6c245010d193e3278d6b1bba380c12b8f4380e605ec16a82130d121d5435f82a31ed9193e081824d0c9e3d0c6b4807302a636240538ee5197204fc0348025007a36e40ef82311e213d0e126807502f6054c7728f43194e3584113820f0d121d5434b81e50d013d8e04e8227027e18da056c0ad016e19447a5cf4b027e04f46444f4b995e0504675463780ea0b54109868f0e1618dc328800300f91a0612686809e8705ec03a8051049a0b54109868b0e9e19f41518f4a9e1f1a2c3a7867d00a209347c24681814e0982328c07505aa3eac093464f849a375c6b3807505aa054c6c280a71dca32d4113813f04221a3c38586370cbe3ed2320c0750cde19ac39a87550d1a19647bf461f9e1e1a221a6cf430421040e081834d1bce388c6b68e071a7e092c0bd861f1b32029c3208cc1027e0a9c0848ef48c8335b430f8d99014e05ec059807304960a9c0f281091dea3dcc0bd824b00a2083c78f868b0d12141c3a787550c9e18ec079809708560d3c1af8e3e8c3f05ec05980730496014430f8cc1044e083c345874f0cfa0a9c7a5461f82f6092c02882a703ca3b8433f87350cfa19443a780f10d1604141078cff04463bfa1a6c34d1ad637747018d3700e60b5412b817b05563eba1a6c24d1dca3ecc7b18d691a6632e403980b305563ea404e805102ee077c01881c30d021c2c320861f0ca6025c00a80f7060e0d3421583591c293d8e126807502f63e747b18d149f6b01f400181269f3b05ec03a8051049a0aac7da82ab02f601d4028824d05aa3e741094fb5994e089c1078f9d9f3a1a2a7d9c24d1bae359c6968cb500ea0b54059822704221a3c385865f024e05047d6cf1719e93ea67898db89f3b1d3c33e8f4a9ee704ec11186209ec70b54109868b0e9e19f4028824d1f3e3d2e0f28ee09de301441558f4a8207040c7d442638146019432e820f0d121d5431d866b0d2e025c0b5826309620f442c783ed1c911976051805d005a38dc032822301160ec4724865d06d60dd47268e3f1c96110402e802d1ece38da32ecf93096e3bc224ac0731f59040e7ce8f731bba375c6168d671a5a) (ReplayFast.packedGroup 6 0x7940bd80a700ea1a5c111824b0c4204ec3a58f0f854e3bce0af8d148c3f1a2c153861e9cdb197c36a8d608cbf19f404b8f250cbe39b4084815f193539b60f2815f1d21197e792867d012e3b947bd811b03ce029c0bd80750cbe1a5c1118d1180823c3a684cf2d02d5197e0f38e6d014e05ec03a80510cbe1a5c67982230086021c045813b1de618a4688802d076234227bdcf7b1eff04247b64f7b83ca3dd63b18f6d82be2fea166c2cd0c013da6303858c9ecb3c2c7b1c2a70af11d9e11587669eaf14042e04f1984ee0b621a7c10702f6014402e86250c963be438a86131ef23c04183842b069e3c6233ecd670cfa375a7a7c6b30cf13d261868f4588820d627a0c021067d15ce2b98d609e7306040d94f338d7616ca793c48f091603cc7ab81289a23343c1df81631a213c9633e81e50ae53c867898cb29e3f088c0454f198a0e0d8466545738ae6025c36a8f191e2304347884f198daa19f404b8f158ec63c460af8d1e9e1f05340434ef5824e3d141094ee1830206da736c0a3049208945df45738cfa3b84736809d17b23c4c65985731e2e3222736c17b00ea39b45ec82270d2d3b8636a8ee518213b3e30f868a9d7f3c4c6c04ea98ec63552753c5df0c110b3633f868f059939b67898e6c9d231d8c64d4e6d82f601d43ae8697044e32ca726c2231c3b052c3104763854e1d6e3008eef0af119f633e87630eb5385637f863a98c31c04239476383d63c4c6d947498e02122c239467d8daa36140538763185a1d24053811b0eba36cc0218df319ea38541118e23005a37b470e811b014e09240b4866d0ce21a74132858f0cfa3cac032467d8086318433e4e238c52387609d80869c2b092403a82610d2e1a640028dfb9e5601726f9c13d005218a26d4c3b1011531861ba836b1bf637cc210850317830c341a0467d8cfa37e25dfc1790056083c7bd805c8ec71b546c280a70ec61d2665a813f044e092403a8749000a1a5a3b3c03102f201f47a0820e8ec7361405380390eba3a446d9475d80ea08943ae47619b661d7e01e80668ebb05e434b475b83e230b2188c313062217023abc05d1dd615e236ac155012d15ce1248225006a044e0bc8293041e066c33a868a812f025c36a81130ae635ac701875719791d663b285fc8eaf388c0bd875519f2094c16a82a104261a2c79781c303ba3c347d0475582820b022b9c1130daa3e742b98d691972362409f81e50eaa30e4013811b0c511d5665c8d891ad204fc32e8fa88ea71a2435fc7130975197612581df013a00c411887488ae71b541258113012e0a840bd8573194e089c32e820e8ae705ec12585730cbb1a2c79781e50385187e79786008ae7084c10782d5044e3302089c6d51dca044c71185731ad51266083857882273b9436a8097022635a461c84931b12197c67b811b0542381c05181e7049612640e180050c52017409d862d1db21a7411186808933381c05181e70cfe3be4337869502d21a0409d82231db1124e0a982b882db010c0a58f6c82271b541258ee5012e0a8403a817b0ea605b46278bbf178235b46cc81e70226180467f867b1dc63c74316820f0082046c32e416d82f6092c150816d03ce301416a861f04263c7435f416d82f601d412580510542180433d867f1dc63c7433786c30426083c16a8223180a358405184991eca338417d8d151e6e3b6409d816d092605846bc475382f6092c1508755189e079c300867b1dc63c74316820f04463bfc3a98cfe8eab0a847d0817b0496180433d8ee31e3a18b4109820f05aa088c6028eff19c21d4e08b8f7e8e9f1d3c10942c18162194215cc2b90b720b0236ac0970542359c6f38dd71bba0b5412986d5196a089c108868d0d86187a36acd671bce375c12982d5012e0a8417b86bf1e3a084c00786d5027604b23a8c1531a591d3e34686c305ed1976026865c8e9b0f2c78a474b814e3bd234bc2490d2d18de12986368e9301c478841b980a206e20e4c05103911d162f68f248e8301d479c461580a61852328c2530ca1083603a820c8e6f0934132473584ae3e02399c0471d51020603880808e6317cc799472b8bda3afa030c04d00c10176026805c80c70134031405f809a017a032c04d00c915162f785448a8717bc2a145418bde1502239c5f108e513e62e184f889f7170c27d412780e6049a0e1c0510385083e03a820e825301cc094435380a60d4a03ec07100f90e1603b838486a3014c1a8435780a60d5a1aac05306a904ae039812a838f01440e341cb80a2072a0e2c051038903de02780f681e7013c07940f5809e03d21c1c077070501fe038807e852b171c14a44158b8a105220cc5c50831105e2e2841688271714209421380ea084a2fec5ed0bf90b662f982d888ef17c423b44758be211d216ec5f305b90b6e2f982da8823171420845ff8bda17fa108c075042113f62e184fc89eb170c27a44f78b8613da393c7510e4d1bee3a886fa8db31d4436c46a98ea21aa2341c7510d051c6e3a8871a8d0f1d6c34346618eb6198200ac74f002919d63a786748c931d3c32447158ea63dd2309c7530c251b263a987328d771b2435d46a78d921a9a349c6c90d251a1636486848ccf1b2433347138e2a1c4a383c7150e0d1bfe38a86fe8de71c5437946e58e2a1b9236ec7150db9199638a86648e531d0439847238e821ca2371c7410dc5))) (q (q (ReplayFast.packedGroup 6 0x9b475485f90b1e16742bd8d588413058c6ab83cb077e3564754859d015b090c1364031812e00cc0188d6d015a3012095c25102f608ac107868b1e5e2ed4300410184a205ec0288101006a02bc32686530c8e3c7477180d3041e064c30040ad84a202b409d8ee5194e1d9c05acf971ac902b6128817b016a329c7cb8d65045602b205ac25102f63cec3108d65044602b60f0820f05463b3a018c09704a205ec03a8051006608242458031015a2e545cb8c4f18220b5432886370c82084c05a822f02d61a3478e8efb1d1e19e43a4812a815b09443b38dd704a21d9c7cb87611b0100c603c825102f604ec09f8f4b1822366401d82d504261a2c78586751de2347c0568f0d1f2e03840ee8d81051a00c4115819a89171d3c24587409bcf0774134448b84a21d9c2458dd79f2e3722245c25102f60b543aa8f5904261a2c797848a8e9f09440bd81410e9e18be3178cff1e1a07743b181531a7d18be128817b05aa084c3458f0b1e5e3bc4245c15319a63c340ee8f9f0c01082604b825102f601d402882090c5e375c6278c1105aa3d64320821317f605ac3468f1d1df63a3c095848b02c231aa6ebcdd719821d846574dd7806634b601c806a8c5f082404b862f0e83313c7ac87408c5f082404b862f19823d6432d462f829618ba621c763176b07740334649816219243198e931b910be6128817b05aa084c3458f2f188601b2104c033012e09440bd807500a22ed41048c4f05aa084c345868d1e3a3c2c3618e8f1de22fec0b08c6b077e0f2c6348c6d0b3a37742fc82f884133b941044cf982f60944107868b1e5e310e0ee8bb7854618025dac13b012e09440bd862f0e9f313c16a82130d163c2c778874182a62fea317c09704a205ec019862f19820b54109868b1e163bc432dc153193518be128817b1e761884111820f0d163c2c797815307ce3bc47cf8d2703c218021f3cf631a7d0846121812c84133c5c7a5412d827618840438c11008204f45f4412785aa0a8c3a740978066359c6eb8097185a04b465a82110e8233e46c283e704aa37fc04c8027176e2ed462186250c4e18ac7cd86310cde01f40b58223045e08241368127025619e42ce80b50e0237e425b847287cf00cc6b38097185a04b465a82110e82026467c8d85004e0134039862f0c4a189c31587150c6219bc03f816b073212c41e783e71bf118be3a08099004e0134039805d188607746ff8269044601f431787150796196a67cc1550421310e02e81dd1ea51d0609f81551b0908466b38dd7012e30b40968cb50132009c019821100ba07740f78db3047e09a2108cde705aa094c3128f31042608440bc82231b6618d60ff8268825b025c6168033025a07740f78f3f1b6504b60198097185a359c6eb812d1b0a028431a85731bce1d0401580291b6633d40a68f3a8e83028402e86250c56192c7cd866f02d6057c69680b31ef204a4244865b82c637f22b9c5730c4a017400180050ca115ce16a82531f363cc42b9800f042518d609d813d19ea0104191c243010d04b601980971bae359c191819d185a04b40a38cf5016200a4328857302ea05e432d8db30c92010c12080d3051a07fc0d7457385aa049a191c033012e375c6b3813b025a06760aa8de6825b30b479d8db30056094c16a812d0d163cac0318c43025a1a2c33a802b02f202c414981130e8206741118323010e01146f640978066025c31a85731acd1d8612982d51f5515ce65a81dd1bae3c3467a80b1028209bc3b08573013e167c6fc4635812e077422540979ace375c04b8d851dca32d40198cf9013604fc018822b00fa18d433781689bf705343104ddd8b1a162c27185529b830c241a8409782aa025a6c7c02f1bf515ce017822b0ae535ae1018f0c9a6f07f479f4cbd9c9a044a04bcdd71ace00cc6f38097196a32f467ccf971b6532f60bc87551f59025e6eb8d671bce00cc7cb8db3012e310e67a809d84863bfa04bc17904a602c401a86511ee6044a019c097013a32f40198c43023605546c740339bba33e40194cbd813a35ac7018ddd012e32f47d0876302be34da335c16b00fe18c43354cbd813a377465e8cf983ba07843af8dc0997b0274019ce031bba09447728cbd1f2a38ac0198f1700d233e401e8dc11bf708ac089467382821d9a319c0350526034a04ec097013a18cc3398c39023605546c4475d86220d02339c67d1b120424339467d8cfa1d2e0a98d328dab005c034467d820a19c678b8cf68c6719f404e81e51ad2025c36a8d890c6630e43388cb9004e04fc314467180a2092c03981e5014e3e94699874b1c360354338474b82c2387c1df8f5c8ce3029c3a5813b02d218a4338802d0d3a384413083b11e3d1d2e043808904460ec41308e110d3200b46fd46339b1235a40f2824b0c661a5e7b1867382be34ca32fcf4f05b118ce05386530c961a74334826102d2088c09d813f0c4232e230bcee518710ade15b82b10b810c9626e855281ab01cc02880250082010c022805d19ee36e47088627016205dc14986470ce6185c06a8325033915ce149807d01a61924319409d8cfa05ec2b98227013a01d40f286968ae719f404b865f194e07943a581550ae6046c7728c048e9719f432f8ca7012e1d2c73646e98dd20f7a3a5c0a703ca1d746b2804302f601d434b82230e9630147118d1119c1388e0148e228e97) (ReplayFast.packedGroup 6 0xb54058802904263bd4345813b1e563cbc00a8f3b060e36040f180631e020d1c2838d1280ff01b404b81e9006201b40488093012e054c03f80b10052022c3b18d3e811705ec02882d504261a2c7958f0b1e5e00540318ef11e020c1c1a3850706b6353a03fccff00fe334a036c0310126025c019806d180a022c653809f1aea08b405a8f1719c1022e0b48039012633840938bb51ac2022c6b68d371aca338401a80930226088c310813b02be34541538100824f34dc6b2803503c232f2045c08b024e329c7868f971aca08ac67c412782d2022a05acd8f0169022e6708f971aca0a8c14981e1059901b60188097006601b4093808b1e2e0c8a045c127011605a61218dfa824f049c0b4832397b2026c0aa8c10845b07747b8416982f60244049805102aa3d2c16080b11dea17cc16b81691f2e0be404d8b9b196600d409581130c8a08b47cd8ef90c2604a43008f0107ee174c26c8e8485f332bc6c78d8082d305a404d81e11e4105a60f08ebe824f34b4045c155182202a46348f7503ba07847b08c2280db01b4019809702f600c40498d6b00fb049c627406d812e05ec0188091012600cc036807d02d20be47a18cff1b3202c40548e491f2e37240f0803902f6014401a81130c66088c322808b1df2184c1d88f01060e38dc283835b061238fa17cc2c101621944660809b1b310b06675809b191105a604b817b006600c4049806d00fa05a47cb825d01aa02c432881e11b9109761208cff1982363c6e4424182f605aa0b4c17b00720be467f86490d163934107407d989e0b045f4406d827601f40368f4b1e76035409e848a81ab0784679406d80fa077409d817b0e9e03545ec8cc100da078401e812c81ab077479d844b03c2308a03ec24101aa3e5c03e40d582f605ac0b4407d82761d3c03e815301a909060bd8c4f02d70b541518ecf0425035632080d51d2200d43108223022505a667f813d1b3103566278bfb00ff0aac3ad407d8c5e2fa2018c0310066025c0b5807d1ad207a406a8cb9004e01fa06ac16919ee05340f48d6901aa0c8a117c3f308e505a66b481e9005201fe02e86250c961a5a03ec16b006235a45dd809700660974703825703d20a8c7d2822f1a6636e40ff807f04ae07a4151822f1b722eec12e80b10052017431286271f363be431881c302ea05a465c814100f905a60f4802900ba189c32380b101aa090479d81af02760a34069407f99ee05a465c802700ba18943138f9b1df218c40e1800f069201f603e81291d0201fa1a4c13f02a636220b4c25703d20a8c1178db904823cec77f813b1b1218a40b480050cda3cbc0e1422f82ee3dbc77481c282d700c404b8033187205ac61c8d690c2e32e41018269045e0bb4436422f82823c3467b416b83c23e5c6dc412b816218ca018c097006600c4095816b0692329c0f48027174a2e8c178825102f601743128ef91e621804109820f04f20b6c1178f4e869307a40b583490c4a3dbc6b281ff1e7d0d2677c8f0f0c0105ae0f4816b02aa05ec1288349041e057c1a7418383060a521a7c223069e18d4320434f84a201d4015822b193632bc059834e82d705540f4825102d618940af817b1e62083c111864b079e34446f9857a879f3e9468f416b83d23dbc1e78f3f02d50f3e0ff816b82be1902095c0310256025c0b58d6d03d2329c013805d0c4a3be45db416b9ada05ac6b081e904a205ec15186010cf619fc7718f1d0cde18b4107816900ba088c09d8025010d05ae6b6825102f607a415186010cf63b8c78e862d041e017411180291dfe3382095c031012e07a4095412d99661d54679412b8066025c018812d04a205ec03a805102560d2410982d51982009c02e86250c4e18ac38a86310cde054c6cc813f00fe05ac1cc84b1079e39242cf83ea8693094403a80510d163c747958f2f1d1e01740328f01005a009c1a4850719923a34665412b8066025c018812d04a2123c09581531b3237cc6888cfe891f09440bd807500a20b542b9821302761a2c78e8f3b1e563cbc7478f6f00ba0194780802d0692141c6e78e8d1ba104b6128817b091e34fc16a8573042604ec3458f2b1ede017469380270259123e1288fa4825b3cec64d412b844609045df8dc88063025c0198031025a3014779848f0255187e1e583bf1af616746ba4619854e03c2247c1e1016904ae128807500a204ac0aa8d61054e180433f8ee31d4a19bc79b80f502d6123c0b18d78825709440bd813b0c32329c0aa8d610286338401d82a70c0204ac33d8d651e3a07f4104461984a205ec31082230c3e083a096c12d1eda09440bd807500a23d8c3b1864d1d4a077478e8f91041e088c135859b0b3e31b41e08c68825b04b40af86188c6f005c033461982aa094431b876702c618647898d268c333e5c059825100ea36046ea8f630c323c9c3258ef68c831d8c693463780f204fc7a58d1f0076310a2bdcf6319a504b60aa815f025908462c0855084133d6c107412d825a3a440f08f97196504b6104812d0af634dc108457b8af6094403a81630c6e18640598f2702d63d94336463783c234dc6ea457b9a6e122e0f08d80825b09440bd813b025a3cec111820f0d163c2c7b1821183c2349a104c25102f601d402882110ec6347c0b18d5704123c6c79b8f911e5e3d54358866f0c02084c107816b05420b4c11184b7060a)) (q (ReplayFast.packedGroup 6 0x171413c82f30cb52efe6f782a71a992ef60ca84fc9777134c2e18e84976f2edc64e839b19312ede1ce839f1a992ed61ec8752974b189c25e4ba388de17aa5cdc46b05512e5e1798494972b18ec48ec6f308212446379863a8bff15ac2ff47678e3a1a8a3b1c22b044a32ea3b0ccb1044e36ea3aac4630ea30fcc209474f87e2116420946f58d4e1bd23a5c3fb09051d26013805c8a27144c2e047418cae188c2c946b98e521ae2366c6570e3a13d234bc7290a8519d63b285fe8cb717cc32d46738ce619d2346cd010282330a339c67319ca050465446758cea356a345c48d08e919f631186568cf705e420845a18b02168233bc7190d0e169c27b467599b6050c6504673827a04fc6414671830a0752336ceeb01e11986491891d0652244232fc5a30b5a10d232dc55d0416197a32cc18b031a1702328c17d03ea0752326c0b30c3d192607583968c8f01dc1e187148c8b095c78d410f821e03d2320c5cb0bfd18fe00f86131cee038a31cc55f091504ae200812a8c6b135427d463380961d72318c39d07363212035c06b06a118be646810f18e918a602380e68c4f1c4c34440af815e02cc63b461f809e3c1a30bc04b0045184e27285e50b8115ee0ea85738032019a26cc44106bd1256105856f1c19123e1528d2e8917134c27b447787e2115420943f78a1a0fae384871687cf134c30d434f87e20d3a1e7c4bd075f1c4c3b7434f88aa098c20986ef0ed503ae200847e81cb03ac00b80e486931984387434787f6108a1a1c5c30cad0cee18a835a8647108c183c5b70bd50bf638d872e85f30cec00d8342859b195c3118596858301141d7830f06790aa62ec85ea84bb123425e424187f6109211fc6ed0e3213d42d68410845b0fec21342138b321532107c3fb066a109a104c5e708a107fe2f382bc83fb0fe421241af84f60a7a0cec38b0905066e19a850482f7104c0bcc6f30d1105ae37786b682d30e2c23e414b8cca1a22096c70f097504ae099847e82531c143778412824f036c213411389c2137c0114101879a12ea06ac3fb08f902d619083b2816319e413b86b305b902b61f98476813f005c0d7409d8e4618e204bc0450111024e1c98397061e0ee2048c3530d9a018203fc4e30a9901f6016836706a601ae366805e80c7018c71983731c51018e1b3836d1c5d00e6200847c806b07fc7af4033807e01aa014c2ab01e1005600a8029006630e401a811b1b1100d60198c39021a1d2a019c67d1b1204543384029802a00cc0148063006a028404c80391ac204340568d1f02be366201cc039013a043432d403982a6027a01ac063006a00e46028d610136025a01cc03500c600a400a803300723c5c05a403984a202c47cb806f00d2077401c82c10126026c17c4035806a01f478b8c0480fb01fc01ac02904a200cc03e8c0519c23e5c01a407d805200cc0aa825100fa3e5c034803900de077412e407f8052055478b807c80c70054048806300fe046c6b0407f80c6024400a807f002a00a40488063023602b46cc40d389d6196203fc11b1e21018e0488029002a00cc06980631aea05540a981571ada34546bc810f00fe35dc30f8fb080c7018c0aa8d6c80c7055c6bc83bf00c601fe128817b00a201d41558f371dc63d5403f860081a7055400a80290122054c056810d1a7d02b60f480ac813f043408b8cd2812300a400a8091013e301405acc111efe01f2058cc11022a2fa204fc0330052005478b809e815b0944120409f813e358408a8ce0813f3e5c1288ee51e96024c3b38cf3022a3602049cc89022a32ba048c029002a00cc0488f17180a09440bd805100ea05540a98157189e2fec63582d501660aac17e849481230244602815500f90246048809319c1025e7728ca681270414031407d84a205ec03e40359aca00d40f081131b1e088c70e8ca681233e5c772815504a2097406a8091198219cc6e4409182f60784096407f83ba0822014c015005230b403f811b1b09022e18c83170b8101fe00a8029185a04343a840299e2e00a2018c2eb01c500a600a8cf5005204546c2402980663e5c6d98cf51ace05e47728cb50eaa067200ac033006200540148c39014a026470d8cb90b3e02b2036c2ab1de23bbc0e14029802a00c40488093012e00cc0148d8900da026c0b48cb880db36246b48bbb177a014467b8f97016204f46dc8177006a04ac3228f9b1df2184c31f812907ee07840bb81c3038a136413c82a305523ccc16c40299e2e025c00a806d02aa00a2036c1e11f5100a600a8d69005232e467b8141005e00c4049809700661d2c70380b105563bc432686530c8e3b8c06981c3051a05d40bb8db903fa00f411f81ae80533c5c0198097002a00a46b48cf71a6e36e401a8293029605dc0a986211a66088c0368f62805307840148db880db066c33b86528053052c79d40158062025c019806d0142026400a8d61194e00a404e8ce0805307a40aa8d6d0052018e0a98d1480530aac05786011dde03c200ac03100da02640508093012e0054657802902aa3302014c1e904810056018806d0142025c019801503d200a404e8f1480530054018806d0142025c0bd8093005205ac6cc402982f63bfc111820f0d163c2c797860102a63e7c1f34015806201b404b801503d202840aa8f14802b00c403680a1012e05ec048809300a200cc03f8d9919d6) (ReplayFast.packedGroup 6 0x12cc72884b91b3d12ce25a84b31b353f166ce8e4f096e39527e1cfc3058e0b2c4764fc38fb60b143d14fc1872e0eda7dfc9e7058e201a73dc6790e0239ea7dec30f07213eee2488a8c9ccf0f5c7334efb87ea3bea5b7c5ed0be22dba7cdc5f11f353ee624884ba9f6f12447644985869634b2226c3f9089926064c285630abe26024c2cb8b0ace26125a8c48d16a13ed674f8ca89f6722b40b3881091af06640cb88d6889b11a42264f9d891a3e72273c5e509ce17025aac49716a9330e1fd842304820c3c6614fb186420324213472f8e5e1c9c2864faf87f6012c02384269f5b0f5452d4fab8ace1a1a7d4c91d19513e9e1958caf123b247438f4fa58332065c4694acf865a0cac5674fa1819e104a4acc56712b13e7e230832b08213e762bb85cb0bf93e6e1f9867a9d0b0a447424eb78c9e3adc38d8f93852a16bc27b4f8f819a1f627c5c433191d3cce799871e9f0b12442fe4137826e0c0423f8f838b6e18327c0c4d70aee38527bfc5e5057d19ee2e2867a9ef717147bd86888f17033c3c54f7d85961eba7bdc6f31b913dd61f184cc9e7f3cfc4d34f738baa18227b6c043011d332618d8cc89ecb048c23f4f4b8ab23d2a7aec559065a3d727b0c4d70aee15027aec4d50bde3d627adc32d1ab53d66327871b1ab53d56353829492d73d542b3856512d53d564c0856916553d2e2ae855b12d13d0e3b382949e771c7c39086a70de63cec14a4f3f8aee268279dc5b1082d3cce37984189e630c742764f2d824603aa793c2ff0bc21832792c17908313c861968cf89e3f12445d24f15862a0e42788ce4f1c860d8c71d4f0f8bde13542ac8f0b9d3e13da65ac5ef09aa156465a4f078bbe1702780c5d70a553bee24b84729def059c3134dfd9bfa22925a8c49116a1049e19b81269deb1cbc38d8ca89de7007c00d80e69dd3006c0da4ecf8806008a383c7070ede17f2226c5d908993afe20b8ea98de61c7a74dc22100420e5a749c4d30abe1b32748c3db0c4d3a0622982a89cdb1cec2c94e4d8b9615c42fe4e49969615c45a24e3f92160b144f74b0d8ade15dc5864e3384ae37b25bdc56f0aee2dea715c56f0aee2d1a3cdc0d1019e1e6a711ce9d0b81387e20285c09c3b101407d82089c37034406787889c2f012c1a04b498ada2d2270ac34b0a15244613b89109c270cac7574d899b122c42708c3590a55381e22985ea87cf17441f34e0383561412320c5710c8137fe401834b101537f60b388089bf717b41664df988c2115452e4df3830a0882684c5d50c1902c62f980b081370284684402f813600ba696c5cb1a59001e05280069bdb07a47d3432f86160cba3b0c7630ec11916028864480db095c0364caf8ab232ba106c25304191cde05387368c6b156431a4c238aae308a040c099010130ee70b8e1306ce30ea1c9c39307220fec18784269baf14240094dd587b212ea6e8c5ed0cad373e14182ba9b93033c3a74db9832a159c2454db382fa075a6d2c55f09e9368e775805e8d03089434046158a961622009c0130c2936660bb81e1038535be25380ea81d3011c0744b359ade2cd42b0855f16552cd66b78b8b0aca2cd26b7c5570ab61564596468d8d1a35ba5eec11917b9363e6c48f7d161d36262b8856f16153616196832b121d36062af84fd1af72fec2ca4d7982ee095c0e14d7780763a6a6bac3fb08fd35b627380229ad7146c1ad4d69830a086a6b3c4e9071215326b2c17d03b50fde26986390ae20fda66bcecd03a92fb65f6810d19ad358600d83589ab7159427a4d5987e61042335c70f097d00be017866a837305dc0dc46278c4e12fa6abc40b0b81353e21980f29a7f0cac22b8e5a9a6f0fc4675466b828619aa699c5bb084d304e6068c1306c6303a697c36317f934260838d0900b934b62b8850a9a4f16fc2dc84509a3f028c0f3824b0e2a187c312800300b934561b28c408373077c0dc4c698db60df25edcc69073e2f6a32fc65f0a1532b66d1836b1b49329626a855909ed2f8626984f497bf095c7c145a58b4a357c0a08cac8b4b050c09e8ca4886b16c42d28434979f0e2c2a64bcd979a2f845e5813f17bd2f365e68bcf028230025e6c143027a2f32689c1990ace13f2048c29309f1004e009800501212ef62b38bbc9a230fc47624d018abe2e9267fc0cf083133e61f8841080fb0c2403e4bef82222fba67bc10917b933d65f7810517c1333608d8117021a333207bc1cb1dde03da35fc6a10d7e1dba679c1b505d206ca096cc6d025933ae2e88e151d891b86101806e86a300640e940078c561b441b58351000e017a0dcc24b0371185630a81c48d970884172821a870705dc12c81c4865f0eec1cd8383065e1b2c3704ce18a46194266dc30f071d334e76681d2999702cc07b4cc9863a1702661c049067d330619c80470a0932f62a38cbb863a0e4265ac6570e521502049c0930769220609182da8fa71f4c4408793019e2302440c0cb01a220c23e9c7d3110203344dd45838b0632ce2ee86089963179c2e04c9d8aca3272657c32b1953135427a4ca1880211f419d8450993b0ca427a4c9987f613140a8847e98db157c2308c6b865608fa207c5ad081e13ea627c73b0b2d310e0bf832498730e2c1db4c2d8ad201ec1d4c6570dc60ea2611c56d09ae1502608c11b024212fa602c045011d2fee38d873c97d31a1c2d484128cb7)))) (q (q (q (ReplayFast.packedGroup 6 0xabc0e950b38082023a858c3350845387e70f8022a15f16147b950ad8abe07bc0f89007a00e13f284fc5df095a183279ad09d03da427a6adcf7302c63aea350c5cd1e6a1a82630c3f309aa0cb46ad838118c142ae02484229d7333e41f88eb89d630bcc13c82d88f9b17142e387cc8c2b166c30a4dd7817202f423f4d5d8ae2172c7584cab87c60eca50ecabb143a0bcc4f54ca38792375a321c0a90c8505062e28686827b328c0a0813d1955328e65181431ab9337e66f8c86a153337409f8ce699bf33a409f8cdea13b00ac84e4bff8212046c08f8bfea14f007407050a581760382851c51d03a9428632c8218a13f3dac130509d83da017284dc5630abe258a84cc431102d425e00b909699ef09e416d4165822a05946668cf6993f01d40398c9ea12f007c19f4fc58042007c14583109e8f3d1c0784de5854e3792259c4b31f8942560c281d28dab1b5407f5093862a0d82848c491113f200c0b3889e9f673ecc556457f879615fa847c49f08fd423605b80fea117122425e5089809606da65dc5bb1976120a736c56f1cda3292843c3d70652164c5fd8d5a87ef0fdc1518f22813b0274285508587da0ee2841c7230ed942061c6847c9e47190479186389dbf02ac1df8ede8073129c01c46978b861a5a77bc5f31ded18f6026863ca0ff3b340eb418d843a08640c6854ca0fb16042a7507b8dda1b5a1a6c125069941e613b82da9ecb3d940a24de5854a379283bc0d1083141d620084a708a13de62f982770c353a6e29381d487ef172c1fb45418ab215022a5c54b1d3532a62ac8ca8949317b45244a578bda295a31fc0210c7d1d3612d874c9a03170c6804f03809e3c0a0e2c2a31af101ae1b8802d00bd001633f862b00ba00140e24007820e001c1b58ea51ef20044001806aa0e701cc3264fab8b863eaa33bc5c30ced41c60248ead01c50cf6024833ca0df1294266466387e6033420986631d8d41b624f84cca0d71234395414f808a01240a750698a9e3a0c2954e1f92fe387a833c5bd0b6a0af2832c4870995418e02480e6a0c305540a74fe78bce3f9a82fc4910ea53b561e68ed48467082c1194db7893a03aa52bc5f30bde295a524c5f10be6292265bc33307fa109a3b0c7611c0232dc1188db6a0bb0fc45704b3b82622cea658c40119612fb65f68117020a2ffa04fc01d013d416e1878022a0b30c6c1c74f519ea20afa82bc56b0a9d4156219864c8f4309ec65842d585aa1e82718c9e5091a279a716cc451c5a0d9c7185053881204c41c88482825f04bc23f5051953635645405049a09223b2827c2bf01821702792c5c51e49387e2f38e1ea09b08642a94da984fe0a04011497f850a41324bcc0451b511126224843f0b8125ce4bf8979091225ca826c2870045412e620843317e5412617988f09a3f014468f504787aa12fa79fcf3f134541162f38405050e1702821c3f5092e3b12058c5c7016141061eb8e709faf279c7eb8806a017402c4248497107920ae6fc882aa07f21442448846a07b284c17989e081fb03f410446a98d521daa81dcfc311c102ee05d80bd0b812fa62e28be8a06f0b2c4084b3b881211fa56fcadf206e119422b884695bf2cec41c845f15bd40e681d903908ca115c401503b94fa296c22f8800a0731ff422c8a5ca06f2bac22c8822a06b101c1c850338ade3ac23a3c3ef0e8d35361958fb49a9335345fb836b1a9140c61838424a05f0c341ae454189aa15025a9c3f307e22d4a493c3f1124d40b62f685ef169940ae1f983f1151940a61fa861a9c2b15b470a4e6d8e3239b26c0c32b1b013f8e7f18678a04f173479a85fca04b3b9c31c5023865a0cac56350218ada3c3a73dc5ef1cf5407e2f185c11adb13946b6501d8662109a80dc02103653cd679a8436a03316c423a501781da0ae27e8c4871fa140260cf81a70045184e2b78f0e8807100c3094f0f8ace170c34386791e1e1cec3858595044a402277acef520113b760558591049e3b7280ac32d06562b4234dc32d0d35318663087168d370cac564449b9f221a6c24d4fd78592240a5bdcb7b1fae2e0a7e3c32d08aa3f1a096c4610259404e02d8f4b1779404636e871ea01f11a40fe43cf879e1a82313c3d90c4d26064c085570aba15644c1500d891a12445a9500b891a124441d4fbb891a3eea804c4d50a853ed62f78fb4a00f2fec2cb500586563e6a096c3db02591a5e32b84d50d2d2e8e2ea8ba29fbf0b243e44fcf8042102a3a5cfdf1f9d04ce099874a847f08fc801c6d706f93d2e38f86dd06f925ae7a5896aa0031c0438b4fff81160d827fec5c31e1d3fee1968d591ff33aa427e4ff7865a3ea27fac3d7074d2b4e02080e6905720ac569845d10293f867f08ae308b220627e9c4531fa53fce2b584871ee53fc606080fe9fdf1d0c25d4fed84be23f27f5c4031e0d3fa612f85949fcf100c2e04fe58e72164a7f1c70108e93f8622b8465107920ae22d846710553f7e38286ef1ab13f762488e4c8e871c4c3a14fdb87b20f5456e4fd98e121ce27ebc56d16f93f5612f890297d312ec38786ed17d13f4e24384ba9fa315ac3044755819e1d527e7c3f308e93f3600c802106792dbe2f78b6e8d170fcc345412b894e04aa7e5c3db04be0b327e4c25f04653f1e1f8867a935b135c2b685428f9f1f3c3e5845d13591f3e233845b0f9d12d608484368967) (ReplayFast.packedGroup 6 0x57c0ac816102a6320c63b8c8f18f2096c2fd8073014201f47478f37190a3c74358857d0b1e00440e9909502ea31fc106822304be09ac640401183a207bc15980f907be31ea006c51d1922148c64383c9179601640068c8f02ae004202ccbcb03a605f40e34011863631e2006cc870866324428382a101ea195436382fb06ae016400680111e06093c12a8c8118de31fa0f6cbcb02fa31ec01581ed0932320c0aa815f02b6058c63c8c75015e323c050842f00ba3bac0794499979605f40f6818518fe061c178849918f2054463b82d585c20b5224cc18518fe2f2c0be81ed18f600ac050805d0c5a1a741e2c681078907b663d81ed078b3d4c640411f82a6047c63c411d991a18bc08e815318f10e1608d8c7902a60e0e0868c7486c331d40a9811b18f10d561e483cb078a321c647847919110d4e3a68c8085f710cc1aa41cf8542074c84a81d902fa31fc63d807504aa0d4c17d81cf17950d4e1528c82863707745e581c706172f2c050817d19c2194464385070a3a32441e4807d190a012c2818cf28613126463b40b3816601cc1528f0285f705540b18c791106323a0e7c1cf0ae50b462a7831a83ef1474215802106c2321c2198163191d00ce0198383191500ce0198c85001e31e415a8c83054202a40fb852305a20d8c64341f783ee3e340ea42d18a0e148c28e8c871922014c1de830904b60d4c36886cf0d863c6c17d80730bf6146463b41c783de31ea0bbc3bb06160e12078c1f9190102ae0078c790152042407885070a1232440558c8902c6323c0ad843318ee01cc3ad864d18fe092c30a8c8081e305dc0e385270cfd01b61018f70809f003c63c810900a60a940278c8b077a02a40e18c7d01e207740f58c810066019c642801906120d8c0ea85070a3a0d4c64886d10d8e096c752806d0c8503c60078c7902120a9416880f08a4f003c63c81091d4a03c607a80f10866146405741c3854a05dc0f08257038619fc7978ea51e3601b600480f0809f0a940078c790212013c63e817703c2095c0e1806d0cfe31dc75280f5086614660ae8c8e809f1464152800f18f20bc40c880ed0642013c0d7906703f60e0c640824d0a0a32040f588e10ee606440298e7b120a06641238f090ce20f2428e8c90870707ec7b8404f992632040f581fb11d9003e0278c8702aa003c641404f809e31f40fd857b0036019a132c01b00d1013e03781551906080c64082a302a6013c63a400f870631f4007806e8397366463d41c58676322207bc08b06b5013e126804f1796028c6f6810d03e231f478286c50d3a0bec17b826104ca17e416982230b1e3a0c63f80750c3a15d464885270b19013e0ab8f1300d201bc6478c7b003603dc360804e81ef07747978d7903f631f2027c24d05f617ec6b58c90801f3c4c63d81dd038a19fc75282a302a2054c651861718ed002e02782ab00163c6c7948f2f001e072a005c009001603da30bcccb18e90f861df83e08af7148c1ad43df8622185a055cc5f0152014c1dd80770dc232042bd8f1b077602a402980770af602ac64784b70e2a1b9c1ef40ab81563c4c63d40ab8af6014c03b83bb01521c5434a8f2f015607ac47c40ab8af607740fd80ab18fa32440e281b904ca320c283858f1ed115ee124824b049e31fc63e8c91030a07ec85143df877a0f7c7ca863085a3194c35782d08a3332140fd8ed087070e0c648851d03f615ea1c1c6e1190201a47ca8c85194600f463d81df18fa07ec03741df83be146428486d31dc60e0a68dc6e11901328e0a98c7502ae3e2a030c0a500c1325e0be8cf298bf0dac1b18bcb1f2a3212055cc5f01562f2a649c1f706a30d440334c6f847609a2474c3ab1f7902ae12780ab03ba0dac6518c7d0b2207d463d802b11d2018262fc24f0b22077405581fb040231f463d850907063cbc34c82648a33142418483c906ad0b7e16f82ed0431144e28c8512982b305462f836b1cbd30561b1836718dd29162f78a4497df27a41798a1a92bb111421e85c0926b24e44a082f312b921d643a8c15021a348243ac12117dd089e113822b044a325a113cc93044e3492438c79b10711ea63d4893510ea033c43849358196033449a47a98f6a1e0c06887a8948b17c42f98a449a1f046c0868d1a873f3e3c687839f19153e3e1d0839b19113a6e74d852700420d8277ec3cb0e29221e15e815b018d220e1e58efc875b0eb478a47958f2a230c06788828f371e6c7c7888688e7431c3d1412987e604a423950c79206059c4364e7b91c23e944824cf58aca257a0b2cccd02ca33d26eec01900420d022adc55b1cf5337e1ec84be996b0fcc0668412986b170c65a4bd39bba15422d2c5a519bd2f465e98c3517a208945ea4c35844e08ac60e4c1b88420d025e9cbd3183608c461a50c58042007c1454d33866a34cc0cd50c3880e42e27b5c8ab115a19044534e038672380a7a6c4e10342066a4e8c4531d3124de2538ea6925b0a9c7a340819e9a02023e2c7c50fbe03443c248e99ed6099246bc8e913a2065449b419391ae25ec0c9892c9dcf0eb41f443b19dce13d204bc3b1012d43060ed8204a07f134c3664fb58ab23ed2805d00b207e215a85fc5cf0bda0bcc33a50bd89c616142a742af8a56334c15785c088f31104081431b863611e41cb50bb87f642e624190b782ba11f285acecd21693d0600c8f40a16b)) (q (ReplayFast.packedGroup 6 0x320c005842b06b1000601a8c79000a322c016800d18fa000c0398001001231dc0ac815b18ea320c0838da30051000e01a8c79000a322c0168007190e003463e80031922146c7468c85004a095c128824b190631fc640816300b21854647806b073e12dc3744025800a322c0168013001a3e2463e4003800a322c0168013000e321c0068c7d00a20e1412c8f1b1f0e3cac0f1806b00be31ec642802500060c342818359178210ac0fe861f088e31d201ac005191600b40068c7d001e054c0aa8bcb18ea38cc641402d814a02a402640138a0e004c5e58007190e09941ad40138a0e001c643800d18fa004c1ad833b061a32246428077005a07a431e4013801a31f412b81c1037a320c02c806500f9001e0068c7d000e31d40af8c8304ae0014645815318f202a401a8bcb06d60ef40098509009e3242009c1e90025013e0028c8b000e31d40a98c790152056463b8073001a31f4028815f1906095c0b08c8f006a2f2c1b583e10b1e141c684858c806b003463e8051000a322c0038c7502a631e405483bd02b231dc039815f1906095c78d8f2f0d9e013c03482a1007e1b54642842b06c63702003c00519160ef40068c7d00a200d463c80a9000e10cc647816302ba320c63b80af04ae0aac0398f1b1e063cbc0838bcb009f003463e8f1300de31ec0ee8d78800f0014645803518f202a41de804f1906056c63b8007021241ca003c00d18fa092c640804f19060014645803518f20ef405480071796003463e8f9718f6078415380aa809f0014645803518f20ef4054800717963c4c0278c7a806b001464583bd001a31f4007815102ae05545e58c77191e320c05284330e6900160028bcb001e31e40068c7d00da320412580a7000a2f2c7898c7b001e31e40068c7d006a042463a815f02b205840508c8318ee323c79780730056191201ac00d18fa02cc647802b00ba01cc0048c7702b2056c63a8c83006a0aac05140b38166058463a40b382ba31dc0b18c83001a31f41558ef101473bbc051402b878e00ac64340a3801a31f40028bcb1e26072a02ec00517963c4c63d800d18fa01447c88f371d4a3b8c050805d18e902860068c7d02be320c1518d9880bb00145e58f1318f6003463e8051006a02bc0ad81c3190500d6006861918f900160068c7d000a320c0af815b00b231d463b80351d4a3d8a01ac0051906058c647805902b6055463c80a1006a321c0158c7700e6003463e80510c563dbc63d805d1f2100ae1e583c3192200ac644405d801a31f4128824b016500d60028c8302b631dc039815518f202840b18c8f02be31d40578059001a31f41e384331a9e347c82a8ea5190209443158c7f1ede00d463d4005801a31f412b805d18ea05640b0815318ee323c63c80730142028c0028c810b3e03c4334816f09620fb2078c00d18fa0144323871519120f2c1e38c91190e00ae18a8d6a800b028c02e8c7502a631e4050815918ee01cc0b08c8f001a31f40f3800502de12c41f6800d18fa095c028858f0b321cdc6488efd0d290016051805d18ea054c63c80a102b231dc0398161191e003463e825700a219a43378715000a0f1c283802b190d028e1b0805d870a003463e82ab04ae028c02e8c79014237b2051c00d18fa194c77181e9001a31f41558bdf1af218040518c7b016731fc6408035847200d2032ceeb00c901660aa815f18f2041c63a403d8cb20882015c3c303890036006802b18f2003c0a98383179500ae01e802b0236003601e80f1001a029c051804d98f2003c5e5400d807a003434c8f2b016600ae0fd8bca801b00ac01e800d009a321c0fa8c7b0a4639d463f82491eed013602c80f30c9600f400680f51906093413081f5044609345e580f30d921af40158c7b009a08941528c7f18ea061473a821b02c2141c28e853d191e32442fd857e81eb057c0ad816318ea02bc6a78c8e81e718940598059179502ce01e81f903ea320463d80a3213900ae01e81f5007a31ec01580f080bb054c0a88c750af231da015c059179600ac150800d0146017431286bd0c9601f40268c8280fb05540af815b18f20c2463a404d8146093479a82f704460894026405983f600f2026cc7f05a63a0a01ec03d00de2f2a01ec03d02a631e408d800d0f4500f60068c7500fa324403781cf18ea00345e5838500b202840268c8d007a043c752862b00ca01741b6802b190e338463d407da14600640338c75179601f45e58c75020e01340f68c8c80fb043402ccc7902aa320c0ab8c8f02a231dc02c81d503a6428c28382a1192215e41e5825b0ca602cc35880a306a5016663c81551906054463b800d030e061416a8c7e809b2f2c00680a1020e013464890a302fa061463d8c7f00560174312862d0c961a7402c83c5190501660ad81f7015e03ca026cbcb020e0d54026802b061631ea026c107001a073c050804d00ba0024336404d870a013400680a1039e1d5c76d8c7704b6056c641403d979610ac0068c8d023a10bc2188c8f190e05740ab8e9b18ee31e464880a119c2073c3ab802b18f500ce6b08066801b077403e800d06a2077403e800d00b231d4033803d18f607ac0198c8080fb077403e8bcb00ce00f463d81eb1a3501f61b0805983ba00445e5810d001900460ee806e801b2f2c0068651038d00365e5804d0a0e147429185211922321c1e4800d18ea) (ReplayFast.packedGroup 6 0x19bc154862f0bb232842988fc28cdf0ba417282a90cda12743378fc28ce303443c4466f890e114c29c866f1582157c29b8ab48cdf0bcc395876f0e260b1c7df880f1d961ff2336c9d7131a0b1c3f646698cd2225406787868cd3034406587f08cc327a42ac89ec8cbf10042538d6f0bbe113e0ac844e8cab121c79646539566156455e46438c8621742ac88648c87157c2ab885a8c7b0884123451b83f237cc12343a585da0ba470190a48747146c55442c1845218f4299856107320ba41d182c113490e8e235865285830b942b0863d14423a042ec8401055218bc29685371942121c544856105da38fc16985bd21720b0406780d10f310b06176817305d203942b08643074a1bb4328870f032214141608ed1000205941d184bb10a9194e24e839c8ca3106437a82f68c9b1bd414a464b894e35bc2ef864782b61832322c62f1941190e20c83a586420e942828245000118f62b0856505d22acc29c8631933e202416589048c5f110c0ac80ea8c5b2fbc55a46258b0224da30fc55f217d030e06181388c3b125c55643578b960d5a30cc2c51fbd185e2e68f84870f0e1c86142338aba08ca0bbc55f1ab9051e1cd81768113051c044461580e2327a309c5c517290a1e143904e8c2315647fb46058bde3c3a2fdc5ed0c250f061e08edc8b6715647d4457f8bae38422bec5ef204115ee2b28ffa8af3156477a4137895604da273c28509cd15d65708af709222bb22b9c0471d8114a607080e500920d1a032c065182a0db41b4836518b90196032852906e60dbc63145299cb20dd462c406580ca396a293c46d099114962da85bd1ffd146e4068167115114668088e728a23124435f45078d0e0f6c38787411fa212ea25ccc9d06523d2a10dc34b043512662b08bb481eb158407a44798376143a1f0c5c502f50f46236842487870cac1e18e12879704947f143c986c60ef2057c5c5015d0f1e2b1864e878b170c26985651d3e32721e1cea909e90efe1fe80ab20390ef6269850a80cb019473143bb87f63ebc79c43ab893e3dca1cfc5631f910e761f484c8870b0be4022c341008a0ed21c1c4f70ece0bda1b0c55912b10d5e26b85770a190d56452855f11550d4e255848108fa056c2db8610846f01ec3488236820f097c083407f8b0a01fa1a8c5e106060aea1a4c5c30b8a2b6218dc38b217210240718049008230e2186c4d31c9a420c696430b8b1a1532184c57100c10bee4158fe115ae20bc22f8b3883db10840f642278092306a0f3c1e7044e325210bd0c50115063e10b818e85ef09dc14a42d582c23422169ccd7057d0ace763834921150aae2db841d0bd50a960b9816484d7129c200816884cb1c9c69642618ace066438c869f1f25096e02785bb0339060e2e38463019e096c2e380cf0305096e2d8817a84ab11547904251a02a2b741948b20849f032c067889c8497134c2e885b28493116c2448752847315646a642318a3a076210dc5d10dee1c2432f420d8ed21ad4381901905b507f685b813883ef31741ce8c5a838f2edc6a541c38386071c48f41ed80923bcc1a041e780f2089c69182311a61073e3fe82c913b9072e04583588393006400e80e2838f19840e18327122d0716024875c8387361433041c18f2a070406680d10fa9070641980cb137906f6022875c83731774306418585e629aa02ec20b00b905d605e8ece82df150c35c82d8829742dc7d1412f82963b1a044c0410111047e250812e823b008410c410f87160842085c01d002e06ca083c5630ae235ec6dc40f587b2164a079c5590d2d03c62c0860a81670cdc21340af819a05ea055c01f00360382054c0a9019a033c44240a9918a032c4df40a78a460cea051c0a319aa045c5fe40a3820a04345f540a189122d8a04acb67201a2dc203ec5b70b7e0af2036c34b0a2101ae7b084d70e5d019660a837118c901862af84d30b262fec27a405f97fe21d202ec557135901662b6859280a3082c758404f8716154a026c087076d00d62de85b5057500ce5f6811102422f72016c7db10220bcc3f6402b82b64182014c17d07bd009628d835e80270eac1f4400f86d60182006c4dd0a09002e2a3800988fe0e5a003c5250a521702002c2e51ad20b82001c6050a921702000c00d18fa0014645802d000200245e5800f18f2000c647816102c6057463a8c8318ee02bc12b82ab00e6001c78183d11e8d001e0018c8f02c231d40048bcb001e31e40038c87021601a4646801b1e89000e0048bcb000a322c0168007190e003463e83bf1e2601a463d801b06b6141c00181b91a3500260008005191600b40038c87001a31f41ba8371191a32147468f671e92141c28d842b088e323c6488c7500560e1412c800b20e6320c0ad8c76800300146458001077632241df8c8f000e321c0048479191900260068c7d000a322c00083bf191e058c641816118ea0aac0ab8c7902ba02bc01684b902163d1a000c005191600b401a8c790002320c0af8c750212058c64784b702b602bc006892d18f900060028c8b005a004c0008bcb000600d463c8007190e003463e805104ae3e44337800918ea058464784b702de0094223826506b1009608f8c8c8013003463e8005191600b40018257000e321c155800b039210ac0ee803280070014645802d000e321c0068c7d00ee01cc04a8c8918ee0c540ac815b18ea))) (q (q (ReplayFast.packedGroup 6 0x28c405889b4842b21d433c87310d6628b478c89b28317263c51580b11361000e10a8219031a062c001421585e2081c1a48875042a0ba416f8893115e22ec43f8f190d6619ba4c7c5610aca2c1a4acc3391982109a496c38b009e15442718f6890eb21d42f68a6a923f0e2c0ad8480910b101c840802290eb21d409b8884922f3424476c15b1ae9238e06985c091af175423688ad893e1b22454c49f0c1122561968a5a910b17c452f488389d20e3a43ac5f3141d03ae0758159194121c60778ba0808b011475945438bba06e430482f10ad60b642d7854283ef07dc5eb482b86ce37ba3eac4d71c291f361f883e08ecf07c43b347c786ce36aa2bcc20b0af11ece19584d31c261e6e7548da48f3316fc2134431886235123cac56509a63d623c3c45f069631940868d528ee7134c1a58da507d634b23b7cde51a791d9e0f28c2e8eb730fc68a8c468eaf079460e474d9a1e2fdc3a4c10918191cde6f28d3d054634aa02cc55700b11cd62188d428e63170c749472fa142154a395c1610e2b057c68447039fb216522a0c303213d0bf665482fd0a81064e0c988d68deb157c058c12501611ba634982328dcf2a845558489152d01c60388077194d01d603a807100ee32e2369ce77084d1b467f38e1e886310c4219842f1c8510c672284311ca91b3e1fa8a7e8d531704203c409080e008a0e3cbb7038e326c1d08d54855b1aa415640e9817a03a2264c4cf02ae1322364c60d02aa132a125c5c7032e3d5412541e389a61bc438e86db0e4613e41bc81e30a1d1b1e2b083291fe91b165ba8b5b09222e3a361c34b0b491b0626083e48d7f04340828be68d7b333c08b8bf48d732dec5bf46b5959a2c741958b288d63134c0cb84f88d5f2d545bb46a3891a122457542b5856a076a34fc7c10f861efc3db8e670f651a76054879901a21f5a345c3fb0812038a340c1570c1919c61968f331eb510b6216842f1a790dde22b8eaf20f60dda337c5610cf119a62698c9c8cab178424f860c825f42c42dd819a818b116c1fa848919d5029e2c08608800f1abc0978b9b014e0bb4172800714322a6c4518aa704522a041f980d1018a2a9429b869d100d031626980c51206065c17b86a30e3a13e41958a60818b134c530832b082e1bc438e8da50a722aaa003c0a705da1abc09782e5000e228454f8a17045229fc06880c5153a19544808a5f09a60344230832b08321bc438e85391b4a2a8232ac4d3032e0bdc351871d09f20cac52f40c5800e029c35785370d01001e17282e905da03143378b9b014e1abc1148a13024a195440080cb02ce05cc07280068cab19542c782e505da03143378229142604942f886af0b8e278433890790d7617dc33485370d3d19c617880c505ca08a481e909f1515195606282290d5e2a2429c88fd08eb0b2c40040c59d020b9417482ed014e2e6c09786af018a11d409283f30be2171c70d878902f60b2c43685390a6e0d5223ac8910caa1d44376870f0fda059c25f82cb141e23c41ed8539144103161f9840d0bb205cc07286711c361bac38086b308ea1a2c24380c519b23ecc30682f120f222440b387ec8ce31d5433887508d5f2e6c05382ed05d20b941148997133621f44ce898d0cc61f2234cc55f1775198e0b384630cc51a5e2f885f31321031609c8159018a007c1ad84508d2b170c7da412f9d0204ba334ca890abe2a0a097c6990d2e19a434a8b9b05d204bc06480d10196403c400469f858a23f2097c12f100e14c434ec2cb120504be2e385f1045214bc298852d08fa1a2409786f302ce1d4440046998d2a0ba41728e810d3214bc5104699941e163c11485310a5a284c23e900514351a5e34a82e9055208a4229852f0a6214b423e8993133e40144cb46958a62029c174869193361a0648082cb100919fe1ed8ef68cd30bb417486688cdf08a444e466990fa14c43c482cb10d9001e66c8139018a007c003407980f20eda003c5e7018605640ae80fd02b6001c1ad46679132032c3fe46559122263406587ec89531e6c43888c70196270224ec891115a0bcc444409981321d22227c44f0cd21f1a227c0cb019a263a0a2cf4f0e61029e2ec8145014e129c3238d6e828b17642008db7093a11ac22740a785ca0ba417680a7095205141148a13028a22445088a23143217b41d48a0e828b08a42f982a908a619540a2889d0be6226c44c8789064e033c79241458b8e17cc2fb86890cce1bcc389866f20ee19fc0a287ff07521ff233fca73064e2982337ca811002171c77b8fad14d9195643e8995133a265c4c983a982821c3c2e2832707aa118479284bf02860ea20a2c167019a3b2432a81448cdb17142e3899689531764154862f0cda14b4254466d85d20bb4154866d0c5e17643378531095312a4650466f88d605cc23480e50c5e01bc0b287cd10121ff44008239101919b620084a902d1147e2e285c711c5022e045851e88fb0b042af86308583242c4d282cb101d029e25482c1080203ac0ac847d041219b405382b8800f001c161466d82b603aa160c64b05ca0ba41768229055219b418282c1134e261c43e899705e611ac07287c902e62674066816719c90b0617682290552114c337888913c21f6c23589dd13ce059c1608487097a1c3c37690771f860cac330c53713d10b0615485d90582277c317840102d2328429686608cdf) (ReplayFast.packedGroup 6 0xd245318a6908ee298402788990ffa059c06684630abe21d405786891a020fbc1f98665090e3d9452f447794d2000c17387fd14c6157c1a4887502f22264066874f173629721cfc0d1019a1f2a1a9c5d5094611ac36442db89d23faa11ac32d1025047e0ac82bc821f159c2af896680f30b8c001404f85ce000e52d804f00060b6c5318a0f021e013c0018349023e0d4c29c8a61073e14bc52e845507e2150c53388f914ca13542e885b3064211dc4a5820b032a36e438b87210e161a4c2a2823506fe01e223bc87505d211dc48889928a870fc443a85590b5e22e4585891905d2268c13b80d104950e7e1a48003009e298c08f835314c20e7c5628f5d15d10e7e22a83f114b2184453343538baa127c306815b1126095624f8353211d047e5318a0f021e013c001834901ea06342978539023e29742d8834910ea095422a82e914b223e444c8993065a03440cb865085ef0cb4457411f90ea2b8c564869b15f60fc42b28be10a861c7c4fa86f31d86114c790410f94b60bb4507834914c6043c17585af05ed043e1a48003009e047c5318a6105da21d4312810f0a5e14e41cf82558c1e193c38d86ef04aa36e40e18be08c1f0e7c43a895f1f8e258208fc5d5093e03d4306815b023e224c1a9d035090106362c0838b06a5043e2c0838b031a043a242cf15090916c62b28a58873f159c67a4255959a2bec12a8ae685b7129c2c185df0c8a197a10ac5e10606183207ac581093e22a430785b702b6423a027ca5b14d2085416d80f500060d2443a8e9914c629842af85f70cae1a24349871d0de611dc4a5804f11f214c4532857d14ce09ac237404f8abe06541cf8ffd09ee081c53384d1009d11de44c82e91326192c068847714b90b6e53482ed141e0d2443a909b14c617dc35382eb05b50eae26985d12049085610a8a6884b70e2c24042158006283c07a8a630baa127c30682f1115a11ac229834910ea157c10a825b102e22cc05786790d6616c212dc55f0baa127c30682f10756220417487fd1326372435286eb032e1acc47c90791e3214c4091820704b61622440c55f0baa127c30682f1075615ac4a58303135627745338279110108560018a0f14c6157c2ea849f0c1a0bc41d5856b05da0bac3fe894b12ca264c269821492cb252c4c98a6504ee42bc533888189aa0846105816e82f73c5422840f594d208442af8003069221d407a8487093e1a1c387817b15862b5c4e88dd482f721d41a4800301ea127c108855f094e193c3778a5914c237e47908a5c81eb0d240018a0f042205ec43a855f1ee615ac343873b14b203d4530417b9322114c2358a5b1a120bc42af88750cf21acc2d8867b065a05ec56245b187de16c4440908e82f721d432786ef07e23c840bd8813019e03344b289a88423000c1a4887515b22c1c565898f0d0e1c3c1088487093e129c57c8ae508aa3752108c8751596263c58386870e763dcc2b5821101ea2be2108cacb131e21d44c8845308d62b9440d83f11ef602bc10889b09357127c1c58169090216dc3234991893e0e724b2c2eb115d220e0f88c28839709ec0e540ad869a40046dc400394b6220c0018a0f14be298444c86630ff9000e00180ad094a224e68481551ee9220e5078a631d32114c52f82ed110609dc4a581990ffa0fcc067864d1f41220e17589928deb16f413f86e9843241f22d7c5670ab225920c5c4e320d105ae0928cb502d633da056ca5b00060d2450780ad031616bc53446a584ee033c14a83830d4a135426986f314ce29946e490af094629722d7ca6321360bde43a85f70d4e0b6e4a5899303320bdc06787fc8317297c5348349015a298c1a4818b024a157c1f988750cf20f2c35984871a120bc483c899283170bb444c40ad815a297a05ac18b194902b65318a690abe0fcc43a86570cf21c7438086b30cde04941e580ad090e0dfc7b98d090ad60bc43a082db079a16bc05a84f48cdf0bac44c455b8e3616b427b455589a2153a1c2c3850765000e0018a5883171ba439040b1831a4164850400394b6000c1a48a630702297c1968565031602c42978b0a8a87134c13c85d307610e062ea858101e2058c7b9421185d622d203fc211110641f2001ca5900060d2403f838115aa408c7da8af2870301fc1c0818b14b50f9e7ed8ad6870301fc0018b3515b62b3c1f9887513a219ea03fc003166a0f9c1a48ad9160a2bbc1c083f3160e21d4337855b1d0e1acc3858125090e308c45a807f16050f9e5178a2b144e28a40c5c32d070231847f982fc80ff150c10582ed12c5000e001905900fe062a16fc01d1f9d02c643a903e8007000c755838f063a02c40c5c18b14b102c62ea85c10b0a3c0475d85312169000e00180b114b108560cc80cf070502c6058818b90ea08545318a5b131e0cb44e88f9a8163138c2c285548007081c001807f0baa3aec68486590a92121c10c85c105d2001c176827301622b1c5128ad1159626a437a88ae816321d410a898f0692062c16f80b110ea0fcc19683e7079628c21f3c3e710ea0f2c51643e790ea1cc216fc875116622c445d88b70cde0fc41f3418b831622d210acaef15aa2bd457890230e61000e10382f10006175485082e900fe08545638a2515a22b2c37a89a8842b0d244c782df15de2b5457a832d04290b7e4c7834903160b7c058ca27016226aa16fc32d042a)) (q (ReplayFast.packedGroup 6 0x7c46f04a31946230c2247c48f054e0a8c6a1448f891e37a2415cdd906ce376a2bac82b0ae92b7680d834095b7007c00d80e2946337c41b38df68d4707c40f781e91b6115d656d8c2e8497092c2ba86a3160122ee57f8a3111752b6e614836318552b660f4882b90560dc41b58dea905720ac6fa4ad5987e0d8c6204ac99b1e2b222bec57d10412b460868acb1a911d263a48d4895970dc41b38d5081430f6c56340958142025218fc5bd063d15f640e87b10afa206a512ca25108e08443f082f30fe528961f88fa708ed1fe61eb84b889af033456542118aae21043db87e10fe6135c2b6821088ef28943de885908ee1fe2566ca3b041625ba23bc47700b92b2e1958f33195d2b265868b14812b2d5c5c18497012928c65188b1513f6083457a40a1a01a028404a4967962a2b744fd8a310cb6259a563cfef0b2d08e62e18238869f2ba456d8b13069e2bf2528c32b1ff2384a421c843103e116c4294a4d87ae2942113c049044e007c0714a0794ae19e473c8e91140e2de45268a1f1701156e2af85c5032a0f1c2ad80ae958b171432b871d065613d42d6867a958736245894a3387ae28ca538c0cd0ce3134c3384a51864e03341be907b083128ce193834b06ed28be53d8a7114ee3e745394a299a660cd465b8fc100861b4c7a68086944f0f8c264465585fe1952454c5e11151289642e87d510b1288e1f18092859b17cc16647998f320a7a50fc2f30c8122561948894917f22fc461834b11611b3e81586ce85bb127c65942d984be2542127cb1b07b22cf2089ce1b049e200206dc0db01ae044a028c8a5143622cc028827905b20b7455a82f10246049454e908f093e3e0a508cfa51cf606544994a0f819a3cca126c24d1dbd1ace5a28b1f0cd22b6a34ec6b301c502a634e80a9106d282e4a78a89150a0174509405987b60162504c3db1649013e1cf804f10fd1b2e36582e089bf0bac17188908337066c26f8d32940728345048a0b0faa280a4fecdfd15490c5e1ae831708450f262b683c900b127b62e38f78801716ec00546478b72191a4e8c55f17c127062f789a287fb007c829407380062c22038c07300e10c761fe901c849317c4124406b8aee01aa079c5ef01e5052e200814a80170c7400549bf8aca421a4dec55f1cd91f562e887d4935b01047e049a9803602140248fc09323397c71785911cc10e461c890ba8c8f16fc323908e883f0cac1948824867b1704188841f06790ffe2df83ff07fa402414f498f8c5a159c49a4989865627f24b2c32b065228ca4b0d03d1515257e2df901d04fe047c0598da88d9f1b3c53e493f82aa183230bc56f0c2d22b607f908d07fe10921e5c3f5092e0f2a2eec5dd115924f62b78b888d432d4435049198b7616f42da80c7122305840af860c91eb12b4753455d8be617bc47a45598aba24f42ac893e8abb15742b38a0a91db0cb461645ff85e217fa108c279042122e619980228c8f127c323405192aa2ac40288a1a91672554558820b1435120e2028e88826b101c09a8482915f0c9c596489385c60c12440c0bb01c51f2e2f985ef143d0b4e2de82d28f1700e465e89368ecb1d9430b474f8bda17bc5c944df89be138408f40358b6a16f42dd82d302be00d23a2c4a1099900d627081d500691cb62f98a3e8ddf0ce408946cd9f762a9a359ceb5017516ce2f083030b651abe75a90448367008400d81b287cf17cc1f346a580fa335a350c6af16c9199e1fd85c08c9b042c205463f803618fa08fc0df0c9900161418dcf023e00120dec3b3037a0ed232cd0ab084915ce2b984268ca302e409c42378ad208da326c0d9004519161f880ae8c4b125c1fa82bb057e0bc407686a08b5f158431343e78bde2942068c3f101a2193420943a192fe17021c1c3e715850b0e0b38cde841b0bcc835848d024a0832125c575091a125c571418d891a1d120a2c1250289043e087909b160d06164ee8185141d03c632c821e800717541d0800307060bfc79380f1050605840ae8005058502b62e186cc8007000c255800307420e0c2d78a6304960634056860b932623e42c4c2cb0ff902b676182eb08d214bc5078a5d14be299447c8a61129602b444c43838496073e0e788f8849714e41d0418d80060e841768a630a5e092c1748539141e16240c6899314ca23e43338a6709a6065c2ac8382895712ac48b424b8a5e0bb417485390452283c43a8a5d14be264c53288f90cce0fd413b824a8b13264c53288f914b2199c26981970aca0e0a058c3df053d01fe058807e8a53162430543a187423a621fcc0df01b20fe480f43ab9bae14a21d0c4530756000c43a846908da298c534889914ba1ff453085c30abe059c5d28487091234244768a5e87370fa426641f78a3a3d420e3c1c7021a07dc5ed839b07422f62308c2cb05922622307c15b0b67129430643ab85ce0eaa099c38b02650eae17585d5000621d453185c30b5e283c53487fd132629842af827705da252c0cc82cb1d3208a447c8a5d0a622994269863907560e0c38b83ef07ea04543858a5f00ba114c3138a6714b2049c0ce838b0262034c39745b18b123dca2d7c0030a8b11b474c45438baa1b2203cc15f08a1013e1cf878a80071754531804f000601e44c9853911f2065c7fe8a6701e20bfc16289dc894714e447c44339a0e342c2198cd088ef1cb4392404f94b6) (ReplayFast.packedGroup 6 0x93c36f481f9cf23daa285c2e305d614dc298888b1622142c58982eb05d214dc1a4853114b6207c1718305016e05cc23782fb12ea07ec2474b1382e64234071803b12e9142e29b8b1105f20b8c17582e90a62222c285897787ca0c144bb801f06ba11bc17d8f1092ef11bc17d80e3007625da588c2e305d60ba429b85311116142c18280df02e642344ed8b110c3e01a44b64b1181be0f9458880211e820d7403488549623036406f80d30f05142e2858935853e21c62de827f0f05142e0c288ed143a0d2c31684d30b86174449a856907ca032439480df01b205cc846802d10e23eac32787250e36142c5f0856b0642034c2a68103161b01a43a4488b85d20b8c584829f0b7a09fc4454b0b8ce63daa584c2eb0a6208a41748b0783923c5c4a34b05893a258439480cd00590c6619d835b06320c2a580c1051a752bfe203847e8ce3202440087ff0ce2202a35fca99156a2a2c56087b315751af635f86bc959b351c0868c56845738146e2822b197d28f64178129109128ae12888ae8c5702543158f230d4128567238e5306d6315a501c8b31c1925c6269850b07d613da4b7ca3b16862cfc24a896e8eb31d647158e4882df2d2c5a38b4f147a25c426a816e8a7f38f471a8e051c6e378c29f8509156d0c7e2df831e93ef06a4006440f8cae3c9433d871d081d27d62748553823a154a4f9c4e92099251610088549277170c56648ed9532278c1798a14911714e429887828eb32d3c5a48b4c8d1f17b43ac462b8d1e18aa35ac4fd128a18e419686b4903f21d449d888b13ee27d447689f28aeb207c2ba4a018b861a545a28e931695258e62a8e4506d63942394c62d140225840c28a1d082f170c1958be10e3e1c6c37984170b52193a02ec5670aca2532028c98114ae193c2fb86570e4e1aec394805116062c14515896300ba2c1a028c05114052bf67fe8ea1031a28d419584d316892b3e2e1864f1ffa3a8438d8acf0d652bde2698a8495a3263c56e8a1c959b17145dc8acd167d294e1f0875120b9233e4678ffd1469233e2e1864f0e36063424584d5119e2de435983a91661093e2e2824f1785225e2c3898912963734706822b198d1b1e0c2862d143a0d0c52944858d8e2b445f08b2680f717b42f98b99112e28e403d8948888311042424af5801a416c3974af38f7e1f043de8f230f85082e016830502e612bc80582cf1b3e382c10583a293b705cc2e189fd174d21c60b985ed0be63ecc54c887113b52bbe0b985ed1f662ea2576c56715bb134c0c640279ae2367c62a8d45198a009c7d94a719b4204246a34a558fd21f9c3f28f230fd528de7258e090a7e395a500c55f0aca280459b82f3146d11de41f847710b925d61828185069225d2529c4d309ea19a41958a6c86871c741a14a4f8222350c0868c528243292c088c11102422fd2525ce4f18a60dac72141e797a204340f34a47998642ea521cea10c59026e04d8983878202546a281091b3d026e805809a92ef2b7462949758c3e25b64b6811b02122fd24b6cd19021a302a49eca6314b2299444c8a7114b509f613e8da9023a24f20c6c5c31e1504fe18288550e9200b204dc8271ca1009e013813f031a026a09cc02d060a05cc09c86730f1125a662983671c85251e13690c08eeb14742a743c1928e04240f38d351a8e35043ba83c0928f36346d085911b3506360c68790928b13f4245832d166521de2b1855f0f7a25144b7897512f6198c43b405780ae051a43cc7c110f2251c4b8897d0cc625da49ec5bd0aa636a23ddc5f10be6290a3d6c5f10be6291a3c1c21911b50e361c690b880f316e42df816300f1154e1c4855282df082c2bb816e8dbf170c2e28b408d9b15b449e46ad96821d445b546ab8be629522b4c5690ac615842af89688ad31aac4c1856916591aae2b2856712d91a3e3668b6d09122d82315c6cd16f918060a387c0859f1eac3c187ad0f761ee410687c2828f158c2b3885c80af158c2b388cb16ea294c5a0866316d5003e2ba82cf0d5a1aac34786df1df218ac3008c3b104e051c61b8e0f00ae003a51acb0516162c447918b128cb728d44ff8b2b12d2196c59741c79062071c58d469b8d362b5a506ca0d130528165028a4b16e625ec5cb8b76941b293c50648af915e2d02412c25115a20ca419583db01462092568c32906562c624b3c9671621293e5c78b411716196c529457996ea1ae4527897d0af22dfa3a4cad10e9127ee57681ef03d236d24fac9fb13ea27ca576cc2503c230ba575c85d065620da574c42120e12b7672783711c75257628a895c95b3012c56e44839e0e3fac241485595b221541b383711c812b6671c8c4b06d638d226dc5a5179a0d9c09e800109b604fc66e4acb99b60c2a564c37106d638a226dcce706ce33a201ac4db0069204e07781e687b3208440983d910312156626836318a120a628e8204904f20a442a83d7104d27d61ec89f4903f0a9c6a48acb103d1d2660987490212207e6978bf88afb15f440f4ac38aea079456c8c411c5a0d8c61f498995922b0a414c3d507b620a23eec341061e13a43ee85528fdf30ac1b28c288fbb0b8c10c461f9042207441185710fde206c3ee88210c3e208a46dc58d0a9d21a64c489fe8f3b21a43ce48d98092220246ac049068121a646c88db10d2135c46a4ae38a062b72570cae103ca07a46234ae19862))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a40cf819103ea17a43b7807b107e0d2c42c407b95e6051c1aa8c390d5201ec1dac4d103190d565248ac5100104fe18e8319060a056409f878306aa134445284f7103e1c5a127c75d049e0be2167c009053a009c0fec46d206101c62368428801300247ca807081e3416c1da407185c60ba42988537004e2e6c038829f0b7e0f4418e80090b7216f413f8783060a03c449d898114ae0a0407f83210d7a07f40bd4071804e14c4004853705d60484038822b95b62352038c2e913020b8c52b8b9b205e0c84182846d1e2e22b40388a4f02f6170c0fece9f02dd05ee23b885a82df32a45f08860824314dc17482e302420b3c17c412185d20b8c2368f170bd616d40fe88da80e328744768787005900260138b9b0a6e14c4171830505d20bac0ee834f14ae161c4c0817b053e1e642df85b905020c742f580f1127603fc090862103f6080c0b78069098e055c0a8801b077211fc1af80090a7e01c44578a75064e12520b7c621053e0a0407f84530f320c742c384b1060a08ac0b788a51566125424e8a2510b512760668ccf021233920b7c29f050203fc3cc831d04e60c140b783e9073212541958cfb197e365c580802e892b161c3ac84950783351c0828d04845703fc18e83050772133424384d902ba19cc45588a50ce6185424e83c104561a7a0b7c98114ae2b140b74121824205ee78b817a860f38d4625836d1c7505ee1748531004e0bac183817a892b1ed43f88839092a20d21a7c53105c60ba41a78934893b0cac46188c7117e0c321e1c6df11a2232c46288c909a634da1a7c53105c60ba478b858d069e13ac4a34393828e157c3de434f8a9e07f674181fc863b18b450e8961131e23b426983c2860f11b419142cf93ea2352108c3ff084d083652784c712d905161b98365189904fe26d84c70d1904d62718e830ee901c61948965065621a445e8b23028a2c5a013c2e305d20bac0138191053a067c0d481a700e204d410f8531027e084410683050b0e283450186cd156108364c08a5715f904fe10f831d0da639dc114835d06421094229813f060a05cc4c0820d13fa22cc6c3420d860a276c52b86570e3a13ec31a84d317220e8c5038a34826b01c40138297034e06a417482eb05c614c409a820d0eba093e1a085b50aa508360c8824f10ea0d240878a630cae1c7410680871871083645d8639116e28b44fc8af1161e083457d424f8322084418c830507da2512108c1850c5a28744b0898f09160cac521871f0bda16a43798f9f155904d617182e9004e067c038853106320a5c0d381a9053a064418282eb063a39dc3699009084a0c8409f8229026a08441678aef0352276c74f824e859f16d43c1424f895e05cc0d485c109a2080427a89fd19ca367c6058117201508462578173060a08446818d9f13fa04542b382ce84230254315856312e504d61c58134827f114c24e81850c5a28744c7848b04521c7c4768173005a1b741a58379199a056404385a480e3009c0d4819f03220b8c18282e905d60f942b4807114ae087c2988587027e084417c88cf141a298c502896f07b6196c1938e388423009c0d4829d033e069c14b86d3067e39dc18885e9084904fe568862c80e30ba401381a90ad20bac7b683e5034e067c14e819105c60c1429880710da62c1403d824f0c9e1c6c18c894514c61ad452d4071867e425c82d84e90615009e03882e905d6009c3108f952109009e0138121853e14c4174808f84fe251a03ac621007e4212013c531004e0ba41758b06804f2c24298829900e20b8c18282e905d607740cd80df01b205cc84680751302161c034813f13b625b42be808f205e10842f585c9004e42ec4748a151496210c5bd845b04222112013c17312da194425781212016025c013408f860a0fb4047413f830a00b4846817300be108420e85e90b8214941f6813e80eb01d403481fc84173c5c0fec26d040905ee0e48946827316ec3c140759cea034c46d407185d20bac17181dd0a6e14c42858071053e16fc2dc827f050217ac078807508de15a452b830507ca1b1c12786791cf204e44a38173060a1884585413982b207f40ae817a80eb161c1f28305084e403c602902f072605cc07f90b903fa01d4257813902ca1b844c1809b893a061447686c3143901c6298850b05d214dc17180c9161201c4394809b12ce0d3c4a58a631312181204dc2eb05c614c429b80c900e21ca417c8b0912ed023e1af885480e32c24298850b0b0e14dc171830505d20bac0b9908d111601c44c48a710af901c644582eb05d2037c0478b09211a05cc06c85310a16161c29b83e505c60c140ee809b148e0c1c32884af084612cc190902f1e82416c2bc821f00e2048410183c104161fda090c4af0242402c4b1409b91160bac17480df011e2c2484681730a62142c2c383e505c60c140ee8ae9083a25d4010839106ba1944257839510aa01c42f4820301e2026a4bac41d05d62ba444582e901be023c584908d02e60a64298850b0b0e14dc1f282e3060a077410f85e90b823ffc7988855217601d410184af0135222e171850b14ae0ba429b85690a6218b450e85c30c9e1c6c5f0832106460ba429b856905c60614298862d143a142c52b82eb0b86193c38d8be10642037c584802d211a05cc14c83e5083a17a42e085251619142e174853105c6142c49a424f8b86) (ReplayFast.packedGroup 6 0x72410c82f900060f94150853d0bbe07741468615027a0e3c6bb82d5056a003c00a417584f6177c23b81ae811f0ea474c8453011e1cac09ecadb06b603241c68173007e05d417c800307ca19c478b8748811f00fc3258307007e177c1c683a902ea3a6422980030ad2023c100829f0b7e16f4850854f0ad605bc0bd408f807e177c1c683a902ea185474c845302e60be400183e50ad205ec04781911eda0f0c09e84db088e20921e1c8a1113a15ec44d408f811e0a7a0bac5df035213744fb81750b490ea6114803e871b2e6c01f424f966a089c59a817b0cf2195c562870b0e3a282c35942278b8605ee4528a83154a0ea453a416f958a2a2432f8ac515ed02361c88cc9217500fe01f85391d32175435a8069895611ba01fc03f02de05cc03482e904f6178404685370a723a641af835112d60f940fd8529000611bc21081cd056a05ea046c06904f61162034c16f17460234846816f02e600fc06f85370a723a641af83e5166a000c210806902f71d2410f882713fa170c403880304922012046c16f17460ba40b781730a6e14e42ea835f0e56000c1f28615011a05ec0cf81f504021b1c84b829707bd05ee29c82e9053e09fc3cc8f95128d05be01f85370a8a17540b7827b06a207340fa807f053d05be2ea8e9908a614dc001854505f200fc29c8b3506be29143958635049e05bc0e4869d03b600ec3a485750fbe2b143f2416f8a723a642ea8635049e1cac30a85370006151417c835f05d205bc7b681f504021b1a0b7c2e90a6e000c01f8539044e05ec2a2841f166a05bc38f86dd1d32175431a824f0e56185422982f906be0a7c139827f03b61aa424383c300aa3b941be813d071a0f5c3c643c3811a1b1a113c03f0baa0ba410e85391d3218d4127872b0c2a114c29b80030a8a0be41af8749199a3b9410081fb04060a7c13986a9090e089c1c6407f95b615e201fc03f174601fc2dc82e90dea1a7c74c438d8f5a0f0c515813c844f196c346865106520f5c269813d177e223a01fc07f050209ec13f85bf044e0e34174829705321e6401186f5007e251a363c16509b615d43c2422780fe0a6403f85bd0b7216fc17482970e5e336c3cc407f80fe089c29c8e990baa11bc35ac49f0d5318d41cd422780fe1aa406c80df0baa089a354c53700fe0fec1c6829f045a069c19f46518ca229dc53787b314d919463fc83291a1d093e260839a80ff194412782e9039201fc2ea8e9908de1a7e31a84a507351a364a68a6f1026277a32fcac5137e29b232dca8314ea29344524651849e037c06c8e990baa187e20e88e288b30a7c0fa8350849f0ba414f8f6d034e06a40c88201018e14e474c85d506be093c2378453000618ac30f863509b605943c687910f2615ec3c740c78baa1cac30a829f034e067c17483ff018e1162220c5df094e100432f860d08a2056c220413d827a42a40004635898624fa315c16102a60e6a30fc15102ba0e6a30ac15b02ba18321ecc82707b1180676c8fc08a6b0fa4264450b89fe170219ec27b035206bc4fb84dd067a178429a82eb20e2142c56543118622355a0bac04909ba3f34756817515e916962ef829f0b7e192c66d872e8783037c06c83c0829732c4798814a8af313b47114553867e425c82d89f28a7f09ec7a8450b835e0fec1c6811f039a125415c84e982c205646ba44b38b761254833815902c211fa24ec0d30aa6008a24ac15b02c611fa1dac0df01b20ed203fc07f0b6a1ba223bc1f51ea1051e2f685f30b5228e40a38a3e88b3034c0118cc920990f462e08427062613b21e0c3c1004502c61ff86d30b823ad405843c18662332402643b58bc20d5606985c11ea2073473b431b84f60c6c1c5829f033e41342dd85b5033a05a40ac835520cd0e4e269850c86ab4284496434f8ad21a1a18ecb750ac625ea183c5f10be6285a03fc58100fd0bde1c98600858729b4161889c859f0b3c2b1856715650b3e4ad855f12a908d62e1903e844f034c333421f982632b41b887c6841b0e2c1854147865a3afc7ad414588b2191208ec421045504662f68ac480f701ec5f3811b19c9002629c800880f7045c08a8c0a80e322c417b88b480af205411a881a80a3159c2af897c804f015c43b887880130b8c18282e9004e14c4004818500e214dc03d858713120144682811d1cae04642be411d973611b4106814680a32e6c81785871312391c17482eb05c60a7402481211cae014446a8087023a225a028c0d91e2e03fc02890991a8d0486236822680f714dc17482e300f604842f585b70b7210940a2412180f614dc17482e308da04840a2c29f034e093a090c2e905c621c203dc29d024101c617180090a62009c174853700f60a740cf8071173606141828147028a161c4c48d05041b014408286d51a8d05160c88144828f0d2430f4145821e21d43c183b514c501ee00482e90a6e0b8c0c28531004e0c141a7858713122e6c2be80510daa3c5c1e0405198ae2b3408b908d1a090026298802705c60c1417482eb001206440cf81a9059e01ec52b8981043e2e6c18e893b15fa014203dc2cf00120a5c0d381a90a62009c171830505d20c641278b9b063a01ec100813f860e05144b4407b80123c4c171830500120ba40cf8531063206a40d38297059e093c1758027053a2e6c18e894508a6021c0c8813f041a295422981a7010e)) (q (ReplayFast.packedGroup 6 0x2e6c1ad8f170416006c020806b0d39006e74c8b9b045209ec046802708a60edc1dc837f079a0c1c03c801b090e023c03f85c30ea5006e1838d091ee60ad42b5820907de0b6c00d406b804e03240b980e3110203ec70e9067090e181c2a8837f060e01e403f85c300d61d241e68753011f2a6c0948a8080d728f40358800807701d414e803a80f32a24510880f11562a843318aaa80770ba400a8e99045201d40e48537023a14e401d800f002a14e45cd80c280eb00545cd8e9902e608a429b80030a7201d41008079011e16c203cc075034e0ba400a85d9001e27d430a900904fa101448c8f0680eb005429c8075095a16c203ac2e9002a3a6429c8537173608a4007829f050209fc0b9800313ea12741ad807500f2023e243844302ca20044038809025a203a00ac2e3002901fe5528a8300d70f6c5f4405587b6092200dc2cf153a2a0c2f883e0802b0bac00a805500d6006c06c406b8bb609ec174800f04223d4202ac01b002a176c02a807f01b1006e02a801505d2176c10e85390a6e003c761845308da006c2c38175024205ec0fc81fb03ea1a7402083b9076e131c1bf806b131215f44a58bd10236360c6c582251b2901ae52b898100d62b143ac8c35150d01ae0dd8981156a2ac4557816f00d5006e2d9801580123a6400a846f00aa002429c85b1002a002474c84c1093e003c1748537011e024c00d8086811f0e5c2608384802b015400485d5002a3a6420e800f05d2175429c829d05320f042e0818904150056007853712be0ffc00a4055815e023c02a80d988de3b0a057c0550bb609ec05780d901be0d52057c055001e0ba44fa85db04f606bc1ff80f92011023e11f800f00aa0ba42ed85390a6e3b0c229846d063629240bd808f09a202bc08787fd113229743228a5a815f292405785c3059e0d0c35f84f5065622745098a7d079629fa057ca49114a0b3c40486cf015e2a0a11fce9905aa11bc02a827b076a015429c800f05aa14dc001835f04f60ba42ed81af07fe06440fa85c1057e13440ac819d047e05cc4fe8a9d114a286c5488aaf024a0d2c6af42d58b66015211fc2cf060e06320b5ce2d018f2b2456a405585d20152061c0872109015600789f500123a64229853700060d7c2ea85390e56031c2df85bd04fe0a6414b872f071642844af80c30a9e11bc2b5863504960bc40b1826d128e133402a8621079a05ac17b880105aa0cac11f42d58f262164361883e82d70b54167816b05b7170c5628741151105ae4528a1b13d22a0c0b58a9c85ab17c42f989431482204c4ec42518be217cc3fa40c78012175474c825108de031c06c80df0c3d031e0048e99018e11ba161cec50fe5094600485d5001e14dc2a289ab04a2071474e8ed90b820edc2a38d5a84a300242ea86151d3218d42a2872b0a6e000c1af829f033e069c10087dd02ca021c26d878884971294684414b8012179c13d800f035e14fc0e6814b0d3a2b6c02489ac81fb179c07180b7057a058c18c80fc844f00242f3827b035e067c0d386d10b76034c07cc0f9110d08460e683c083ff13440c8818c802b005414f404d8da2008c24e8f31062601320e3c3110a0906a676681da811b09ac1c3840109da3c1a03ec4670cfd003e175800e80f301e4684403f87ae2822007c2e3007e003c004827b00fa100476184950c5e07fa03ec03f001e00242ed827b0352071c04685390a6e14fc0e68ec315b611bc27685c1049e18ac03e41c78012176c13d81af033e069c0fa8407057e17040ac8cba8353003c01f80090bb614e4174853f0966023a0b7c5cd0b962d62058c07309b62332038c34b12e100fe0078009007e179c058821102f607240b7853715b613b41ca853917360f9417485692166032417c8a4904f63b0c3d08453089207ec1f783e10eb2071c50085c3159e13c4038417b8a7e00220b7c211016200fc007800915b607245cd853905d214dc06485e7149214fc10c808f06b63b0c268845303f605bc2a8837f02f6170c2e28a8282f715a4064834f0d12195c38786e50e3a06a40bd8251044e24f402b4227883e0cac161848482f71a24379817307ca0be44fe86ad14ea087c3138af882df13442b4856b044e01c62b4834f0d12195c38786f30e3a06a40bd82510e8205bc02b838300e232d4811417b93fa1ab453a817b19be2be20d4cf2509ea2a0a058c229007d01fe13d81af033e06a40d380b0807f003c004803f0422092c03f4227844e0d2203fc5db0a6e09ec0e4807e8497003c00485db042209ec7a881bb007e0ba429c853712d629247618fff03f6108423683e502e6092c4fe85c307463ecc16a86870e4a1da41ab8a65065228ba125c4af0b0e087c12589891b5d0b560b982d507461a544fe42d5895e369c10f824a807f003c174803f0032006c10c85390b1a0e3c2a8403f801e0024108803f04f60ba429c8ec30bb614fc04780d3016e11bc15e824f82aa058c1cd4211801e00240bac1af04f6176c23b403f8a7200fa09ec4970d1d00fe007803f01be0364069800904f60ba404785db1ea1023e0e68782807f0024174833d035e067c0d385530421003e1748539001d00560cf83d0801f00fc007808f002900ee01d8946811f129c38a8440802b00fc007838d0a6e08a45228e9908a6093c001400f807e192c047827b007e0e3419e82291d32114c16d835b02ea) (ReplayFast.packedGroup 6 0x2564178a5b106e0cf441c407595762a9c40e88630bda157c03a88328107176c29c8009024e02540fa85eb0a62114c148830d06220e3c10e89990bda01042b8855f0b8605141ca83ab13a20c841958a59135e020c43f43ab8e2e1c240fb8992843b17b4020855f08a608745628a5c843b033c2b885ed0abe114c2e183f1028a0e5418e83210656296452f889901073acc61c84c1010608721c7c38d136e1ecc4e5438d819e29ac54c832b063f0fc418ec31b13a10c462698ac10b960c444e483f1136a0d2c19585cb0bda134c20684ef008226e43098eb906ee09cc24b83cd139e0e2c0de4311819e29a454b832b07e20c7420a430d88a60a4455d8ab90bda157c186838513650c360678a9314ca0fc40a2832b114e105417686f112ae1c74689429185220c3418888030f9215c42e585ed0abe134c1f887fd06560e34038431190461ecc423430d89a61034277882115d6219c3eb88450bda172c1f88ac50c260bdc13b82e50ff50a4655d881d10c609362f6838483eb025429c853101c504f63098d59051e1bc438e84f881c7002409e81f506222ab42f680e314c107d65608aab14d22a5c195831e827b2a9c1888ab881c70cac14840958bb614e400481dd012a17ac298846d14b62a1454585cb0efa265c3bd8a8914fa157c2b8834b03ee01c418687230e4e06643b6873d0c82164c1268594812b14c429c85c3074e038c02a809514d22984535838f14b9025629c80550b86025455685cb15362aac547855f0ae204f204ac0090a72015426984af0b860ea419e809515422a5c0fa89a48753170c5518ac10abe0f6c1248a98872314e402a84af20160e4440384d30a7200242e183a907560cf43eb884503eb176c1a5845b018a09cc1478fff0c4a07d46e943ab8b86213c1c7883a8753170c428884710ce17c41d44055954e2a7c53285c315262ae42af80548753116c2af83db0ea50e9e2e18a85151229f4545838f1501038e29885390b860e8c1d380e314b215945348a6114d60b6c52e4391902e206441183911041038e1d483c50cd20ca42f6871f0dba0eac55680e308ba2a621d5c8571ce6211a1d4ca7314f229ec1c88a6e874f170c55d8aa714ee17b42b286570d0e1b8c3878a650aca0f5419483a706fe035424384bb08b6119c42043a387f60ad217ec32b05f901062e180408737174465783eb1f010e562e6813c8723170c1c7c55f05b509f6195827c869f0ca428c866886230d3c1958310871b0a3c0c4431b86361c7a1c4cc6b0cd50cf61ed833c870b157c56243838bda1cb20b7c3db02dd0d5e2af83db09761d0c2c943558be6141a13ec34b0ba233e475c86f1090e1c8c13e8608869f299452e887509de000c2af85c307e2174416d8209136d0b5633b8c4e80b30b5402c434989220c32104c4d304110d0e1f88e850f990cf62af85c3065b17b42b8874085232a3c4e8871f0de61c5c38484d30b860fc422b85d103ee186c20a829113a50c462af85c3061e1cc4344864f0de61c6c1888f9f08221154573431f88c2172c1a584911d710c7637886f30e3a0c4a18dc6f30829040e0818f67076d0c6620785a70b52247427d43138b8613d427c85f5051e18ea188c5ad1b490c3e2d385a910ea1e6c7cf422b88c20c3c5f085a904561c7a187c5c31e4a0a4c2074307831a0a4c1f042db8bda15c43b242d59fb21f52169c3db092205da168c3db137905d61728174842309dc10842b582d205740ce40b3816605ea130c3fb04c10ac62e18eb6855f1ebc3d18db910150a2647e8751120100162f082ff0009098638c82611f62344a048c7190dda104420c85ad012109fe4a78c6b129509f62b583bc84ab13bc5084237913a253c5368fed046d08fe28782f1087606ec80b422b8de63e7a113cc1106f90736277855f0ca5008e73b802311c60cc4099c38906be0c7a093c285039a3d42069c3fb02660e2c093819d02d204c40698bcf0c061cba112c5e300121004157421d96762212010c0211dd108261048bba80a3159c028421189a60312013c5c30d0e19dc34b8199004d01161c58044841f17b42f8892a831f0a240c7420b8bda1aaa104c28f0319080634a903f156d07fe38e8dd083f317cc56e41f789a6261202bc41f00ad051e2d38146831f13ac0c741a78b760b420cfc5e503ed06262e183b082f7023477040c58be203120bac1f50a3505be2e68510829704ec22741398756090207eccb1080203f2096c3390666106c2f0897f0a15038e0718ac0821f0fc44f640fd8562114206dc5bb01b6109a07dc5bb05a503e685d8347061e0e42071cabb14f629ac8208a98813317cc47b40818102026206fc8ed030a03661a58a1c8187356483b88e6815f11747db40939eea0952047c2df1d9902360048f3880ff1784181852880f306cc326407588c22b12035c5610abe29d2028c195031901361f9892680830cb43ca403b841e28a2013c5f10be6250a004c5310011006e14f81ff0b81002617582e3001100563a485750fb5003e028831c8013002400d80150bb207d40bd40098a6e009c00d800904f600ec11582e9002a072429c8b9b001e052c09c80fd0082421201dc2290029009e00d800904f60ba400a8537001e089c0d7819f034e1abc026401b80ea0a7400a8e99045201d40e4803b05d209ec10c800f0a6e023456d811d0192114c00185d90a72))) (q (q (ReplayFast.packedGroup 6 0x46447e41cd84f6176c2f5846f0327064c1558ecd1ea1051e0a382eb02d300dc12a4147828e3a6401b819109de14ec12a827b035e18fc0b4846f060606720dec1c9032707547a84147806e051c1718254828f00dc13881910bb613bc0e68193001e09ec0d780c91e1a17ac229811d0a7618fc0b4846f12ba3b641f683b9037a051c34d8f2515ad073601b82710322176c2e184ef04aa09ec0d780c91e1a17ac229811d0a7618fc0b4846f12ba3b641f683b9037a051c4a5819508e6246c2d7890e837b05cc0b5821f03d611ca0cec5db057a0aec28b844882d3047c15584e682630cac18c41278abe159c46e41018bb61a9415c40fd980e07c46be40538bb6014c0ea849280a70a1402940f381e61a8c3ab8c1881e707ac0f081ef184d025621f82b68123049483c407f871605a424085b70b7e056448f82bc80ef3d0c31c407587ca36b46778c17022e0f6202ac46d1d85014e0a982bc8083066403840378012170c27785390bb6010401b8b9b0a62014c74c82290006114c02a81cd00ea01dc1958ac5047216a44e08ab7019e0c7203bca870bde141c5404075839a2a2455c832b17c21c7c3798cff0472268a02ac4ef0006170c321805500ea0cac5628239061e214a03ac82f106a17bc2834053808200dc2988b9b085614e40ee85c300ea073403f8091012a21d4535898914ca299c32786870b960cb461a80f30d1e19d430284d30e4e1cec03b82531a5a16540298ede812b170c0808a8b205a2a14148832d0c9e134c1b18264812307345558a890e9e118c5628a6880ff08a401b4075806e2e6c29c80410a6200242778643045201d402a87fd00fe07d4195821c80ff20e419e882e80ab208441b823910c900de29c8041006e14c403f40378082176c29c8009006e17ac298845308da170c04881270bda01542af86870e4a1cec1008095064222542b780fd0e8230d42e583c9079a0dfc1d98a58824f2b045358abb15161ecc1c689ca812313bc321809081fb2a145328a9313420cac0678caf07e20c6a04aca87156e2a5453389a30656033c18f4055952e2a2455c8a6907362af201bc041006e14e42ed853100aa0e447038b6f0b8602540e68aad15562a6c5308a8f0cf215c424b821a812b170c5b781cd0d0e1da404a80fd1f761d4c1ed8a5d0c2e299a07ec3a914d5025634386f915822a5c3738aa10b9a0fd425a8f1e806f00dc04a40e38bb616fc7a840958a7214c407183a6806f14c420684710a7201042e18037155a2aac55385ed0abe1a1c5308a8f15521c943ea40378b86049c2af80950bda03f4100856f1ffa00dc61a874107b60cba093c5c315822a5c55c85cd0922073455e85770d1d03f655b8a9505a6299a04acabf153229ac02c8aba8123170c400880d1022200c3e485ef09aa17341a14069901a1ff44038811100612441ed85cd206501062ed85390012170c27780411d32114c298800300d22e6c114809501fa0244098855f033a0cac53f8127150106764e8871f0dba1bcc38981bd20a104c62778aab15120cac55089a50eaa1bc438e8be1059e0b941768a210cc622aa048c091157103f62988038812b08a45cd84ef000614c429c80091002202c403880f0656157c11587c881232a1454f855f200900e62ed84a704d600e4684878b067603f2034c0410b6608242af8091008214c41af84ef00063a6422985390012170c04a8069033a04c44e289cd0ba20d2c1fa85f10cae193c34c87230df610d47f983bc8263134c74c84530b862a3c54d85d107ea17c409888a30196085438f863b051e18e210ac3f50696174433286ff08723b1408484871d8e3c9c50c4131951e17441738a1904ee04c431d419d9d32114c2ed83db0a0e17c4546834b07da2f1a098ce9908a61bfc762848704290256104855f012213bc02080030a623a6422985db0a7200242e18aa7012a008c54f81278be2141a04ac4ef00062a9c1ed855f08a6170c1f28a770a0e0ca42d38bc5097207b408b8b9e80473a6423783fb0a62176c0938539001202540ce81ed066e0cc40ac802312fe0afc09881fb054908262778041000614c474c84530bb614e455c8a970412151413e8a888413002429c804109de000c2988ab9152e01a411389a50ba20824550422780122aac4d284d30b8613bc1678aa105ca031413b8a2080d301a402040d3821a10ea048c041012216cc0208e9908de157c29884530012202c06987d1107a1744034884904130fd42f8820880d301a474c40d38abe13bc00185db0b86141c2f985a901a6121c793891704a1034e1ed8357097615ac3888ebb0df60bfc161409587da3aca048c539101d020e17680d2808314e40418b9b0856176c00485c3012a14c4114830d0122157c080887514d62994269857100822964530899308c60c1c398874107e60c841e68eb314bd04062af832b08ca3e6c08084d313a21c5c38f8e790e121b74389820d155a172c2b883090c82393428683d307ba1e043bf82570935083623281bd87b6089a080c24d157502465558a691572134c56085cb0bda0cac2328041134a13bc048813d14f21c3c5508401071608340b485bd090e04040de430d94b62a145458a89067a2a02148c30907b62a0204ac53901062e6c0048531045201d404a880f0abe07d410e832b0ff908762f6873083eb208c3ec8857065608aa09ec3f30279) (ReplayFast.packedGroup 6 0xb8c10a832b150a0e0c56e40af80e2003c2ed85eb08a600dc2e182eb045202cc05788750ffa29ac4a58a5d1132159c10e40af80e20bac0b9800f0452025407e852f0bb609ec01b81eb015e016c2b38873041a01bc0b38fff181d02ce297827b03761cfc1a840af801e08a403882eb012a03f42ed85eb0a5e00dc0f5805b015e0b8c0598167112207e445340b385d605cc2ed85eb08a614bc27780b30cee1c3c82381cd14ed02be22985c3015e2aec4538a930bda08760b38f1e815f114c11383290642122c38b871f0dee1c4c057822b1f66227c84881090b960872115c17308a608ac1e684be815f226c53d80af14dd08ae1dc83b30896424c10f422789fa1c7c36e871306f2089c1a58abb015e229a113ca990bda3a8210ec34b08750736297822906be0bac0b980b314de0d2c6bf875f181d02ce114852f01660734037859902ca057c75d40b38a5e08a41af85db0bd609ec0e6806f053e02cc20d821e841b255c1a5895083d708a417585db0bd6114c297803709de07ac4018789055e0b8c1af87170fda0874380834d0776201207ec5db0bd6114c297803701fa083210ac5c306320e0c750420d91a61e8c47e88f9120e159c195848b0e3e1bcc20c80cd03e70bac43640fd8a5e09ec07e41bb839a06ba083c1cd045903f611485db006e234c47c890711fe159c269848b0ba20d2c38b8709044e143a007c071012a00dc07e820d020e13bc00785db12a62aac4038a6115023f5402d8465065613f438f87210dba1a14349837903e60d140dd8d810ad61424553852b09c62aa411984d709bd041e13d803709de0b3c0838e990006114c237853b042a2a2419584fd0e3e1bcc7cf8d5907de2a842898936842b0f6c10a805b0456097c16a410789de0b3c0838a6915122b0410d8118820f09ec2ed810710ea296c3fe894b08c6156c337410784360f6c10a805b0456097c809859706561cec39e873915161c6434186d91cf2041c27b81f306f62a1426885a303760d1415d85ff0a5508ae4a7827f0656400a10ac7af1002097c1959006841b03f40388095006e13bc10a800305c60834497892111e60cac2f98ea2842b00dc093820d12421e9c498891508ca0462106c7a311fa23e44858131865631b436b870f041903f6038827b012a176c01b84ef05d604c410a82e30a7603f44a98aab14323f5405a8aa9217a3a0c7a840fd85c613bc0018173006e09c413d85c3059e08ac02d823f047222ac0b38253077606bc78680fc84a7288445581730c2a2a84092806f180108fe4ad887300fa2502115c80f0f5e1fb41ed825f0599085601b809500e204c42ed821504f6254c555880714c22ab47ea805b0bda170c11583c6842b00dc098827b0b8613bc1678183042a21d45348a6b1296097c0838e7f0bf606345328207033e1554533421589de0b3c175827b0bb6170c233805b042a08e44558ac102ce17b478f8229152d08e61ed825f0b2e1cf4115c68303e6089e0dd8f50842b13bc16785c312b621cc03e82e31281060e3fe880f0f5e20441ed825f1bf504c617585c309de049c098800305c6240c3d1890b10da01f4478413185d6049c2e180d388e6240c48688f9121607d42f68e9080e302542ed8037026217ac229852f00e211bc06985410402159c08e81830596265c08c89a68307159c40081191021034e27780d30006234c3d188e111fa241c2b380cf06563cec24540d383c2234c48687a311c223f42b385ed030501c62ed852f0bd600dc11480d30402159c038835f09de000c0d8821d0596016c4cc89a10696085210ec4ef0006200c157880b0ba21c5c269834b0e12143c0f4821580de3082100cf7d126501c601b81e108a600dc27781b1023a07ac165805b134e26644d085cd069e01c41a589950ad63cfc6b3806f06ba30820f5c80310220abc40585cd09221c5c269834b1cf21bdc384823f04c5034e2ed852f0bd600dc27781b103d608a41af84ef0006114c46987a311fe241c2b385d1091601c41a587170ad61bdc7b9806f090e034c61041eb806e08a42ed852f0bd6114c0f088d3121a1e8c47088f911fe241c2b385cd0922122c1a587170e421bdc353843b086a041414a4131806e02542e184ef08fa07ac10082151d32000c229813111f908060f0811d0402086e233846110010806277847d0362170c1008131100108560f0890d0bda1e8c470818311f907ae01b81e109de02540f580030452085416083db09de11f40d885c30402200c3e487af0492097c402821b0b2d08560f58037042a078210dc2610e75085601b82c109de000c1ed822908fa170c47f8249041312ac48041eb812a08a401b81e103d60474104846702d108260f58037058213bc23e81e1036204740348201858209c4165805b1266097c0378c1c80d30f6c2e1880300d2204424882490bda126440283a30ffd07ae01b82c109de11f40f081eb03eb1e8c23388f883d7170c48688f911fe17b416883db09220924484849912020e8c47d41e192062674165880682d3116c40141478f120b2c43e411d8b12264a04ac5db006e13bc0c881470bd6114c297816904f606bc175811d039a11a456d81c903c2075415d82bf088602547b9858109d907860f581c91e1a159c27988d303c207bc0ea8c2883d703240f5894b032a23e20f5c1eb032a253c20b8956813317b404c41eb921a)) (q (ReplayFast.packedGroup 6 0x11b42298b9b009a14bc0bc811d065601a4176804f1332078c083404f832e013c70d8f3a80d3009c00785db0bd611b40bc811d065601342978453173600dc1008bbd0e2e1c7c36e8069028e0b9c03f80790b66073203fc2cb00b6041c4cc834b06f101e63e4810710061fb426985cb021d01a61958bbd0e3e1bcc0ca856720ee29444cc404d801e176c2f5801b004e13bc01b853b023a11b40bc832b08fa114c02681cd1152191c0cf404d8bda02b2013c00f0bb617ac2368453173600dc013852f012a01a4176822711fa23e448388ff009a0cac26983f10696174437886eb0de61c7436d86f706260de421c810d0f3d01a601b85db001e2e6c2f5846d004e14bc22982a111fa23e4483832b09a6234c2b38be10e2e1c7c37b87090dba1bcc47f83f106961744738841506f210e428783bd022e0294108404d865641dc70988e4808b0e1c02240278036176c00785eb08da2e6c01b84ef0a76013413d819f11520ba4229812705d60b8c47e8099004d011603f84c10089013600785db0bd613bc01b853b003611b4229804d058211f447e88f9065609340e688a905ca16142ae80ac809b003c2ed85eb09de00dc29d801b08da114c09388fd11f2013445486550b0a1574562404d91f2049c08c81cc804f2b1443787a5028a244a00dc5db001e17ac2368453173600dc00d852f012a009c0268079023a0cac7d3806908220e0437889a30e3a013a034c07908a60cac20886f10dd61c7437b8691037a013c4cc9043020d013e16586b11015013601b85db001e17ac236801b0a5e02540bc80278bb6003c00d85eb08a62e6c01b84ef004e013402780031f4e0e04484404f801e2e6c01b85db003614bc013804d0bd6114c107869111f2241c0e6832b09a607ac208813d0dd6239437b9042804f176c2f5846d00d1006e00780c300360ba401b82c1001e2e6c061801b004e176c2f5845305da00dc34885f10abe013a03cc3f307e2270c165883a804f003c2ed85eb08da05e200dc5db0bd613bc01b853b08da114c5cd80270226006c5348b5306561044378871d177a256a00dc03704f613bc171801b0006072c03c8a45070901e62c2818a8037157c52486cf09de0f84064829f00f2006a089c03705d60b8c13885c31512296c2af8a7f0226185444e88011426253c02d8125032a097c601875f1ac5044e2f88a8b113a284c1e58a7c804f176c2f5846d08a62e6c01b84ef02260804160869108fa06542f8817907e60b9c01381cd000629441958999123a344a013c2010bf6097c0ca85c3004e2b140c68e7f0e76299c268820720ae16520bcc475132d044e01b84ef0362176c2f5846d1736039410082c108fa09c40a3819504be33c40898997133229441cf404f8b862b1434486f3009e294a061c00f006e030c17484ef0a76049c48585db0bd611b413d84ef17360bac22988fd009a05e4001832b08221bc438e84fd1b4a064426881af0b8202ec31f840a82f3083c56283e110de03343d240c3801e08b4176800f0bb617ac277803708da114c2e182270d2211f447e88f90be20cac0bc80c2845b176c2f5846d08a600dc093869111fa17c456288f884570b2c3ff4227828e21b210ec00314d5078e709834b0ba2078a10acea91c25084612c8eec80d300dc47e400f80d2003c2ed85eb000e11ba104c32b18da0822056c67b0b5a02b2104c6d7215a0df2034c06905d2003a062c1cd0bda1a1c3b488ff1fba241a034c00f0bb600dc27780691d32000c114845303c20b9410882ed0a5e05cc1af8209028e03144cc87c900b6059c083834b00de303a062c52f045213bc00185c30596202c3f6880309a609dc06284ab10090826114852f06be0bb40b981e11d32114c277800308e608243cf88e511d6237c435834b00de303c08b82b30956239a104c2290a5e078427780030b8623fc48388f109a609dc06282088423170c277847d058207e410683551319083616583550fd907e628385f311e101a6007806905ca07e401b81cd03c2176c29785eb08a608a41068999042204061fd84e9092a0402108c5c30b9a041c08e899b09a60d2c82180c50dfa09cc39184790c49083601b81cd0bda07842e1819705961ff4401880b0fda0f142488ffd09a609dc3ff880d19d603141f782b5100907e61728037039a078447080370452176c29781eb0bd6114c47f849103f213a41768473079e0bc408041f98b86241c47c88f1042224020f5c5cb0b9a24a2034c03700d2073648681bda06e269a034c5db1c0e01a20b4c7cf059605a43fe4069806e0784277847d058206f41148037058213bc23e81e10b8601a42f6899313320f6c82f4069859601a43fe41bd8bb6381c01b85c3045206ee2f686890e2623e447f83db1f71041e40582cb134103f62e183188167157c1aa40af91fa0cac47c409584f60bac0de8071853e017639f8f50801f02542ed8071001e17ac297805d015e114c4a9880714c22a0455382eb0ace0cac2458a0f114502be07e8037045202cc2ed85eb08a614bc4a9880714c22a9c5478aad0ace016c245834b0e2e1c7c37b86dd20860de454d8321020d017604a8071001e03f401b80af0a5e017443a894b15da299202ec4ef05d60b8c0b981bb0ace0d8402e894f0f5e21cc4fa806f0656016c0b381cc8377176c2f5852f08de114c2a081ba839b301c70b8c0c8377) (ReplayFast.packedGroup 6 0x3c02a8523026a27f40b984af1f8201d435080b080a7010c7e0404f806a001201fc8a509b6298a01ac27b0012176c04a819304f60024038400580d20014003800505da00d42d9803f00ae00d402a809f07e20284305834b0ba2089c061805d0a660b0407285db0bd6114c00281cd0bda15c40278321064e01e402982e500da06440d5807300fe0bc40ea86751ea2155c139897f026603444d1407f83aa0ae2039c05701da05648138487092e2bfc348406d8a0a003426880fb0a4a161c04e822102b238646b98d0d05ae052a027c57107e20d2c2e88cf906ee1bc437583dd0db61c8c73c86f706f201b43208e33087100d602e8533000a001c2ed85eb000a017401a807909c201cc0278fcc80e7001402e80351e9a11ba01ac03500d314b402e4035807e0284160803500d20784062860b07b611bc02b8e99006e073201ac03f01420b0430581e107b6176c02e800500e608a402b807f006e073474c812d084e00d41d2407989c2068428240738b76380c73b4069800e001202ec069007f0014003803e808b097475e8750807f14e429b803f001e2acc54880550a622a0c557804514ea0174519807280bb003c5598a750ac201745484045800a0bb4007803f0a6201142d98ab4808b003c2ed85eb08a62a4402a8a8307e21f4c20986eb1cf22abc559805d1c9a155c24b8a9d008a2ac201fc00505da14dc0528173001e2a945598a9113fa01e404c85f90a620f940398aaf06be00fc1a58daa814b14dc0078aa5152227f403c8099154a27f4559800307b62a440b98e9908de14c41df835d155e0d2c1f68daa8133003c5488ab5154a124455984bd0e1a39e47ee8531155d01e622d845d1035001603c800480af23fc4cc82cb1005014e47d822b1329001604c8057000a073405280550a6617b429680c3013e0b042b181410ed2014c0508e4d1daa0cb2029c05305e21904050c107120d026602b8069801e18c202bc537000a2e6c02b800f0a722a445418069156a01e62d9800480d3003c167805d933e17b47bd880880af015400240398ac619f47f440378922008e25d83af1c9900162ed806900ae3a64229802303c20b0405285630c16001411480c30a0e17c42f98691094e3c9c0fc820d131900160118057001e18c4305852d014a078474c806908de00dc00282c107b63a6422985b1090e1f2c06b40378a5a3a6426e80b48047015c74c845300d2176c00785310a6e0b3c5528ab30006008c11480370a0e17c402e8a9d025600e41f3405d82e627f407287d31739008e29b800f00d22acc55285310142015c74c846f001e14dc03482cf00460b9c2ed8ab3154a000c22984ab0f76141c2e3899e804714c41af8e99001e14dc548806915662a9400183db08a605cc4fe80991d2209245d68baf06960f94405802316d1015e00780790c62015c114852d03c2030c30580a500d20b040e683db0ac617b47e5832d120d015e03c80a500d20b040f080570186017204fc17911f9017603f860b0ac607342f68fcb0375015e00780790c6214b4034805700f2003c31880d3013e017206bc563158e1d4c12f85c711c101762ed806900f2015c007863101ae02d4007863100ba16fc14284230cb222e202ec1e100fe0b0430583db001e18c40e6805d0cce04bc34884af07ca123473740d78dde036a05ac5db009e141402e8ed30b7e02d204fc1e100fe0b0430583db014a158c0e685ed013e035c69983e507fa1a44257848d17921d4a069c5db09ba034c02785ea81a7137406985db001a3b4c39f80e30ae5034e2ed801d03aa0a1a03cc5370a62003c0348ab3156a2a9416780d3006e01e44cf8101096e0cb45574079954a00dc2f6807881a708a406941018b8e17b434387691c9a2aba069c00f00d22acc55a8aa5059e267c2e38aaf05b62a42050caaf1522298c02c8ab080d3003c29c85330c61015e02b852d00d2015c29b81e080d301a40e68227058217b40528563014208a4061860b018a3a4406981670305031610d860a818717140bc851e814b080446940a180d2089c16081cd0142029444f866d02ce0b6c40540a580d20b04050827101ca05cc17d846f19da2ec46c987a904be0312050c10100fe07340b98691014a1234239811d0402097c05040b592b225fa052c1cd0bda1a44257848d17662e9203fc16903e901a629b8057801e18c45528531001e0b3c4fe817300d2015c114803701ca1f4c5ce807980f201fc54140578506003c4fe81730bb63ffc04c80a50bb6003c02b40a58bda2eb443a8abb06962d7204cc5c7175627544e3834b136101a600782cf13fa01a41148037041601e403f88c114b628ec5a0807d106101fe2318461103501e65318e91156501a616785db001e27f4105899f0b8e015e7038ba50d8a3a440398b0305b62b92027c5db0672106c19983a0809b15c45c640378b8a171c4dd40278c7e047a00dc5e51ea1003e2ed8037001e17ac236801b004e013413d8095033e14bc454804f05d2114c17582e300ae01a443a8a691296156c44c4069865613bc167806880af114c27782f700d20cac02b8a690f62208c02285fb14cd01a62e18319015a06542f685f31291013e007801b0bb600dc2f5846d009a025413d819f115214bc0138a8905d22a2c2f680370b8613bc17582e31426253c0ca825f046e02d40228a86809b009c00785db0bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x240ec8d0900da057c0468e9900de11bc00a808b018e0a6405140c7801214bc0ec87a3052e27ea046c009173601bc1af874915861e8a043c533010e3424036815f011a15147ba82f8811b021c2978e8d0a663a642ea808d1f3211bc0188d2701ad021e0438487064214cc74c845300123b440b0808d1f3211bc17584a700620b8c05187ed10021e2440281250e9502561748ad8811b3a640048ed10a5e00140ec85330baa106c21082e901461e8c4fd804b0119021e299852f1d32175400485451da202540b082e903b20bac56c8121014627ec3d1406388b605a2017cb9b005e17ac2eb835f00c61d6a017cb9b001217a4063802f010e36f46e18367098e36fc6be8f3d02360602043c009010e05ac00281151bbe07a43d1811b021a36440a98d38822b148c6d940879736131c00280870236045c0868ce3211a345a043c00500121e8c0f4808703660d6476b882a810f00240d1852d03ae0d7c415402f8bd2031c2368b9b096200246228c1d187e131c2608c09189204bc0d6850105d622040438be517aa04540178143064e1e3a097c0050366042c1ac80ff20962fcc0848802818f2e6c00480c7004a04f460e812f06bd04f61b88dbd027a0a5c7ff413d804a0024097c52d0a4614540d9857e8083159c020411387b6008a01dc335007604bc02380bd817a10a2050c46d0a6902460a3818b027a065417280a10a620b943fe8b9b05e20bb404982510abe13bc2e385451d32114c08985f7158a1aec3f880910f1d06560c5824b05ca14c400287fd005a202c408819381ea19020c6c55f149208d4405418b831606345cd87b6831b1ff409e84ef05ee06343da821506562f8429887be831b1ff409e87c109de0bdc2e3846d0a623b0c3df87ab04ea063438b8be106420c8a0c6c5d109a61c240fb87c301261ee42f8902883171e8c00282c50f5504f6146813c8307119c2328a80830303cc3d1417f89fe02ea0bcc45704f905a61ed8036806b14bc01a414b800a3efa0a3c0051f85050600488fe826f012c571412d8a66000a07ac4d30abe15c43b4876b0eda1c64393862313a234b41b1859281d30cac39840d78c660a7a049c093093e160c06b853104dd035e04980d70a6201ba06bc09300da1d1424f85830372056c24080131dce0dfc8478409215e035c2d988d705ba15ac07a80e905d618a4414851d025903a604985dd093e06e485782dd0ad6235c09b815b211e1204036874501ae160c1bf8ee7002603d4296800302be114c07280e903920024174851d044203cc3ce81e70f4503d6296800302b6057c036802b09b605943c9878f05fa1e5a049c49f0282342407a815b012503d60a0906d093e34242d8815b04b60fa2049c49f01ea024a0a2cfc320760b244c34141893e05440aa8f83211d04f629c80e2826b0c843b941338abe15c40fb8fd90b2503a614e80e8825b03cc81d412b800a2782093c0050c2223ba08fc00513b9047600289e8823300143ed411390762134416884f0f66212a083cd53021a3c5c63240cd819a032c4c540e3800a038a02fc2e300be3a64083805700de04640a98a4f0225046674c82e3020e015c02f806f18a6367408d8113820e1e8a087c2e904e1041e78680fb013a2b8202fce99060a0b8c037805e82030b9c18240fb9d2a076202fc15f02aa017c071cfc30f91036e0ac81611fe211fa06bc3151e2a0eb43248102806301240189062817b039407080bd0845034e2de85b908422362045c445087a022a068c5c30abe19e2062c4571a2102c62ab903280a7292c058805280bb017439a40c38842418a05ac019214d02c61ba836d1c81029653480a51326171c002887513ba0b1447c85370a62298c10e8a650abe19e4057c5710b9e39e4384864105460e4a052c0050012073a050c0050609027e0a482ee813b0ba413440998c6e03fa03ac0750f460ba4297827100fe01bc079407f8462356a03cc0690f4501d6175807500de2e6c39582a480eb0bac03a85d51d321cac237863500de059203ac7990a8a1cac76882a480e7378c0f48c4a80e30b7c0c0406980d21eba036c15502ae3422034c25f101d0176216843080af41244864053989a0da4628404f85b22a5a021c59d1ab500fe22f88ec805302bc482401b894a16c2007c01d002e06da002c04f0a5a00a4002804f001e0024297801b173609ec20185e705d60ba44fe8173021608a42f5875f14c6385c4ae819d043e0f9401f8f7f0c5e112427180531ad900fe1718009192e145c28e8135008608947e04029800a013c00780090a5e006c5cd85e704f606bc17583f913fa05cc2f58f0d14c607144ae83ed043d006e00d852f009d006e00d852d009d009e0e1874c803700141758005009e179413d803f1d32067c014801b004e18fc28b846f0b8222a474e4029807e003c0028009009e09ec0cf800319660b8c74c85e5053e0ba40858f1302fe06cc7a88029192e145c29180430b82069c1db86c100ae0154454840a80af27f40b9821e807f003c002804f0bca09ec01f80c90036009c1748a8305c617ac1058517026a114c2e0898107de0f82013c04f000a09ec00d81d1004d00fe00780050012013c2f2827b05c60a7c17481b3021617ac7a885170a463c4c64b80290b82010c02b846f081600fc127862b057900fe1dc83b7098e11ec01f40578bca3c4c0d983bb1cfa) (ReplayFast.packedGroup 6 0x140a389d713c214e429b85f313de03a44f4405b9736001423685450bd627c40a389e30b6e14e429b8423014a27bc09a89e880ab014c02080cb000a051c29c853713de27a402a819905ca24e2028c1270a720292020c041000a0b9c444404180a6014402d8049000a14dc02089e90a72029403a8b9b000a27c44f185450f66278203ac00513dd010629c80a50a6e001408e89ef0ae2172c5cd80050abe064c07a85fd13ae1ddc3bc89e305ea07dc02081331dbe1c0a02dc00513ce012429c80a50a6e016c00289ef13d20cf44f8405b809214e405285371d32114c2ea80530b8e00140a589d713de02cc4f440558abe0ac42d5807680a700144c3405183ba01260028144808f134c028403f82a60584265403b8f8a033444680cf10f500c651887ef06e60db46f5402788b605ba003c17308da00ec018800702ae009c01f8533066a0e7201fc2e905da009c02480e108da1324055833f07c62f4c01f854d0b6a17aa01fc58d0a92175c05d402788da0bb426482e90846009c2dd8213014100ee17482ed02e611b40ab84c902723a2c191403185da07f40b94027817a02141db401b82aa1a02003c2ed02e611b48188053003605b4176817305d2001c0a98047017a009c2628f951ece055401887330a6600ec1f4403185da0ba402380e1017a02ac1cb81a5212e288c2a182e5047a001c2c585311d8635940528031007e0174527880280a7006c0b682ed02e63264789815304820d1c07c83fb0126125417482ed066a1ccc003810305ca01542988539014a014c50e803f00b5006e176817302a2006c2508d7480370bb40b9846d00360bb4014c4c902e5006e014801b05da05cc17484c7017a10a400c89a907d20b94110859f048d00a600d82ed05ca05cc01384c7098a054c0aa802902ea01d42998a2704ce3d0431e40759d1600a40038f671f2a0c841f483350572150c2c5853105ca001c10285eb047616dc21280a5006200fc088805d101e063441f4031891e00c402d805d149e1f8202dc02d11da0d2c083403f805a00fc0c24031943a017451b8b5e80533e5417282ed05d200a46f98f71048d00a67b882470442006400e80e100660602013c2ed02e611b4264401b82ae0bb40b982e908da149c04b8429017a26a40444003800a016c14e82e900063a642ea86350012016c786807f12221514049803104e203cc00d853b004e00a42de84e309ca0bac0e286008053000c00485450f463a642ea863500b63c3448882eb11b200a43a6401b8006016c2ea8b9b0a8a024c00d82990176071a00dc0030a5a00c426e801a80b7000c03f85d512223a6401880090c6a016c03a829f0a7616f4174809504e2021a02dc0031d32175431a89110a8a00c400481911e2605943d187fd05d209c40348137005d013e1748136806b013c12f80ef1271000e74c8005006a14b4001808b08a600c400480f707b6016c3d182e3120a23c42e1855f1dee07ca02dc0090062043c0188e99000a00d4395811500fe022c2968003001203dc1ed810d08a60b8c08d805b0592042408289d713d2170c2af8ef71112048406e80c703ca2f8a090c3890255046e0028009006203dc01880c705d201a2063c08b006a14b400183db000a01fc08a872b006200241f680c6821b0434069411580123c4c7868074821b002413740f79216035e40782c913dd00d60188009006a14ea069c0d303ca07a45f940d397e207c469440c7988a377c69c81e9021a1e8a01ac2eb000a1cac00481d91d3200c401a85bd012a031c14b8009021e03ca063c5bd012a05cc00487a302ca0a6c0698504812b00247688f130a0900d6004800503b23a6401882e904e200d4237835f012a0a7c0cd8f0d08420f9407980c711f102562ea81a3035a140473b85c0806b002401882e904e2001439581d901163a6422985d508d200d483a80d7053e3c34079809481af1404241409582e6242c3d188f908e605941ed80c9097e1c3c376828881170014045407f801201fa045c0091fad00d62ea80f680630234018402785f2009c3d1403185d614cc2978e990baa0024045803503b2035c01885451222048431a8095010f05940c040318baa14cc0458e990012035c018841b08421cac0b982e902ca1e8c079804b02f500c604383cd0b4214cc04583210062002404a80f312461a54492408b810e0f342978e99025a1754004808b000a076439580150c6a031e002872b02e60052045c0310a5e3a641af844706b611ac2348adb02e6059440040319d3214bc2ea8009081a00c41af844706b610f4045846b15b6335c0b980d702ca1e8c14b80f280631034299852f1d32175400480c7022a035c04a81d901e600c448881210c6a05943d140958a66002404a411584f6071431981ae8063103429980c71f320024018872b054a1e8a06bc59b1ab5031e004852f010e0f34096800503b2103429980c7000a17545cd89110aea27a44f5817913c5031e004852f010e0f34096800503b23a640b9846f043e11cc561859b11e9028e0518c3f03d23762051c1e51105021e04385991ab50236004806e810f0024037812d1d32021c297808d09b200140b0800903b215d406384c30145031e175817301471d243ed408d800a0232045c08b06bd0236004852f03b23424043812d00da057c046822900de0d7c00a408d825a14bc0438f730b36)) (q (ReplayFast.packedGroup 6 0x6e00085d51d321304306800306020bba000c0011d31005603280348003000478980010006006c00a84c1000211b4263824505da1754049846b00e200f40108024807b000c7cc863305ca16cc14540258c2a0152010c0251ee50056235801506be14b4000846b002a0d7c00183590a62008200ac5d50c6a00041228003002a00c62988050802b0004049846b0baa11b40388035007a010c00280310e560052021c2f900963e64078403d8006000400dc1a500a1000674c803d048611ac2ea801b20de01fc1e6804307d20bb41378103040614dc0ee872b04460154190800308da03941cc803508a6024c0318165010e020c3a880010de202046344055800611b4072872b006a136c0b28788807b02142ea824706a61294364846d1ee618340498155060641bc180803d0a96029c85783e900620edc7ca820500a9021e2368022810b3a64236835300aa024c77285d5000a14c4018820481071f2423687d3012202a203ec7bd01221f0203ac075100501e6562803480eb00440a0804080e70044481406d8f46015c4b640698022015a031c06300d2266c00289e50a720b14480406380c601b429b8a9d00ea2a842f680d10a6202bc54f40698012018e008890080bf0dbc01a405386da00d2027c375006901361b5803480930cac01a4039807215dc2b68b8e808f2e143668b86807301345c54035814a00442514031811e076a013c0110f45008e00888fd00120104400401183ba001400b81d300920ba400b817d03ba001400b90950092008c44982e3004e00d400882c9005a1ebc0348dbb1c0207bc3b1844b1879009e024803503ba043a011c1dd00a9005e00b8005005e012200bc1dd00aa00d400882c9000a186406b88110bda008c296880b0ae2005c40085c5007200c200bc0110592008c296880b03ba01544088035000a035c05280170116201a00bc0230a5a00d4052801700220b245cd835f1bfe1cda011c03503ba015400882c9102217b440480230a76175c70380110592077402a8811006a001406b8619014a005c24782e308d211b40168803004e201a011c035000a035c2af80110592029440080850656201c5cd90390159005e024801703ba015401a80110592001406b80ff05c609bc5cd802d100e00d40ee80a500de0fb41ed87671c49005e00882c9010e02fc05b8017053e1f2200bc0c1017e005c00e80ed03ba008c17282e9036a3d5c008808703ba015401a85c90bae26944d089a7131a06fc50f827905e60ab2011c1dd018202fc00f80350022042c28085030b82011c29685e90bb20d7401180a4808f077431b40358092000c2998011059214bc40488111016170c17487af0ace07fc6dc403185d21eba017c0031125008e01882a3027d004608f80050022021c4c3401180220b8c174805f0046379c079402380462e6c02f81dd00a611b409580050322013c1748095005e020c1af80db00f100be011805f03ba014c23680471736018c02782e9012a064409584530bf2001418285cd092e02241bf802f0a6632ac03e807301b23ae2017c1dd04e200d4017816103ca07c4619409583222e6c0ee80050a5e14b401a810b01fd02260118b9b00c6011c24b83f10b9a001411781290e0a1bec062843701da041401a852f0fcd01f6193886880f300d404e80230a6600140518ac306560c9c1f189fe806b001406b8b9b03ba09c401780d3006a01e202fc0231736018c0ee805308da04ac1f885e908a6011c2f68005212a08c402f852d0a2e01f4064812b000a0ba42a7855907c101f62f4800519a600142df8ed7053d017e0028db303ae41fc00c818705d60b7c345829e80a700140118b9b00c607742f585b700a6109402f845f0fb5014e01185eb0bae16e45cd806303ba0014095845701f6017c570829f009e0ba41af8f5f00c9011e02380498082021c3e44023810e01240118047800a000c4f8402380a617b401181dd000a03dc2978533000a0ba44f589e9008e24e2031c00513c5008e011807d000a022429680950082119c00189f113d6044c03184871c62278c226833b01a90256044807d0a5a008c0ee800501c61f9c00187eb0117018c1148802804700143ed80050112022c1ed807d0a5a010400189f113d6008c03184871c62278c2ec80ea8117060c0454053810e014a03ec0050112046402089e90b86157c17189d700fa0bac444408b88c21f7a044c00513cd021e0ee8146810b0f6c23082088107201400282c913c901fe0ad815d1a1100f601e82df044101de2cc8f7280eb00144f2406d900a2a8c02dc0030081016621f8ff080ab000c028c04101c501263e48041809214e4052807500aa010416389a500920f6c29b899f0b86157c098899700a2269c2ea82290a6226641af8911134203bc02c834b134601b468e824902ce266c041887c80a30f6c02d805080eb01041638075133201041638049014a269402a82290a6e265c098899e80eb010416389950092015429b8531014a267c1a789a080b7157c2b880af1fc901560248041058e26745cd80050a7214dc29880a500aa26944cf899908be0d2c077805b0f66265a02dc46d115a0d7c6a9405580820b1c028c531134101060298041000a051c29889ea80830144029807500b6015402085c7000a01dc02485390296275c4f7855f00f901de0028661009101d6028805500a6) (ReplayFast.packedGroup 6 0xbc29885370a72032400bc00708da2e6c2298003002d004e0178531000e11b45cd8453000614dc29c80130192005e020804b00ea008c40483f100920c744054013800e00bc2988b9b000617a4009835d05ce085a009c02f0a7214dc00384c308da2e6c22980030082012c03a87c900462024024855f002e10ca008c0410021002e000800300823e54005801185ce00b2005c007000601040178537101211b4011804903f61b847898ee5027600040808054800f00bc00282a9000e0044004853907d9001e03a80190022001c29b85311d32000c2f585b70b6a1724265816302c2016c2f883f50016008455a89f1134e157c269827503120c8402484230045002e24380190022002429885391d322aec4f580b1156e236c1858e750026123c211800a804341940bb8d5d016201ac0328ab08033000c29c804a802b000c0254011800614e41e68007099e011a005c0210045001e15485310a723a64001835f000e002c00a82fb02aa054c002801103b6123c02087e10fce1fa43f580270fc5005600384c88017001c264800500163a64003853106be05540ab8151004a00547ca8f170851005600c806300c223b2005c2e70052001e29885391d32000c2f585b70b7216d4003800b0846109400981510616027c0a48155016a1b2a005c1550a6214e41f68ec3002a05442f585b9007e0f3429b800305c239d40159039091e0104025800b0fcd00ae0018082802b14e41f681710a720fb47618e99060a00fc74b853106be000c00a40078a720fb4761803f1d2e14c41af8e9900060bb41728155000e00562c680e5005607ec789801480573a640198036802b14dc29885391d323e54101803d00ba2a4c0218adf002a391c03f8e3c802b000c2b8804a802300546ee806d0022005200cc0350056013c0408c4c8023377400c853700ce004201acc511c82014c7274011860a0024008804f010201a46264011860a004402b802b98a601347214015803200540338f130a6e07ec015818f060a01bc154803c8057005400481fb0a72080c2c3802b006a26447308e5b1be2142455c40358b0e02047148e5d0b221d6401080710d722e6c03a402b8b0e00d402f802b1cd501be0378e431c9e00d471d406f80de390403f8e3880df017c0408e34808f010402587c9008e052a036c53705c6014201bc02d006d018e042806318ce02046394063809e013473440618912187202acdc51c42378c32e8cbe806f017403a4017852603f2004c00300a214e4004400b80061f2400287df00920c244e880610fd61c7c2b580011d321c4c7b98fd30295002600180510a62012c00487c9001620242af880b006e008c02483091022000400b814a806f002400180510a62202c005880900960014114807500ee015474c8037115a20447318d51085e05da02ac00300a20024298880b045201d403b80050fb6174c3e4800b1012134c13a85c708da17a4043881106be1cac5e38d51054e143c6fa87250e8e06a2005c003001500ae01580490eb1011606181ed0bd205fa01bc229205e0c5a017c00300a1009e0238036802f0c3c03c40098082000e002801100121e8c00182e3060a009c1148011011e005c004802300e6118c01782eb218e05cc6ce808d181625b408b8159087e05840228062805f00440374027805e009c008808f00121e8c846806d00a9009e0088009004e1e8a037c00300122432013c00900de023c00b8a4f0d7a25b40b980dd08dd005e04780050006224c002801717360024013829d00db01b404c815300f501b63af86bc802f0b8c0018009000a01a45cd8005002e015607f908d05020a7a00bc009000a02341718003060a005c2eb85eb08da00443d1806d0d7a0bac02a4017800a0b8c0018305011a2e6c004801708da22b40458a4f004d005e00282e300060024034808d000a0b8c00183051736005c1758090802f002414f85bf0b720a0483f80ff002e1af43d140918012023400282e300060c145cd81c9211a075c00b806d00ab00240e48003060a0ba402a8eff04321d84469408f85c6022e0028003001201a2044c0410f11021e03a8807101e0d2440440859cca39bc0298c7080f301c403c40658ba2163c2fc857106160dfc0328efb092e1c1a041c041101100d61b1803481030da401a407f86ca00d203bc34b006901c6230803480c711fc03140658716018a02dc4a100c50156004809c80970104407404787b600d2021ce571c76372c7138de903be390a01ec03511da037c4b08d3f0c5900e629c8050805700e402340259aea018a010c4570069006e28b85210b810036054829307ed00062528000801714dc0284001800213342ea893e8003002c00280008017003474c846d00060b9c0724001807a024c0068e9908d611b40018ef31d3a13047b985d50002428400d85bd00160714745852d064a16c2005c00301ca130401280b90016053401040258006183c569800b00430edc1f4401b8176170407380190515003601e802100363a6426085d50c1a131c0008003005625e47728ee702be0b9c006816500fa1f22010c021004900f674c84c100ed009674c84c11ee616641f440219d32016c2ea84c100361834263803500023dd401589791dce0b9c006808700420cac404400d8a5a16c4621800c8043000c74c87c908a6024c03180871ab21bc438e8d131011))) (q (q (ReplayFast.packedGroup 3 0x11b400080030082014400887c90a6e14e425481c10076003440440118006014429b8539002d002e003846d17360004001802f0a62002c009902f0a6e01146ee82ed21120054263800902aa004400186bd0f9200640268c1f05262f9a00cccfd0526371a00ac02f0a62001c005846d002614dc1768003008a14e42f48321000205943e4807d05ce00b43f68fc50682053c09190790d6e1aec38d87711a2621743f2885f143e2162009c013001600640b2802f0a6e2024009800b003205940178539002a1f6c009800b0032059401785311016000c0008013001600640b287c9005e14c429b8539002e0a4c1fb88108033) (ReplayFast.packedGroup 2 0x90c172800c801f14c400080ff003e057c1ac8153211a1cac0ac8003001e0814172824500190046004800305da09b4028800f800614dc0078204801b026c33980888013000400380030daa11ac004400b88d60fb40054001805e14e400180010013011c1f680088017000c02380088003000c018800b000e)) (q (ReplayFast.packedGroup 1 0x400180388003001c0058001000e016407f801d017e002400d81da8013000439580ff003e057c0a9908d02b20024001801106b200bc298800f04da) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27468 : (runProg 6 (evenMask 217) (s27468,get4 s27468 0) p27468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h79 h94 h96 h100 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s27468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1012 116),Z5461,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u121 Z2121 121),Z6764,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3234 u64 64),Z7634,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z270,Z4946,Z270,Z270⟩,⟨(R u121 Z1271 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6890,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z547,(R (R Z5119 u32 32) u96 96),Z547,Z547⟩,⟨(R u79 Z1595 79),(R Z5692 u100 100),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u116 Z2590 116),Z7141,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3733⟩,⟨⟨(R u65 Z845 65),Z5299,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5849,Z1879,Z1879⟩,⟨Z2853,Z7405,Z2853,Z2853⟩,(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4846 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5518 u32 32) u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2177,Z6799,Z2177,Z2177⟩,⟨Z3326,Z7697,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4983 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R (R Z5629 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u79 Z2431 79),Z6923,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3566⟩,⟨⟨(R u28 Z566 28),Z5150,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨(R u116 Z2648 116),Z7198,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3783⟩,⟨⟨Z897,(R (R Z5347 u32 32) u96 96),Z897,Z897⟩,⟨Z1937,Z6175,Z1937,Z1937⟩,⟨(R (R Z2928 u118 118) u128 128),Z7460,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4754 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4871 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5551,Z1114,Z1114⟩,⟨Z2220,Z6832,Z2220,Z2220⟩,⟨Z3388,Z7777,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),(R (R Z5651 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2485,Z7003,Z2485,Z2485⟩,Z3609⟩,⟨⟨Z657,(R (R Z5222 u32 32) u96 96),Z657,Z657⟩,⟨(R Z1762 u100 100),Z5776,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2740,Z7260,Z2740,Z2740⟩,Z3830⟩,⟨⟨Z935,Z5381,Z935,Z935⟩,⟨(R u7 Z1987 7),Z6579,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7516,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4781 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4894 u76 76),Z164,Z164⟩,⟨(R Z1203 u32 32),(R (R (R Z5591 u32 32) u96 96) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2253,Z6863,Z2253,Z2253⟩,⟨Z3452,Z7814,Z3452,Z3452⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5075 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1499 u125 125),(R Z5672 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z7062,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5249 u100 100),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5810,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u62 Z2786 62),Z7301,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3878⟩,⟨⟨(R u28 Z972 28),(R (R Z5433 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2055,Z6733,Z2055,Z2055⟩,⟨(R u121 Z3057 121),Z7584,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4804 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z5494,Z1025,Z1025⟩,⟨(R u121 Z2128 121),Z6782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7656,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4953 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R (R Z5614 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R u28 Z552 28),(R (R Z5123 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1663 1),(R Z5697 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7146,Z2632,Z2632⟩,Z3754⟩,⟨⟨(R u65 Z853 65),(R Z5315 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5856,Z1903,Z1903⟩,⟨(R (R Z2874 u87 87) u103 103),Z7428,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R (R Z4738 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4856 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1080,(R Z5524 u100 100),Z1080,Z1080⟩,⟨(R (R Z2188 u110 110) u122 122),Z6810,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4987 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1350 28),(R (R Z5634 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u79 Z2440 79),Z6937,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3575⟩,⟨⟨(R Z621 u15 15),Z5160,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1724,Z5738,Z1724,Z1724⟩,⟨Z2659,Z7216,Z2659,Z2659⟩,Z3789⟩,⟨⟨Z905,(R Z5352 u100 100),Z905,Z905⟩,⟨(R Z1950 u46 46),Z6315,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2943 57),Z7468,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z5565,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2225,Z6836,Z2225,Z2225⟩,⟨Z3415,Z7782,Z3415,Z3415⟩⟩,⟨⟨Z440,Z5026,Z440,Z440⟩,⟨(R u28 Z1402 28),(R Z5656 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7010,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3620⟩,⟨⟨(R u94 Z690 94),Z5234,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1771,Z5782,Z1771,Z1771⟩,⟨Z2758,Z7265,Z2758,Z2758⟩,Z3839⟩,⟨⟨Z942,Z5387,Z942,Z942⟩,⟨(R u7 Z1996 7),Z6677,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z7533,Z3018,Z3018⟩,(R (R (R Z4786 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4904,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R u124 Z2271 124),Z6869,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3469,Z7827,Z3469,Z3469⟩⟩,⟨⟨Z491,Z5081,Z491,Z491⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5676 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2550 121),Z7075,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5262,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1823,Z5823,Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z7337,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩,⟨⟨(R u28 Z978 28),(R (R Z5437 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6742,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7601,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R Z4810 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R (R Z5510 u32 32) u96 96),Z1047,Z1047⟩,⟨(R Z2157 u46 46),Z6787,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3263 u125 125),Z7661,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4966 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1291 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2407,Z6900,Z2407,Z2407⟩,Z3531⟩,⟨⟨(R u28 Z556 28),(R Z5128 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1694 65),(R Z5702 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),Z7160,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3760⟩,⟨⟨Z864,Z5332,Z864,Z864⟩,⟨(R (R Z1920 u69 69) u103 103),Z5863,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2888,Z7439,Z2888,Z2888⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4862 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5529 u100 100),Z1088,Z1088⟩,⟨Z2198,Z6814,Z2198,Z2198⟩,⟨Z3373,Z7713,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R Z4992 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5639 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2454,Z6950,Z2454,Z2454⟩,Z3586⟩,⟨⟨Z632,Z5177,Z632,Z632⟩,⟨Z1743,Z5743,Z1743,Z1743⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7227,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3806⟩,⟨⟨Z912,(R Z5357 u100 100),Z912,Z912⟩,⟨Z1963,Z6333,Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z7490,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5573,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,Z6851,Z2241,Z2241⟩,⟨Z3427,Z7788,Z3427,Z3427⟩⟩,⟨⟨Z459,Z5048,Z459,Z459⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z5660 u100 100),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨Z2507,Z7045,Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5238 u32 32) u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1787,Z5790,Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),Z7273,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3861⟩,⟨⟨Z958,Z5397,Z958,Z958⟩,⟨Z2035,Z6717,Z2035,Z2035⟩,⟨(R u57 Z3032 57),Z7546,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4921,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2295,Z6875,Z2295,Z2295⟩,Z3473⟩,⟨⟨(R Z514 u15 15),(R (R Z5102 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1553,(R Z5682 u100 100),Z1553,Z1553⟩,⟨Z2570,Z7084,Z2570,Z2570⟩,Z3712⟩,⟨⟨(R u79 Z788 79),Z5274,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1831,Z5836,Z1831,Z1831⟩,⟨Z2830,Z7367,Z2830,Z2830⟩,Z3886⟩,⟨⟨(R u28 Z987 28),(R (R Z5442 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7608,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4816 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4842 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5514 u32 32) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2162 u46 46),Z6793,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3320,Z7672,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1320 94),(R (R Z5624 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2415,Z6909,Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u28 Z562 28),(R Z5134 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1701 65),Z5710,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),Z7193,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3776⟩,⟨⟨Z882,(R (R Z5343 u32 32) u96 96),Z882,Z882⟩,⟨Z1924,Z6067,Z1924,Z1924⟩,⟨(R u116 Z2910 116),Z7455,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4867 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5541,Z1103,Z1103⟩,⟨Z2213,Z6823,Z2213,Z2213⟩,⟨Z3382,Z7771,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R Z4998 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u92 92),(R (R Z5644 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2472,Z6976,Z2472,Z2472⟩,Z3594⟩,⟨⟨(R Z650 u69 69),(R (R Z5209 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7243,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3826⟩,⟨⟨Z916,Z5370,Z916,Z916⟩,⟨(R (R Z1976 u110 110) u118 118),Z6457,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7506,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4776 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4889 u76 76),Z160,Z160⟩,⟨(R u7 Z1148 7),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,Z6856,Z2246,Z2246⟩,⟨Z3443,Z7798,Z3443,Z3443⟩⟩,⟨⟨Z476,Z5067,Z476,Z476⟩,⟨(R Z1469 u30 30),(R Z5666 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2521 57),Z7053,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3654⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5243 u32 32) u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5802,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u62 Z2777 62),Z7282,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5423,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7580,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,(R Z4798 u76 76)⟩⟩,⟨⟨⟨Z247,Z4934,Z247,Z247⟩,⟨(R u57 Z1248 57),(R (R Z5605 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,Z6886,Z2332,Z2332⟩,Z3498⟩,⟨⟨(R u79 Z531 79),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5687 u100 100),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2584 u52 52),Z7122,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3718⟩,⟨⟨(R u1 Z817 1),Z5291,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u52 52),Z5843,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2842,Z7385,Z2842,Z2842⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u116 Z1003 116),(R Z5449 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u121 Z2112 121),Z6757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3211,Z7618,Z3211,Z3211⟩,(R Z4820 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1015 116),Z5475,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u121 Z2123 121),Z6768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3254,Z7637,Z3254,Z3254⟩⟩,⟨⟨Z291,Z4947,Z291,Z291⟩,⟨(R u121 Z1274 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6892,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3510⟩,⟨⟨Z548,(R (R Z5120 u32 32) u96 96),Z548,Z548⟩,⟨(R u79 Z1598 79),(R Z5693 u100 100),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u116 Z2602 116),Z7142,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3735⟩,⟨⟨(R u65 Z847 65),Z5300,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5851,Z1893,Z1893⟩,⟨Z2856,Z7410,Z2856,Z2856⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4848 u76 76) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R (R Z5520 u32 32) u96 96),Z1076,Z1076⟩,⟨(R (R Z2183 u110 110) u122 122),Z6800,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3335,Z7699,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4984 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1346 28),(R (R Z5631 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2433,Z6924,Z2433,Z2433⟩,Z3568⟩,⟨⟨Z599,Z5151,Z599,Z599⟩,⟨Z1715,Z5716,Z1715,Z1715⟩,⟨(R u116 Z2649 116),Z7203,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3784⟩,⟨⟨Z899,(R (R Z5348 u32 32) u96 96),Z899,Z899⟩,⟨Z1940,Z6269,Z1940,Z1940⟩,⟨(R u57 Z2939 57),Z7461,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4755 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4872 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1116 94),Z5560,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2222,Z6833,Z2222,Z2222⟩,⟨Z3390,Z7778,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),Z5016,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5653 u100 100),Z1393,Z1393⟩,⟨Z2487,Z7005,Z2487,Z2487⟩,Z3610⟩,⟨⟨Z663,Z5227,Z663,Z663⟩,⟨(R Z1764 u100 100),Z5778,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2741,Z7261,Z2741,Z2741⟩,Z3831⟩,⟨⟨Z938,Z5382,Z938,Z938⟩,⟨(R u7 Z1992 7),Z6581,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7517,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4783 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z4895 u76 76),Z165,Z165⟩,⟨Z1205,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1205,Z1205⟩,⟨Z2255,Z6864,Z2255,Z2255⟩,⟨Z3454,Z7823,Z3454,Z3454⟩⟩,⟨⟨(R Z488 u76 76),Z5078,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5673 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2544 121),Z7071,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5252 u100 100),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1819,Z5815,Z1819,Z1819⟩,⟨(R u62 Z2787 62),Z7309,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3879⟩,⟨⟨Z973,(R (R Z5434 u32 32) u96 96),Z973,Z973⟩,⟨Z2070,Z6735,Z2070,Z2070⟩,⟨(R u121 Z3058 121),Z7597,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4806 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,Z5495,Z1032,Z1032⟩,⟨Z2131,Z6784,Z2131,Z2131⟩,⟨(R (R Z3259 u125 125) u128 128),Z7657,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4954 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1282,(R (R Z5616 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2403,Z6896,Z2403,Z2403⟩,Z3521⟩,⟨⟨Z553,(R (R Z5124 u32 32) u96 96),Z553,Z553⟩,⟨(R u1 Z1666 1),(R Z5698 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7149,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩,⟨⟨(R u65 Z854 65),Z5317,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z5857,Z1905,Z1905⟩,⟨(R (R Z2875 u87 87) u103 103),Z7433,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4859 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5526 u100 100),Z1082,Z1082⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,⟨Z3355,Z7706,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4988 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5635 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u79 Z2443 79),Z6938,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3581⟩,⟨⟨(R Z623 u15 15),Z5171,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1726,Z5739,Z1726,Z1726⟩,⟨Z2665,Z7220,Z2665,Z2665⟩,Z3801⟩,⟨⟨Z909,(R Z5353 u100 100),Z909,Z909⟩,⟨Z1951,Z6321,Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z7469,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4877 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,Z6848,Z2230,Z2230⟩,⟨Z3422,Z7783,Z3422,Z3422⟩⟩,⟨⟨Z452,Z5044,Z452,Z452⟩,⟨(R u28 Z1408 28),(R Z5657 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7016,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3635⟩,⟨⟨(R u94 Z692 94),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1773,Z5783,Z1773,Z1773⟩,⟨Z2761,Z7266,Z2761,Z2761⟩,Z3840⟩,⟨⟨Z943,Z5389,Z943,Z943⟩,⟨(R u7 Z1997 7),Z6713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7535,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4787 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4905,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R (R Z5597 u32 32) u96 96) u100 100),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u124 Z2274 124),Z6871,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3470,Z7829,Z3470,Z3470⟩⟩,⟨⟨(R Z492 u76 76),Z5083,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5679 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2551 121),Z7076,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩,⟨⟨(R Z780 u15 15),Z5264,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1825,Z5825,Z1825,Z1825⟩,⟨Z2825,Z7347,Z2825,Z2825⟩,Z3883⟩,⟨⟨(R u28 Z981 28),(R (R Z5438 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6743,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7605,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,(R Z4812 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4838 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R (R Z5511 u32 32) u96 96),Z1049,Z1049⟩,⟨(R Z2159 u46 46),Z6788,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z305 7),(R Z4967 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1302 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2409,Z6903,Z2409,Z2409⟩,Z3534⟩,⟨⟨Z557,(R Z5129 u100 100),Z557,Z557⟩,⟨(R u65 Z1695 65),(R Z5704 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),Z7162,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3762⟩,⟨⟨Z875,(R (R (R Z5340 u32 32) u96 96) u100 100),Z875,Z875⟩,⟨(R (R Z1921 u69 69) u103 103),Z5870,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7440,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4863 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),Z5532,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,Z6815,Z2207,Z2207⟩,⟨Z3375,Z7714,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4993 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5640 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2459,Z6953,Z2459,Z2459⟩,Z3589⟩,⟨⟨Z635,(R (R Z5195 u32 32) u96 96),Z635,Z635⟩,⟨Z1746,Z5744,Z1746,Z1746⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7232,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3818⟩,⟨⟨Z913,(R Z5358 u100 100),Z913,Z913⟩,⟨(R (R Z1971 u110 110) u118 118),Z6337,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2948 57),Z7495,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4885 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5574,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6852,Z2242,Z2242⟩,⟨Z3428,Z7790,Z3428,Z3428⟩⟩,⟨⟨Z461,(R (R Z5060 u32 32) u96 96),Z461,Z461⟩,⟨Z1447,(R Z5663 u100 100),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z7047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5240 u32 32) u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1788,Z5793,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),Z7274,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3866⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5402,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2036,Z6719,Z2036,Z2036⟩,⟨(R u57 Z3033 57),Z7549,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4924 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5601 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z6878,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3489⟩,⟨⟨(R Z515 u15 15),Z5108,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1566,(R Z5683 u100 100),Z1566,Z1566⟩,⟨Z2579,Z7089,Z2579,Z2579⟩,Z3713⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5284,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1833,Z5839,Z1833,Z1833⟩,⟨Z2831,Z7382,Z2831,Z2831⟩,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R Z993 u52 52),(R Z5443 u100 100),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7612,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4817 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4843 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5515 u32 32) u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2164,Z6794,Z2164,Z2164⟩,⟨Z3321,Z7673,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4980 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1322,(R (R Z5625 u32 32) u96 96),Z1322,Z1322⟩,⟨(R Z2423 u15 15),Z6911,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3548⟩,⟨⟨(R u28 Z563 28),(R Z5135 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1703 65),Z5711,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z7194,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778⟩,⟨⟨Z885,(R (R Z5344 u32 32) u96 96),Z885,Z885⟩,⟨Z1925,Z6077,Z1925,Z1925⟩,⟨(R u116 Z2911 116),Z7456,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4868 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1104 94),Z5545,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2214,Z6824,Z2214,Z2214⟩,⟨Z3384,Z7772,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R Z4999 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u92 92),(R (R Z5646 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6983,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3596⟩,⟨⟨Z652,(R Z5210 u100 100),Z652,Z652⟩,⟨(R Z1759 u100 100),Z5760,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7257,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z3827⟩,⟨⟨Z917,Z5376,Z917,Z917⟩,⟨(R u7 Z1981 7),Z6469,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7513,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4890 u76 76),Z161,Z161⟩,⟨(R u7 Z1149 7),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2247,Z6857,Z2247,Z2247⟩,⟨Z3445,Z7799,Z3445,Z3445⟩⟩,⟨⟨Z484,Z5069,Z484,Z484⟩,⟨(R Z1470 u30 30),(R Z5668 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),Z7059,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5244 u32 32) u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5804,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u62 Z2780 62),Z7298,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5430,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2047,Z6726,Z2047,Z2047⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7581,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,(R (R (R Z4800 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z267,Z4937,Z267,Z267⟩,⟨(R u121 Z1265 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,Z6887,Z2339,Z2339⟩,Z3500⟩,⟨⟨Z535,(R (R Z5116 u32 32) u96 96),Z535,Z535⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5688 u100 100),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2585,Z7137,Z2585,Z2585⟩,Z3719⟩,⟨⟨(R u1 Z823 1),Z5292,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1843 u52 52),Z5844,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2849,Z7387,Z2849,Z2849⟩,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u116 Z1006 116),(R Z5451 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z7619,Z3231,Z3231⟩,(R Z4823 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1017 u92 92),Z5488,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2125 121),Z6773,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3255,Z7652,Z3255,Z3255⟩⟩,⟨⟨Z292,Z4949,Z292,Z292⟩,⟨(R u121 Z1276 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z6893,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3515⟩,⟨⟨(R u28 Z549 28),(R (R Z5121 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5694 u100 100),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7144,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3737⟩,⟨⟨(R u65 Z849 65),Z5307,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5853,Z1894,Z1894⟩,⟨Z2862,Z7417,Z2862,Z2862⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4849 u76 76),Z35,Z35⟩,⟨Z1077,(R Z5521 u100 100),Z1077,Z1077⟩,⟨(R (R Z2185 u110 110) u122 122),Z6801,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4985 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1347 28),(R (R Z5632 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u79 Z2437 79),Z6925,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3569⟩,⟨⟨Z609,Z5153,Z609,Z609⟩,⟨Z1720,Z5732,Z1720,Z1720⟩,⟨Z2655,Z7204,Z2655,Z2655⟩,Z3786⟩,⟨⟨Z903,(R (R Z5349 u32 32) u96 96),Z903,Z903⟩,⟨Z1943,Z6271,Z1943,Z1943⟩,⟨(R u57 Z2941 57),Z7463,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4756 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4873 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1119 94),Z5562,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2223,Z6834,Z2223,Z2223⟩,⟨Z3412,Z7779,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),Z5018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1396 28),(R Z5654 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2489,Z7006,Z2489,Z2489⟩,Z3611⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5229,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨Z2744,Z7262,Z2744,Z2744⟩,Z3833⟩,⟨⟨Z940,Z5383,Z940,Z940⟩,⟨(R u7 Z1993 7),Z6611,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7531,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4784 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z4898 u76 76),Z166,Z166⟩,⟨(R Z1207 u32 32),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2257,Z6865,Z2257,Z2257⟩,⟨Z3456,Z7824,Z3456,Z3456⟩⟩,⟨⟨(R Z489 u76 76),Z5079,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5674 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2547 121),Z7073,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨Z758,(R Z5254 u100 100),Z758,Z758⟩,⟨Z1820,Z5817,Z1820,Z1820⟩,⟨(R u62 Z2789 62),Z7314,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩,⟨⟨(R u28 Z975 28),(R (R Z5435 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6737,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z3059 121),Z7598,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,Z5496,Z1044,Z1044⟩,⟨Z2136,Z6785,Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),Z7659,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4956,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1288,(R (R Z5617 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2404,Z6897,Z2404,Z2404⟩,Z3522⟩,⟨⟨(R u28 Z554 28),(R (R Z5126 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1689 65),(R Z5699 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z7157,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3758⟩,⟨⟨(R u65 Z856 65),(R (R Z5327 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5859,Z1914,Z1914⟩,⟨(R (R Z2876 u87 87) u103 103),Z7435,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4860 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1083,(R Z5527 u100 100),Z1083,Z1083⟩,⟨Z2194,Z6812,Z2194,Z2194⟩,⟨Z3357,Z7707,Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R Z4990 u32 32) u96 96),Z387,Z387⟩,⟨Z1367,(R (R Z5637 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u79 Z2446 79),Z6939,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3582⟩,⟨⟨(R Z625 u15 15),Z5172,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1729,Z5740,Z1729,Z1729⟩,⟨(R u124 (R u116 Z2694 116) 124),Z7221,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3803⟩,⟨⟨Z910,(R Z5354 u100 100),Z910,Z910⟩,⟨Z1954,Z6323,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7480,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4770 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4878 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5568,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,⟨Z3424,Z7784,Z3424,Z3424⟩⟩,⟨⟨Z453,Z5046,Z453,Z453⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5658 u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7038,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3642⟩,⟨⟨(R u94 Z695 94),(R (R Z5236 u32 32) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1776,Z5785,Z1776,Z1776⟩,⟨(R (R Z2766 u118 118) u125 125),Z7267,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3841⟩,⟨⟨Z945,Z5390,Z945,Z945⟩,⟨Z2030,Z6715,Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z7538,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4908 u32 32) u96 96),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5598 u32 32) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u124 Z2280 124),Z6873,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3471,Z7841,Z3471,Z3471⟩⟩,⟨⟨Z493,(R (R Z5089 u32 32) u96 96),Z493,Z493⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5680 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2556,Z7078,Z2556,Z2556⟩,Z3708⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5265,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1827,Z5831,Z1827,Z1827⟩,⟨Z2826,Z7364,Z2826,Z2826⟩,Z3884⟩,⟨⟨Z982,(R (R Z5439 u32 32) u96 96),Z982,Z982⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6744,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7606,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4813 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4839 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,(R (R Z5512 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2160,Z6789,Z2160,Z2160⟩,⟨Z3318,Z7667,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z309 7),Z4969,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1313 u30 30),(R (R Z5621 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2412,Z6905,Z2412,Z2412⟩,Z3545⟩,⟨⟨(R u28 Z558 28),(R Z5131 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1698 65),(R Z5706 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),Z7182,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3763⟩,⟨⟨Z877,(R (R Z5341 u32 32) u96 96),Z877,Z877⟩,⟨(R Z1922 u69 69),Z6005,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7443,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4864 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z5536,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2210,Z6818,Z2210,Z2210⟩,⟨Z3376,Z7769,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z405 1),(R Z4996 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,(R (R Z5642 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2461,Z6965,Z2461,Z2461⟩,Z3591⟩,⟨⟨(R u79 Z638 79),Z5198,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1755,Z5747,Z1755,Z1755⟩,⟨(R u116 Z2705 116),Z7239,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3823⟩,⟨⟨Z914,(R Z5360 u100 100),Z914,Z914⟩,⟨(R (R Z1974 u110 110) u118 118),Z6425,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7496,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4886 u76 76),Z141,Z141⟩,⟨(R u7 Z1145 7),Z5576,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z6853,Z2243,Z2243⟩,⟨Z3430,Z7791,Z3430,Z3430⟩⟩,⟨⟨Z464,Z5063,Z464,Z464⟩,⟨Z1461,(R Z5664 u100 100),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z7048,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5241 u32 32) u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1790,Z5796,Z1790,Z1790⟩,⟨(R Z2771 u125 125),Z7278,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3868⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5403,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2041,Z6720,Z2041,Z2041⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7554,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4927,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2318 u46 46),Z6884,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3491⟩,⟨⟨(R Z518 u15 15),Z5111,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1568,(R Z5684 u100 100),Z1568,Z1568⟩,⟨(R Z2581 u52 52),Z7101,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3715⟩,⟨⟨Z811,Z5286,Z811,Z811⟩,⟨Z1836,Z5840,Z1836,Z1836⟩,⟨Z2833,Z7383,Z2833,Z2833⟩,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u116 Z1000 116),(R Z5447 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u57 Z2095 57),Z6755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),Z7613,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4818 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4844 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5516 u32 32) u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2166,Z6795,Z2166,Z2166⟩,⟨Z3322,Z7674,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4981 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1331 94),(R (R Z5626 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2428,Z6912,Z2428,Z2428⟩,Z3550⟩,⟨⟨Z564,Z5138,Z564,Z564⟩,⟨(R u65 Z1704 65),Z5712,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),Z7195,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3780⟩,⟨⟨Z888,(R (R Z5345 u32 32) u96 96),Z888,Z888⟩,⟨Z1928,Z6111,Z1928,Z1928⟩,⟨Z2914,Z7457,Z2914,Z2914⟩,(R Z4751 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4869 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1107 94),Z5548,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2217,Z6830,Z2217,Z2217⟩,⟨Z3385,Z7775,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),Z5002,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u92 92),(R (R Z5647 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6986,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3606⟩,⟨⟨Z653,Z5216,Z653,Z653⟩,⟨(R Z1760 u100 100),Z5768,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,Z7258,Z2719,Z2719⟩,Z3828⟩,⟨⟨Z924,Z5377,Z924,Z924⟩,⟨(R u7 Z1984 7),Z6471,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7514,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4891 u76 76),Z162,Z162⟩,⟨Z1182,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1182,Z1182⟩,⟨Z2249,Z6858,Z2249,Z2249⟩,⟨Z3446,Z7802,Z3446,Z3446⟩⟩,⟨⟨Z485,Z5070,Z485,Z485⟩,⟨(R Z1472 u30 30),(R Z5669 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2538 121),Z7060,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3658⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5246 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5806,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u62 Z2781 62),Z7299,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨Z970,(R (R (R Z5431 u32 32) u96 96) u100 100),Z970,Z970⟩,⟨Z2049,Z6731,Z2049,Z2049⟩,⟨(R u121 Z3055 121),Z7582,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨Z268,(R (R Z4939 u32 32) u96 96),Z268,Z268⟩,⟨(R u121 Z1268 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6888,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R u79 Z538 79),(R (R Z5117 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1579 u15 15),(R Z5689 u100 100),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2586 u52 52),Z7138,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3721⟩,⟨⟨(R u65 Z840 65),Z5295,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u52 52),Z5846,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2850,Z7400,Z2850,Z2850⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z1008,Z5454,Z1008,Z1008⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),Z7620,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5490,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z7654,Z3257,Z3257⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4951,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),(R (R Z5613 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3517⟩,⟨⟨Z551,(R (R Z5122 u32 32) u96 96),Z551,Z551⟩,⟨Z1659,(R Z5695 u100 100),Z1659,Z1659⟩,⟨Z2613,Z7145,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z5854,Z1902,Z1902⟩,⟨(R Z2872 u103 103),Z7425,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4852 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5522 u100 100),Z1079,Z1079⟩,⟨(R (R Z2187 u110 110) u122 122),Z6807,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3352,Z7701,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4986 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1349 28),(R (R Z5633 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2439,Z6926,Z2439,Z2439⟩,Z3570⟩,⟨⟨(R Z620 u15 15),Z5157,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1723,Z5733,Z1723,Z1723⟩,⟨Z2658,Z7209,Z2658,Z2658⟩,Z3787⟩,⟨⟨Z904,(R (R Z5351 u32 32) u96 96),Z904,Z904⟩,⟨(R Z1945 u46 46),Z6313,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2942 57),Z7465,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4761 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4875 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1125 u118 118),Z5563,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2224,Z6835,Z2224,Z2224⟩,⟨Z3413,Z7781,Z3413,Z3413⟩⟩,⟨⟨Z436,Z5020,Z436,Z436⟩,⟨(R u28 Z1397 28),(R Z5655 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2498,Z7008,Z2498,Z2498⟩,Z3613⟩,⟨⟨Z689,Z5232,Z689,Z689⟩,⟨Z1768,Z5780,Z1768,Z1768⟩,⟨Z2757,Z7264,Z2757,Z2757⟩,Z3835⟩,⟨⟨Z941,Z5384,Z941,Z941⟩,⟨(R u7 Z1995 7),Z6635,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7532,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4785 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z4902 u76 76),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1221,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1221,Z1221⟩,⟨Z2260,Z6866,Z2260,Z2260⟩,⟨Z3458,Z7826,Z3458,Z3458⟩⟩,⟨⟨(R Z490 u76 76),Z5080,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5675 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2548 121),Z7074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z771,(R Z5255 u100 100),Z771,Z771⟩,⟨Z1822,Z5820,Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z7326,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨Z976,(R (R Z5436 u32 32) u96 96),Z976,Z976⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6739,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3060 121),Z7599,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4808 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1046,Z1046⟩,⟨Z2145,Z6786,Z2145,Z2145⟩,⟨(R (R Z3261 u125 125) u128 128),Z7660,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),Z4961,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1290 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2406,Z6898,Z2406,Z2406⟩,Z3524⟩,⟨⟨Z555,(R Z5127 u100 100),Z555,Z555⟩,⟨(R u65 Z1692 65),(R Z5701 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z7158,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩,⟨⟨Z859,Z5330,Z859,Z859⟩,⟨(R (R Z1919 u69 69) u103 103),Z5861,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2878,Z7438,Z2878,Z2878⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4861 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R Z5528 u100 100),Z1086,Z1086⟩,⟨Z2196,Z6813,Z2196,Z2196⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R Z4991 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R (R Z5638 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2448 u103 103),Z6940,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3585⟩,⟨⟨(R u79 Z629 79),Z5175,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1734,Z5742,Z1734,Z1734⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7223,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3805⟩,⟨⟨Z911,(R Z5355 u100 100),Z911,Z911⟩,⟨Z1957,Z6331,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7487,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4771 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4880 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5569,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,Z6850,Z2238,Z2238⟩,⟨Z3425,Z7787,Z3425,Z3425⟩⟩,⟨⟨Z456,Z5047,Z456,Z456⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),(R Z5659 u100 100),(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7044,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3645⟩,⟨⟨(R Z700 u110 110),(R (R Z5237 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1782,Z5787,Z1782,Z1782⟩,⟨(R (R Z2767 u118 118) u125 125),Z7272,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3854⟩,⟨⟨Z947,Z5394,Z947,Z947⟩,⟨Z2032,Z6716,Z2032,Z2032⟩,⟨(R u57 Z3031 57),Z7540,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4790 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R Z4909 u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R Z5599 u32 32) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6874,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3472,Z7843,Z3472,Z3472⟩⟩,⟨⟨Z503,(R Z5090 u100 100),Z503,Z503⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5681 u100 100),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2560,Z7079,Z2560,Z2560⟩,Z3710⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5271,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1829,Z5834,Z1829,Z1829⟩,⟨Z2827,Z7366,Z2827,Z2827⟩,Z3885⟩,⟨⟨(R u28 Z984 28),(R (R Z5440 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7607,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4814 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4840 u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,(R (R Z5513 u32 32) u96 96),Z1067,Z1067⟩,⟨(R Z2161 u46 46),Z6790,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z7668,Z3319,Z3319⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4978,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u94 Z1319 94),(R (R Z5622 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2413,Z6906,Z2413,Z2413⟩,Z3546⟩,⟨⟨(R u28 Z560 28),(R Z5132 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1700 65),Z5709,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),Z7191,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩,⟨⟨Z879,(R (R Z5342 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1923 u69 69) u103 103),Z6007,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7453,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4865 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),Z5539,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2212,Z6821,Z2212,Z2212⟩,⟨Z3378,Z7770,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R Z4997 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R (R Z5643 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2463,Z6973,Z2463,Z2463⟩,Z3593⟩,⟨⟨(R u79 Z641 79),Z5201,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1756,Z5751,Z1756,Z1756⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7242,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3824⟩,⟨⟨Z915,(R Z5362 u100 100),Z915,Z915⟩,⟨(R (R Z1975 u110 110) u118 118),Z6427,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7503,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4775 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4888 u76 76),Z156,Z156⟩,⟨(R u7 Z1146 7),Z5583,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,Z6855,Z2244,Z2244⟩,⟨Z3441,Z7793,Z3441,Z3441⟩⟩,⟨⟨Z473,Z5066,Z473,Z473⟩,⟨Z1464,(R Z5665 u100 100),Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z7049,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3653⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5242 u32 32) u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1791,Z5799,Z1791,Z1791⟩,⟨(R u62 Z2774 62),Z7280,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3873⟩,⟨⟨(R Z967 u67 67),(R (R Z5418 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2042,Z6723,Z2042,Z2042⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7572,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),Z6885,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3495⟩,⟨⟨(R Z519 u15 15),Z5114,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5686 u100 100),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2582 u52 52),Z7112,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3716⟩,⟨⟨(R u1 Z814 1),Z5289,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z5842,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2836,Z7384,Z2836,Z2836⟩,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z1002,(R Z5448 u100 100),Z1002,Z1002⟩,⟨(R u57 Z2100 57),Z6756,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7614,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4819 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4845 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),(R (R Z5517 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2171,Z6797,Z2171,Z2171⟩,⟨Z3325,Z7675,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4982 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5627 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2430,Z6920,Z2430,Z2430⟩,Z3564⟩,⟨⟨(R u28 Z565 28),Z5142,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1706,Z5713,Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z7196,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3782⟩,⟨⟨Z892,(R (R Z5346 u32 32) u96 96),Z892,Z892⟩,⟨Z1931,Z6151,Z1931,Z1931⟩,⟨(R u116 Z2923 116),Z7458,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4752 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4870 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1113 94),Z5550,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2219,Z6831,Z2219,Z2219⟩,⟨Z3386,Z7776,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),Z5012,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),(R (R Z5649 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7001,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3608⟩,⟨⟨Z654,Z5218,Z654,Z654⟩,⟨(R Z1761 u100 100),Z5775,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2735,Z7259,Z2735,Z2735⟩,Z3829⟩,⟨⟨Z926,Z5379,Z926,Z926⟩,⟨(R u7 Z1986 7),Z6577,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4893 u76 76),Z163,Z163⟩,⟨Z1195,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1195,Z1195⟩,⟨Z2251,Z6859,Z2251,Z2251⟩,⟨Z3447,Z7808,Z3447,Z3447⟩⟩,⟨⟨Z486,Z5074,Z486,Z486⟩,⟨(R u94 Z1475 94),(R Z5671 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5247 u100 100),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5807,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u62 Z2783 62),Z7300,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3877⟩,⟨⟨Z971,(R (R Z5432 u32 32) u96 96),Z971,Z971⟩,⟨Z2052,Z6732,Z2052,Z2052⟩,⟨(R u121 Z3056 121),Z7583,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4940 u100 100),Z269,Z269⟩,⟨(R u121 Z1270 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6889,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5118 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1592,(R Z5690 u100 100),Z1592,Z1592⟩,⟨(R u116 Z2589 116),Z7139,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3722⟩,⟨⟨(R u65 Z843 65),Z5297,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5847,Z1871,Z1871⟩,⟨Z2851,Z7404,Z2851,Z2851⟩,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R u116 Z1009 116),Z5458,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),Z7622,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4827 u32 32) u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27468 ok27468)
