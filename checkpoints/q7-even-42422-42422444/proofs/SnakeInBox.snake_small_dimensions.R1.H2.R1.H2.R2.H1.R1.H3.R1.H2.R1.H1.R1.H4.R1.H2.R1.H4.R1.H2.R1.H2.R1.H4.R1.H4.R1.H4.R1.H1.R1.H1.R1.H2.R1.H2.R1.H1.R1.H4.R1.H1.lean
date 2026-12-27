import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s44134 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 1044949475913236548) (lf 90117)) (node (lf 88521223397517) (lf 8412553052910864777244) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8634103149472806371386) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 6125039685380314759180) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 79791760605869320014209030) (lf 128652189450247) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905692565667) (lf 12482723880) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 8781343815899115896854) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731785) (lf 1026932874555457612) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 963864884029161516) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 126459138850916) (lf 62127843418185) (lf 62127843418185)) (node (lf 892989) (lf 8191120065332397817882) (lf 892989) (lf 892989))) (node (node (lf 118209782145171) (lf 981868287690801176) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 8043699250522946633782) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120885321) (lf 828750301493461000) (lf 8120885321) (lf 8120885321)) (node (lf 3211559) (lf 7674737337554715590692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597573) (lf 3514795) (lf 8781650092559614853200) (lf 1597573)) (node (lf 6375596055) (lf 8412616103305648078876) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 112158239719488) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777123) (lf 7010555458514021908492) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 85771235622940) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 112157702848552) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 13691191372) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943823) (lf 1044928582104989718) (lf 16040943823) (lf 16040943823))) (node (node (lf 7674638256168252833928) (lf 14630871130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 112161729380396) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 128650914431082) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7674755346455666966554) (lf 3227907) (lf 3227907))) (node (node (lf 1677893641) (lf 981868289704280088) (lf 1677893641) (lf 1677893641)) (node (lf 94905178115550791936065562) (lf 128655075131446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 1044931879700398088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 7305793452179133595690) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 87045020344130017658339344) (lf 963856090218020892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 15301640256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 6125012668180596998164) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 1026915282369413164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 15435874344) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 126458065109076) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 7453367393773962166294) (lf 1007715) (lf 1007715))) (node (node (lf 86321931657363) (lf 128652189499498) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 981879284283686956) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 101166881923120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244301) (lf 8191147090228696973344) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 981870486713860124) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 1035930175722225722) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312102422495310) (lf 5903624713299868942348) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3522875) (lf 7453376415266868084784) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 6644097059) (lf 837764092583575592) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 119860189937736) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 1044931880505704468) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 116557561364544) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 100067101294636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 14362214486) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 1071984264730230806) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 774702703086764056) (lf 1237015) (lf 1237015)) (node (lf 1507476) (lf 837769590544482358) (lf 1507476) (lf 1507476)) (node (lf 122609976631495) (lf 7674476113383164837896) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 8781559994178788212768) (lf 3326231) (lf 3326231))) (node (node (lf 6862900449933387776138) (lf 774704905868115996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 8634031091878768312378) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 6272568601973985820684) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 127556906319946) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286727) (lf 3178841) (lf 8191264204709729747014) (lf 286727)) (node (lf 87971467575436) (lf 900805692213428252) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681079912863791333380) (lf 1053944575440011322) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127558718603460) (lf 7305631306099873546252) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 7379382255801213173892) (lf 774702708119928856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369281669) (lf 116553870213160) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 117661435084876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693613) (lf 7305631311597431685142) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 14227767303) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470564) (lf 1035922479140831276) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396716465226540220432) (lf 15435956326) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023647) (lf 7674638252865355120666) (lf 2023647) (lf 2023647))) (node (node (lf 7896026202252887867526) (lf 7527172385566955733016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974287310998) (lf 918834387595395126) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5704851481) (lf 6493992579054663139336) (lf 5704851481) (lf 5704851481)) (node (lf 3326247) (lf 1044931881713664038) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 12819112095) (lf 7896125283639350624284) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1053958868151468096) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 127555697999884) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 85771236016156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981061849222) (lf 1026937269984591912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1026932873280389196) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 7305703369191469744150) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812127763) (lf 15301640203) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 918828889500385324) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 666609718919331852) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 6125057710773940551712) (lf 3449251) (lf 3449251))) (node (node (lf 88520954929289) (lf 10201464856) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155389082) (lf 1026920778115612726) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244826) (lf 7453367386077380771848) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522861) (lf 8781541985277836836906) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631641) (lf 125354795368476) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007486189767) (lf 983104) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 6125039689778361270292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385041) (lf 94567329103916) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 1035953265466703912) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362968260804) (lf 1026937270790029396) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023651) (lf 7453376400973216923670) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 6862891440528599253016) (lf 117108525670547) (lf 117108525670547)) (node (lf 91880723694654925561987088) (lf 128654404042796) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112082825364) (lf 127555160989744) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244303) (lf 7305766425083811184672) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 6715389547731715719196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 8412616119798322495546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312102153994270) (lf 6493920523659648335884) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3309887) (lf 8781541988576371720240) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 128656283091016) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962027) (lf 7453367392674450538516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 128652189450304) (lf 1302663) (lf 1302663)) (node (lf 33538393350187) (lf 837764092986343468) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448523) (lf 125358956118106) (lf 14027448523) (lf 14027448523)) (node (lf 2023607) (lf 7010483408616565243930) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 774702706307989528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 8486340043499488362550) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 7674512142180183867400) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277083) (lf 8781650066171335786528) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539877081226) (lf 7527091322972686172188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 963872582892437562) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7453160222693544607756) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 130857454469230) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 1044949476047454278) (lf 286739)) (node (lf 2214846491) (lf 981870486714056732) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1053952271081603136) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558718357668) (lf 8781370831999322030092) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1138699) (lf 963853892201398296) (lf 1138699) (lf 1138699)) (node (lf 56628003282983) (lf 8053588008) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 119860458373196) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 8781370837496880168982) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 116557293158484) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 114912791199944) (lf 983152) (lf 114912791199944) (lf 114912791199944)) (node (lf 1827007) (lf 7674701303260138422298) (lf 1827007) (lf 1827007))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416630936) (lf 8412679167994082541622) (lf 12416630936) (lf 12416630936)) (node (lf 1549304248285069336) (lf 828753600028393480) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3457321) (lf 1044942876830105638) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 14966579355) (lf 918820093407363100) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 14362001472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608413863) (lf 1044943974596919308) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 109960491499560) (lf 95118293082253) (lf 95118293082253)) (node (lf 22542605918217) (lf 117655261069352) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 1053954471044661324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577312605488510795824) (lf 1044931880639922198) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 15704580202) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8634031084182186917932) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 127553281941524) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1044926383752790048) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349909) (lf 1035911485232824344) (lf 101715631349909) (lf 101715631349909)) (node (lf 4094124077) (lf 1053942376416755766) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 8191246156226359771144) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 936849889374634032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 88521290514576) (lf 10469965852) (lf 88521290514576) (lf 88521290514576)) (node (lf 7896134315035445444742) (lf 126451891093568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541542600) (lf 7305631310497920057364) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385055) (lf 102263910039610) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 128650914381864) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968211596) (lf 1053958869091172436) (lf 114362968211596) (lf 114362968211596)) (node (lf 991349) (lf 7674755344256643710998) (lf 991349) (lf 991349))) (node (node (lf 10268876933) (lf 7895909108658213191704) (lf 10268876933) (lf 10268876933)) (node (lf 11879694508) (lf 8634103141776224976940) (lf 11879694508) (lf 11879694508)) (node (lf 5839151127) (lf 936859781019861066) (lf 5839151127) (lf 5839151127)) (node (lf 3178773) (lf 7674728328156437577760) (lf 3178773) (lf 3178773))) (node (node (lf 102815008792731) (lf 7822194192156302082076) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 900822188109135930) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 7305577262904345001996) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440961) (lf 1071984266475061296) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (node (lf 1351717) (lf 1053936877918584872) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 8634103157169387765832) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857656139946) (lf 1044943975133790228) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 13422362635) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 14630715482) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 8191075029336124031002) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279781031942) (lf 837753097870065688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 12214337590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917328870719638) (lf 828744803935240200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3490077) (lf 1044926384021225508) (lf 3490077) (lf 3490077))) (node (node (lf 51129505521691) (lf 819740902141902876) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161584323) (lf 8634058113476532584506) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 8781541996272953114686) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 8191291228506517274698) (lf 1106053)) (node (lf 2080595991) (lf 1053928081825726492) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 981896874993221696) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7305676342096147333132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 1026904287253135384) (lf 614411) (lf 614411)) (node (lf 88859811084653856798556166) (lf 1053952271081603112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 125358016593996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143666798638) (lf 6494001593950499291158) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14026940553) (lf 14362435670) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 900814490990870572) (lf 7449485359) (lf 7449485359)) (node (lf 114912791167120) (lf 1053967665184194660) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040845503) (lf 7453376403172240179226) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214797335) (lf 116558433779736) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 981884781841825846) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 7305676339897124077576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 7010555475006696325162) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3359083) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 8634031075386093895708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 1026940568519524416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 8781587004781436207116) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 94567328645164) (lf 112711552835717) (lf 112711552835717)) (node (lf 1333088032240467976) (lf 1035947767908483112) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388921869) (lf 963886876543598676) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 1071957876451164182) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 1106040) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 963864885774172204) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 792724801734443046) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 7010555469509138186272) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278484) (lf 837755296490520604) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4094009373) (lf 963872580610555962) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1044949471886704648) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 1044939578966261808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 1035913683719208988) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 112163608428616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1044928581970771988) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 102263910432826) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 7379517379178834346028) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 981902374564741206) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 1044949472826228758) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 837753097467265048) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879678096) (lf 1035922480349102124) (lf 11879678096) (lf 11879678096)) (node (lf 52232641470535) (lf 6493884492663606050824) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211543) (lf 1044943975939096608) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 8412490002516081475612) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 918836586081779770) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 1044916486805815308) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178821) (lf 127556503666756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773096719422698307588) (lf 1035927976698888232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912455614601) (lf 1053952271484534856) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194667) (lf 1071984264596013076) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957193) (lf 13690830855) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238059478307651596) (lf 837764096744439852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 1035947768579670106) (lf 16040714439) (lf 16040714439)) (node (lf 1007725) (lf 6494019610548032061466) (lf 1007725) (lf 1007725))) (node (node (lf 100615985504407) (lf 837753101628162072) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 100063611715638) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7305604282303086018568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 33537050976269) (lf 7822257242551085383708) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235342531) (lf 126456320278586) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 7453178237092054122508) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244369) (lf 1044943978355015748) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 8781587035567761784900) (lf 155653)) (node (lf 86322065875085) (lf 8633913981795782049820) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1026922977138868282) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 6272613637970259607564) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 84122371432581) (lf 702645113813434392) (lf 84122371432581) (lf 84122371432581)) (node (lf 15369281699) (lf 1053944574500093992) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035209) (lf 8634031101774372962380) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194637) (lf 6493974572352735019030) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473609) (lf 1053954472319729740) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 981879282807078956) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418129) (lf 128658162139236) (lf 62127843418129) (lf 62127843418129)) (node (lf 761917) (lf 1044928582373425178) (lf 761917) (lf 761917))) (node (node (lf 118209782210711) (lf 10201071640) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 112162400469046) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839069209) (lf 7305631303900850290696) (lf 5839069209) (lf 5839069209)) (node (lf 3227943) (lf 1071984265669754916) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3375461) (lf 1071984268622544976) (lf 1204359)) (node (lf 6375858207) (lf 8486403079600620503068) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 14227767360) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 7305703363693911605260) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 918820095219302428) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 112158239719464) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 8486529206778466173004) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 8781415873493153955862) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 119856096542810) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 8412634126500250615852) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 792708309060026376) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 8191291202118238208026) (lf 3252619) (lf 3252619))) (node (node (lf 2214797321) (lf 125354526933016) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 12214730806) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 127555697967112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 1044942877098541098) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 4630618117) (lf 4630618117)) (node (lf 10625473221738958618640) (lf 119857237147676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118210990497987) (lf 15435874368) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 6272586620770541846548) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980775231620) (lf 1053936880133685292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 15704342568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 128657088397396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007699) (lf 7674728322658879438870) (lf 1007699) (lf 1007699))) (node (node (lf 10268876947) (lf 128652189565034) (lf 10268876947) (lf 10268876947)) (node (lf 62125695672361) (lf 981879284820557868) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 882802292242808880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 1044931881311010848) (lf 3326221) (lf 3326221))) (node (node (lf 32437539397651) (lf 10469310492) (lf 32437539397651) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 102262098100282) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 6051198665889813790732) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162431) (lf 7674737344151785357360) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 94562295316520) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 981894677983346760) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133265261609002) (lf 7674701299961603538964) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302667) (lf 119856096297024) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 8412535047308448284716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 14362280022) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 6125039693076896153626) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 7527046284777389129752) (lf 30238650343447) (lf 30238650343447)) (node (lf 1343636) (lf 7822257256844736544822) (lf 1343636) (lf 1343636)) (node (lf 122609976631447) (lf 1044912088490803208) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162395) (lf 8191291205416773091360) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 6863008536317934354460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187618913386528) (lf 954865383637680186) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504023779) (lf 6493929530858903093260) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 127557308973136) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 1044946177512521798) (lf 155659)) (node (lf 86321998758028) (lf 918820090991345692) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713432342723) (lf 102262635364410) (lf 112713432342723) (lf 112713432342723)) (node (lf 127558718603428) (lf 7453205258689818394636) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 900799099506311300) (lf 837753102903230488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 117653516058664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 8634040108973627719756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315497005) (lf 7674566193072293806102) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 14228185172) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470540) (lf 1053936877918748716) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716465226540187664) (lf 15436021862) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023615) (lf 1044931880908357658) (lf 2023615) (lf 2023615))) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107986675685179542) (lf 116560447045686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120868889) (lf 828752500516749320) (lf 8120868889) (lf 8120868889)) (node (lf 3375401) (lf 8781442903887011250214) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 14966595743) (lf 8043699236229295472668) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 116555749425216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777063) (lf 1044939576550342668) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 85771236081692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 116555749425192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 1035940071998275660) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 7453277321781414592534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 918828890037256236) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 720652914045222924) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 6493992592248802672672) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349911) (lf 10201530392) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550750362) (lf 1026920778652483638) (lf 12550750362) (lf 12550750362)) (node (lf 122060489179290) (lf 7674728314962298044424) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 7674755355251759988778) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 88521223381137) (lf 126454307012636) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023060679) (lf 125351842578496) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 6272613642368306118676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 125351842578472) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 1026937271326900308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 702645109048705048) (lf 14295408787) (lf 14295408787)) (node (lf 91882494582086001678942224) (lf 11543642156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112082825364) (lf 15570763893) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260687) (lf 1044939577892519968) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 6862963500321660567580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 8486403096093294919738) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913148743045081579550) (lf 828743704692031500) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 1044946176036126768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 15235080355) (lf 963864884028997672) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 13422690376) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7674728321559367811092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 9329115200) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 7379535393577343860780) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 126458467762266) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 7231844337501482516506) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 774702706844860440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 837769594302578742) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1044916486537379848) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293467) (lf 1071984265401319456) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 8043600157037493141532) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 119859250413626) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 7674521151578461880332) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 7674728344649111994430) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8781587036667273412678) (lf 548883)) (node (lf 2214846487) (lf 10469507100) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 109958679560256) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1044925282898968588) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 981868290979348504) (lf 106507) (lf 106507)) (node (lf 56628540153895) (lf 963880277192015912) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 8634058123372137234508) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 6272631657866327261206) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940557) (lf 14362001415) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8412616112101741101100) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 1035953266137808996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577847519) (lf 7305793443383040573466) (lf 16577847519) (lf 16577847519))) (node (node (lf 13745439023113) (lf 8412634115505134338072) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8486466144289054965814) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 7674737338654227218470) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 918820093944234012) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 117655261069376) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8781541968785162420236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 1105960) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 117655797940264) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 112158240014412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792527724592) (lf 8781442895090918227990) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14161207443) (lf 15704612970) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 954857686519414828) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 792721503199559712) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 6494019613846566944800) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 1053925883742339096) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124061) (lf 100063612108854) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1044943974328483848) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 127555698294832) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 88521290481808) (lf 8634103132980131954716) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 128650914381888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 7674566191972782178324) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 647199) (lf 981886982677020730) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 8053981224) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 116556286525524) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 1044946174291296278) (lf 958565) (lf 958565))) (node (node (lf 117108257235077) (lf 8043483061248158040088) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318457409680) (lf 1026915280557473836) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376054855) (lf 5460866824533992112136) (lf 6376054855) (lf 6376054855)) (node (lf 3195157) (lf 1044942876427452448) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 7895981168451274506268) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 8043699252721969889338) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 7453151215494289850380) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 127556101013566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528088969251) (lf 94565516541992) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595147973) (lf 1026930673720262728) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857655943338) (lf 8781541973183208931348) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 13422911560) (lf 1695919) (lf 1695919)) (node (lf 33538393350181) (lf 8412553061706957799468) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972619) (lf 8634103167064992415834) (lf 14966972619) (lf 14966972619)) (node (lf 1007723) (lf 1044923084815204378) (lf 1007723) (lf 1007723))) (node (node (lf 87421443301523) (lf 8043618169236979400728) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 1026920777310011446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951382) (lf 7305586267904576503816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522845) (lf 7305676355290286866468) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 837755296893321244) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 981886980865081402) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787)) (node (lf 3490125) (lf 1044946176975650878) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 1044949476315889738) (lf 1138821)) (node (lf 4228112411) (lf 85769423683612) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 13690830912) (lf 112713432342661) (lf 112713432342661)) (node (lf 65427854647335) (lf 7453250294686092181516) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155211) (lf 1053925885017407512) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952419553286) (lf 109958679560232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 126457528238156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143398363182) (lf 7305658333195195957270) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 14630469639) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 900814491527741484) (lf 3154468903) (lf 3154468903)) (node (lf 114912656949392) (lf 125352379547748) (lf 114912656949392) (lf 114912656949392)) (node (lf 135255903944894) (lf 7674737332057157451802) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1677910025) (lf 117657945423896) (lf 1677910025) (lf 1677910025)) (node (lf 32439015923739) (lf 981884782378696758) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1044928581165465608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260715) (lf 7305703380186586021930) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 954848890963263516) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1035947767908483136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1071984264059142156) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 918828891312324652) (lf 112711552966797) (lf 112711552966797)) (node (lf 1333091880732508168) (lf 1053962166686400552) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 42336231399437) (lf 119860995244116) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1044939577221431318) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 983051) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959783715651750) (lf 119858310889516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 792724802137096230) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 7231916398394055458848) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 85766202261532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 981886979388473402) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1071984263790706696) (lf 6241755165) (lf 6241755165)) (node (lf 3391803) (lf 7305793455477668479024) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 2885984291) (lf 1035913684256079900) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 7010555462912068419604) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187975) (lf 102263910498362) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 7527091331768779194412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 125358687682646) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 8781587010278994346006) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 83567179005976) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 1053936878321745964) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 7231754255613330292744) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227927) (lf 8781541979780278698016) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 8486276978811053899804) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047702576) (lf 918836586618650682) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 936857586492899398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 100063611633704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 1053952272021405768) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742821) (lf 5903651740395191353366) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 13691314252) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 900814488306450476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 1035947769116541018) (lf 16040845519) (lf 16040845519)) (node (lf 1007709) (lf 828755800259641370) (lf 1007709) (lf 1007709))) (node (node (lf 118208171548823) (lf 900803493190172696) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7896107283534492270646) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167561) (lf 6051252706886319079432) (lf 5839167561) (lf 5839167561)) (node (lf 3277089) (lf 1044931881579446308) (lf 3277089) (lf 3277089))) (node (node (lf 85837127663781805736280084) (lf 7896044218846057807900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 128655343566906) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 7674539165976971395084) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260753) (lf 8781541999571487998020) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 1071984267817238596) (lf 286725)) (node (lf 720662262378037388) (lf 837755300114546716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 1026922977675739194) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 6493974566855176880140) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110511187435657) (lf 702645114081869848) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611185285) (lf 102262634922024) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249747652) (lf 954875278705459276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584194605) (lf 828750302432985110) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957257) (lf 112159515148364) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 11543248940) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 15301738596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14020074998952721350716) (lf 8781415875692177211418) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6715326495144419672198) (lf 1026904284635594776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8412634131997808754742) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885273) (lf 1044923083607244808) (lf 8120885273) (lf 8120885273)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 10805829787) (lf 900805695434719260) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 1026937269984591936) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 7453277316283856453644) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217805837) (lf 10469212167) (lf 42334217805837) (lf 42334217805837)) (node (lf 819750800901554310) (lf 981901273039798312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 8634103159368411021388) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 7010555464011580047382) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 15301640199) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 8486421102795223040044) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 127552476635144) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 1044949473094664218) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 126454038577176) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752216234) (lf 12214796342) (lf 12752216234) (lf 12752216234)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 7674737340853250474026) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10625612834976808796176) (lf 981870488190664732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007083520195) (lf 15704342592) (lf 127007083520195) (lf 127007083520195)) (node (lf 8781695141208057757862) (lf 7231817312605183361044) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 139275) (lf 94567329038380) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 917544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 14227996756) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 1044942875756363798) (lf 811091) (lf 811091))) (node (node (lf 117108257235091) (lf 9329115248) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 125355869110316) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295908548) (lf 936845487368699952) (lf 14295908548) (lf 14295908548)) (node (lf 3162383) (lf 8781442900588476366880) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 85769423487004) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 102262634971194) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1576312102422495262) (lf 6124985642184786214924) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3244351) (lf 8191246178216592326704) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 900814488306286632) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 125357748158536) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 1044939577087213588) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433739) (lf 1105984) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 819749697698054188) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1035945570093285462) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 6272613645666841002010) (lf 2023655) (lf 2023655))) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 12349374612) (lf 8043618185729653817398) (lf 12349374612) (lf 12349374612)) (node (lf 118211661586583) (lf 6493920521460625080328) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195163) (lf 1044949473497317408) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539944263818) (lf 819740898383806492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 8043744288718243676218) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 7231799293808627335180) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 1071971072872398928) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 8781560015069509140550) (lf 286731)) (node (lf 87971467526284) (lf 954848888547180572) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111478853827) (lf 13422362688) (lf 117111478853827) (lf 117111478853827)) (node (lf 1044961022799544484) (lf 7674566187574735667212) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 900803497552822404) (lf 918817896196046872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1368103) (lf 119852807749672) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747592) (lf 963882477960216652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 8191075027137100775446) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 14227767307) (lf 9731940489) (lf 9731940489)) (node (lf 95119165653132) (lf 94565516705836) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858317001) (lf 15704391786) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958111) (lf 936849887898239002) (lf 1958111) (lf 1958111))) (node (node (lf 7896026205551422750854) (lf 7896125281440327368728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220062870) (lf 954863184614424630) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120770585) (lf 7305649318299359805448) (lf 8120770585) (lf 8120770585)) (node (lf 3408169) (lf 127555698212902) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 10671579287) (lf 112160655638556) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 116556286296128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 7305793435686459179020) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136398098442) (lf 94567328481320) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 116556286296104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1035940072535146572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662171728) (lf 7674638250666331865110) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 7896161321232462676012) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 720652914447876108) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 6494001599448057430048) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 1026904285441196056) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155389082) (lf 1035927977370370102) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410617757850) (lf 1044942874816839688) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244337) (lf 1044949474168406058) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 725166411895472272) (lf 128653330300956) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127008023044291) (lf 125352379449408) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659657) (lf 6493974571253223391252) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253963) (lf 12214919222) (lf 253963) (lf 253963)) (node (lf 129204361732267) (lf 125352379449384) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 1035944470581657684) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 1044943975268007958) (lf 1859795) (lf 1859795))) (node (node (lf 10537345173) (lf 7379400274593406222360) (lf 10537345173) (lf 10537345173)) (node (lf 91882494649641645491159056) (lf 11543707692) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295793812) (lf 15570763899) (lf 14295793812) (lf 14295793812)) (node (lf 3293455) (lf 7305793446681575456800) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 774704902110019612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325111) (lf 8633977048683239768122) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099727) (lf 7010429357724455305228) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375425) (lf 1044949474571059248) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 15235113123) (lf 11543085096) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 13422755912) (lf 4899512329) (lf 4899512329)) (node (lf 129207851638955) (lf 1044942875622146068) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 918844280247222279) (lf 1695879) (lf 1695879)) (node (lf 59926672416811) (lf 7527109346167288709164) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 128657491050586) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 100065759117336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65425170161703) (lf 918834384642506806) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 6051207670890045292552) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326235) (lf 828753601907441700) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8412697184591615311930) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1044917586317459468) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7674737351848366751806) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 8781650087062056714310) (lf 548899)) (node (lf 4228128799) (lf 1026906483658850332) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 109959216431168) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 6494001588452941152268) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 10201653272) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 13422362664) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 981896876469731404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 6493992586751244533782) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 8486403088396713525292) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 1035953266674679908) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577847487) (lf 7674728324857902694426) (lf 16577847487) (lf 16577847487))) (node (node (lf 1677910037) (lf 918817894384107544) (lf 1677910037) (lf 1677910037)) (node (lf 33539064422427) (lf 963870383869182006) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 1044926382142177288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 1044943976341749798) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966579351) (lf 8043735265026314502172) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 117655797940288) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 8191291194421656813580) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 14630469672) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 117661971955796) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 891813891356016662) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 1106032) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 954857687056285740) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 792721503602212896) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 1044928582776078368) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349897) (lf 83570937692184) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362575917) (lf 900822184887844922) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 7674755336560062316552) (lf 6241869853) (lf 6241869853)) (node (lf 3473719) (lf 1071957878195994672) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 88521156264080) (lf 1026906484464451612) (lf 88521156264080) (lf 88521156264080)) (node (lf 8486466154191170060422) (lf 8053981248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638249672) (lf 1044923084412551188) (lf 15638249672) (lf 15638249672))) (node (node (lf 647215) (lf 12483354682) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 6863008545114027376684) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 119861129461846) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 8781559988681230073878) (lf 958549) (lf 958549))) (node (node (lf 14295441557) (lf 85772107743256) (lf 14295441557) (lf 14295441557)) (node (lf 97318457409680) (lf 1026915281094344748) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376054807) (lf 6051162634893771505672) (lf 6376054807) (lf 6376054807)) (node (lf 3227925) (lf 8781532972581023940640) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 8043555121041219354652) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 112162668904506) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 7674512144379207122956) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 1071961177267748926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528357437477) (lf 94566053412904) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 1026930674257133640) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207784521898) (lf 7674755343157132083220) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7600842271574581133446) (lf 954875280517398604) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 8486340038001930223660) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1026940569324912730) (lf 16040714443) (lf 16040714443)) (node (lf 1007707) (lf 8781370839695903424538) (lf 1007707) (lf 1007707))) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 1035927976698970166) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 7674521149379438624776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178785) (lf 1044928583044513828) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 7379535384781250838556) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 981886981401952314) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 7231817308207136849932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178833) (lf 1044949475510583358) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781587038866296668234) (lf 1204357)) (node (lf 6375596059) (lf 85769960554524) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1026932871938015296) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 1044928581433901068) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 83572212826136) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 13690830888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 128656551526476) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 6494019608349008805910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027071633) (lf 14630838362) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 7822338316140471222316) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1053968764695822438) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 1044943975536443418) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 963853891194765336) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 125356540198966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 828759097586614280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309867) (lf 1044931881982099498) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 2483101701) (lf 2483101701)) (node (lf 35736342732825) (lf 117658213859356) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821732469624815622) (lf 119854284357696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 6493929535256949604372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 954857688062918700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1333091880732491784) (lf 119854821228584) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388872717) (lf 981901275053113428) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 8781505945485701529622) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 1138808) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 6241820741) (lf 127554489901094) (lf 6241820741) (lf 6241820741)) (node (lf 3178765) (lf 7305703374689027883040) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278472) (lf 900805692213231644) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356244535) (lf 12482773050) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7674728336952530599984) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 2886000675) (lf 1053928082765594652) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7305703368091958116372) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 112159514787904) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 7822239236948668891180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 126458199326806) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1044957169407737878) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 10200875032) (lf 14295408773) (lf 14295408773)) (node (lf 12416491669) (lf 1053936878858616876) (lf 12416491669) (lf 12416491669)) (node (lf 52232641372183) (lf 7305541231908302716936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 7674755349754201849888) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 8633850931400998748188) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047702560) (lf 8043735281518988918842) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913040483) (lf 5903633720499123699724) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 127556637884486) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10773348921001831055364) (lf 102258876825640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 109959216758856) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 7010456384819777716246) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 918828887084367916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 1053962167626055770) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007677) (lf 7305676349792728727578) (lf 1007677) (lf 1007677))) (node (node (lf 118209782161559) (lf 918817891968090136) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120885333) (lf 6125039683181291503624) (lf 8120885333) (lf 8120885333)) (node (lf 3195173) (lf 127555698196516) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 12483166266) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1044919785340747788) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293521) (lf 1044946177378304068) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 7674755370644922777670) (lf 548869)) (node (lf 87971467575444) (lf 837755300651417628) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 1035930176930496570) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 7231844329804901122060) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 684626317392527492) (lf 83571943735320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369347237) (lf 109955995140136) (lf 15369347237) (lf 15369347237)) (node (lf 936859236700815496) (lf 954875279242330188) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693645) (lf 7010483406417541988374) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 981901276328181844) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 1026915279751872556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 15301804132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023663) (lf 7305703371390492999706) (lf 2023663) (lf 2023663))) (node (node (lf 7895918115861830975622) (lf 83570937298968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974287311014) (lf 918834387058524214) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120868937) (lf 6272631650169745866760) (lf 8120868937) (lf 8120868937)) (node (lf 3309863) (lf 7305703377987562766374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 10805829783) (lf 7822338307344378200092) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 1035944469373550656) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 1044931879968833548) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 14227767336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 1026932872743518284) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040911023) (lf 7231916392896497319958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8633995055385167888428) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 666609718516678668) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 8781587012478017601562) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 128653061865496) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752216218) (lf 8486529194683838267446) (lf 12752216218) (lf 12752216218)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457325) (lf 1044943976610185258) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 10625612834976808763408) (lf 981870488727535644) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 118211393167559) (lf 917568) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076843046387410583718) (lf 7674539170375017906196) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 94566053412871) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 983080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 14228062292) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 8781532967083465801750) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312403) (lf 6346382606463792283672) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446953) (lf 126455380754476) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295908500) (lf 127555160940592) (lf 14295908500) (lf 14295908500)) (node (lf 3211535) (lf 127555698163744) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 85769960357916) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 109963645616186) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102422429726) (lf 6272559594774731063308) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277119) (lf 1044943977012838448) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 918828887084204072) (lf 15235063971) (lf 15235063971)) (node (lf 4899528713) (lf 126457259802696) (lf 4899528713) (lf 4899528713)) (node (lf 131407411962059) (lf 7305793440084505690132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 1138752) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 819749698234925100) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 117655798153302) (lf 7449862223) (lf 7449862223)) (node (lf 2023639) (lf 6493974574551758274586) (lf 2023639) (lf 2023639))) (node (node (lf 47832447049751) (lf 8412490000317058220056) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 7305577260705321746440) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244315) (lf 8781587015776552484896) (lf 3244315) (lf 3244315))) (node (node (lf 8043618171440365453450) (lf 7379517370382741323804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 117660227125306) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 1071978769453793374) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8191291226307494019142) (lf 548875)) (node (lf 1302559) (lf 963856087936139292) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1026930672914726976) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909249589412) (lf 1044923083875680268) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 900803498022609030) (lf 954846692946640920) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 30239724216359) (lf 524328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249731208) (lf 963882478497087564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856929895) (lf 1044923084546768918) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 14228217940) (lf 10805715085) (lf 10805715085)) (node (lf 96768634421388) (lf 94566053576748) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724066449) (lf 15704457322) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958079) (lf 127555698114586) (lf 1958079) (lf 1958079))) (node (node (lf 1253401) (lf 8043699234030272217112) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 117659958689846) (lf 12416639129) (lf 12416639129)) (node (lf 1549285556453179416) (lf 1044925282630533128) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3424553) (lf 7305793449980110340134) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 8633995046589074866204) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 981902372551442496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288167) (lf 7674737324360576057356) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112709673787525) (lf 100059182333963) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663461) (lf 14362001448) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 1053954470507790412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662171696) (lf 8191147084731138834454) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 116559775957036) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 792714906532446228) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 7305658338692754096160) (lf 3383707) (lf 3383707))) (node (node (lf 88520954912905) (lf 1026904285978066968) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575931) (lf 1035927977907241014) (lf 4362575931) (lf 4362575931)) (node (lf 999919527894007962) (lf 7453376393276635529224) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 882806693846089776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 88521290514584) (lf 10469900316) (lf 88521290514584) (lf 88521290514584)) (node (lf 127008023109831) (lf 126451354222656) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638249700) (lf 7231844334202947633172) (lf 15638249700) (lf 15638249700))) (node (node (lf 385035) (lf 12214951990) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 126451891093544) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 1053958868554301524) (lf 112713499443340) (lf 112713499443340)) (node (lf 16510632146) (lf 8781541974282720559126) (lf 16510632146) (lf 16510632146))) (node (node (lf 117108525703317) (lf 7526974227183351070744) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409680) (lf 8486529189186280128556) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 127556503167044) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 7453367399271520305184) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 7527046286976412385308) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 900822187572265018) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 7231790286609372577804) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 8781587024572645507120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 1017906985415508131) (lf 1026915279751708712) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5436416009) (lf 8486529204579442917448) (lf 5436416009) (lf 5436416009)) (node (lf 130857656139978) (lf 7674737328758622568468) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (node (lf 33538124898341) (lf 8043618180232095678508) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040730831) (lf 14630649946) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 7674566195271317061658) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 819738703118647320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 963870381587300406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951430) (lf 6493929528659879837704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 819740901605031964) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8486484160886587736122) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 8781325796003048243212) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 1044943977952362558) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 1071984267951456326) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 1035913683047809052) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 963882476215304256) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780423) (lf 1044926382410612748) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 10201686040) (lf 352267) (lf 352267)) (node (lf 88858040197222780681601030) (lf 1035937872303685672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 981896877006602316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 7305649325995941199894) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 14362001419) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 8633977040986658373676) (lf 4228259887) (lf 4228259887)) (node (lf 114912791199888) (lf 1053967664647323748) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577716415) (lf 8781532969282489057306) (lf 16577716415) (lf 16577716415))) (node (node (lf 18143619768329) (lf 918817894920978456) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115755) (lf 119858981978166) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 1071984265803972646) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 14630469696) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 1044949472155140108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 128652189450280) (lf 112710479093893) (lf 112710479093893)) (node (lf 1333091880732508196) (lf 1026940568519524392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921925) (lf 8634040113371674230868) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 127555698081814) (lf 958547) (lf 958547))) (node (node (lf 945840594210685075) (lf 983047) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 127554087198752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260681) (lf 828759099197227040) (lf 3260681) (lf 3260681))) (node (node (lf 720660063086346376) (lf 774704900767809564) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575901) (lf 954865381221597242) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1044946173351772168) (lf 6241820749) (lf 6241820749)) (node (lf 3522871) (lf 7305766433879904206896) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 1026906485001322524) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 8043699260418551283784) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638233288) (lf 1044926382947483668) (lf 15638233288) (lf 15638233288))) (node (node (lf 81605370723245044590002182) (lf 1053944576715079738) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 819749694476828716) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 8486484176279750525014) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8191291199919214952470) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 702645112806801432) (lf 10537312389) (lf 10537312389)) (node (lf 11879694480) (lf 1035922479812231212) (lf 11879694480) (lf 11879694480)) (node (lf 5839052823) (lf 6272523563778688778248) (lf 5839052823) (lf 5839052823)) (node (lf 3162391) (lf 7674737335355692335136) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 94568469331996) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 8412634134196832010298) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038111) (lf 8191020978444014092300) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528357404677) (lf 12214255656) (lf 55528357404677) (lf 55528357404677)) (node (lf 128107132035271) (lf 1035937873511891016) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071985919098699946) (lf 1044949472692011028) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 981896878281670732) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 837764096207568940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972615) (lf 1026940569861783642) (lf 14966972615) (lf 14966972615)) (node (lf 1007675) (lf 7305649328194964455450) (lf 1007675) (lf 1007675))) (node (node (lf 118207768879251) (lf 8486340027006813945880) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 100063074844726) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 1044917586049024008) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 51129505521677) (lf 7527109337371195686940) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 125356808634426) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 7674737355146901635140) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1044957173300052048) (lf 1335429)) (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 112157702848576) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238163494748198) (lf 828759097855049740) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 774704907143184412) (lf 1400971) (lf 1400971)) (node (lf 127005338427555) (lf 1026932871938015272) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206509478091) (lf 13691125836) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943847) (lf 828755799991205910) (lf 16040943847) (lf 16040943847))) (node (node (lf 14027202705) (lf 14630469643) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 8043699245025388494892) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 126451891175526) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 8781541976481743814682) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 119856968712216) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 7305703361494888349704) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 127555698245674) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732817) (lf 963856089681149980) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821735768226848774) (lf 119854821228608) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1044917586854330388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 11543830572) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 15301640232) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 125358553464916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974899) (lf 7305793441184017317910) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 125353654681700) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 62126769446959) (lf 8486484153190006341676) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 101166881873968) (lf 5704818709) (lf 5704818709)) (node (lf 3195149) (lf 7453277327278972731424) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635262088) (lf 954848888546983964) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356244511) (lf 1026922976333267002) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938767) (lf 5682263784414951669772) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506491) (lf 1044942877501194288) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 3422871587) (lf 85769960947740) (lf 3422871587) (lf 3422871587)) (node (lf 4899528773) (lf 117661166649416) (lf 4899528773) (lf 4899528773)) (node (lf 58830516477995) (lf 7674638249566820237332) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433745) (lf 116557292929088) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 8043600165833586163756) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 128657222615126) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 8781650060673777647638) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822122132367603810436) (lf 83570937102360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1507492) (lf 94566053969964) (lf 1507492) (lf 1507492)) (node (lf 65426780905495) (lf 7453115184498247565320) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 1044946174962384928) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 774704905331245084) (lf 120409073868947) (lf 120409073868947)) (node (lf 11806208975238779502624) (lf 116560715481146) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7181475939) (lf 6051207673089068548108) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 9060024331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185315) (lf 981886979388424232) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 8043735291414593568844) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 1044919786011836438) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 13691347020) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 954857684640202796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 119854821408858) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 7674611231267590848538) (lf 893021) (lf 893021))) (node (node (lf 100615985488019) (lf 963853888912883736) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 8412616117599299239990) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167513) (lf 6493974564656153624584) (lf 5839167513) (lf 5839167513)) (node (lf 3162407) (lf 7305766427282834440228) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 12483231802) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 8781343810401557757964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342673) (lf 8191291225207982391364) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p44134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135402f83eb2315463602f918b88ca10ea8c3d18701ad46263fa8506a30f1d2439a807e8e9f1d3c06b518586ba0e228c1c05f032e05aa8c0c65d093545fe1b382a4a2fb1cd43fc472380be1c8a120c197048145ee3a280d6a1cf439c14c5173a2e6035a42ac87310aa1b1a8bcc05f056200f403d47ad8e6a1eb28bbc19702020acc18a8786a2eb0e3c1c4512187b20d3286dc0ef01d2436a879c0dd01de0d5a3c3c05f224220743c3829700220014879512180be1ce43af9120a227444c14d51738e961f1e42287c6a2e30b941a750fb802e035c87d871e8f3b20743ce47dd90ba1f728b7c12b228d1fa63e587e8a21f443c06b47478e8e035a87ec39901ae43f40e4506b81ae41ac282516d81ae142c835d06b0e8944261319108a2d7017c07c80a700fa45a639a8740a2cf04a40b442c387320b0a8a7c06b229d459604b82c2a2c70adc8b0c79110cd457e1da834107c51eee43987ba8483017c0808213048205a48aed1170ef1456e422879a8e871ffc3e58742a2b30444182834ea26f026c0888305226d455e43187d08e4b1c943ff515584e20d8a8a9c32905494546378870510c221cc438479190a21e4288ec0dd01d244728a7c32921b5204643988108f9b0d1c1ed47b98f7221f43e6486390ca218a3a6c74d01ad20064398800a29b05341b0472f87b61cbc3dc514b822a06a4043514989de03d23bfc10d0efd437e06e80e321bd451e034823306ee06128a2c2c50f2f035c87d87968f2b21ac3ca514384ba186414e478390ba1e0a39ac85d0e6944e603182b3227145060cb8240a27f018406b911502e144f608580d6a27721f43dc509b809a426a89cc03b00f51cfe436873e8f571eac1a550558d8e1c1482a8852a1db1b1c8768822a26f015405e5127812e018c12e9127058a44d63c0913390da1e5a889d1130f0544c60319126a21f1d14435873c8eff026c02580bc8e4f1fa4392c0d70e4e1d3a38ec77f0f0e1c7439287310fce443a897c74901ad1c8e06b87450e921c7439187310fc6443e887807ea25b035c21d8749225721743f151298f0e20743f3512784ba0a62892c3eb0aba1102891c1292221448603d800302d1447e0279078a23b0134043511b814213a407a5119a22a035a888d11101ad445e42e875aa22b1d6c889c85d0e9144463a5909702d11ebe39287aea21f001c21d475790d61d5a886c061007a04040cb910b80f6438606b90e10e61442619a806b06ea0a92883c8450ed143be877877ea20b08640b4510390d61dfa880c067010d1d9643687648fbf21ac3ef50ff81ae43f63b290fb90da1d1a87cc71d21ef1dd412150f581ae43843ba41e5813a07923aec75d108a1e12879c16900f643c63ab90ef90d61cc23a9c86d0ea543b643e8852a1cb027c87250eb83de227a843c0a1210d43a63928786907721cc41d50e78f0e035c392874ca1cb0cc416f41e9813a07a2871c25d052d07a609881e88f57035c3d590e190d61d1286fc05301794376035833521b7098c152408d80ce023286cc06b066a098c153484f8d5e1cae395884ea0cb014483250d7813a07a23dbc4170a891cb639687b6a1ab09ac36747cd8f9a0f72869c17d0715434605984d083f707140fd50cf84960832394c8630e521f441ed50cd867a0f6a3e9c7d307b9432e13380348e5f1cbc3e650c984ca015414550c78a4a43160ad8546a1870f741b890c18f9a1ec643e87b0a17f149485ec14f0a8d42ee0aa8360a17305941b8480390ca200a3dfc81710421efa407c87d101d215e0e289d89027166c363881310ca215a85bc02f006217d285ac26d06660b72859c33105b542c619782dc8a37129426445118a22038428d50af84ca0eaa856c3a7075642ae04f826506620b72854c5690ac204da853c067022e021a2bbc3f50aed429605084f107ea12ca851c77f10d61eaa850c4f7046a15a42ec47c390d61f0a84fc4631b65427603684530dd6114284dc067022a06bc04450998fca425e422875ca12b114c849c6230c5a1b3a848c0e701da00d2847c681211b1b4c300908b8e0a209c432887484cf099c367508980da13c4228508789e612ca842c4fb01e9420e0978536a1031b243668572a0ff08ac2ec507d822a019c0da8086903321ac40c507b8256057a12ac0db01d20942127c25501ba093a83cc0670906022a83bc4ed0a3141d61ab907381de0942838c067022e022a837c0670902022a836c11b06ad41ae43587f4a0d3050c13f80348aef028427884ac8ae315dc3658570a0cf08ac126506181420fbc830447189d601b423883ed08a54176275905ca0cb019c08c847f0115418e03384eb08f2114a830c4c109d212b282fc4eb08f2114282ec4790a31416e297853120ae0d7a82cc70507b621c443987cea0af0a241418034a0ab21f4437505386660b7a828c26905b5413e36886f10bf64136430882590e62092825c6f50b661a2c824c2f7208f1c143d3885110ed4116365822d045e0e22821c6a50c81410637a85b30926167281fc13503c540f636686cb0c8e190419b82a4a07733142be8ce0940b40ec1d783b7140940ee50d83b3178540e61db83b9161940de50d83b513bd40d6294852b006940ce34283450d6540c637b835b077a0ebc1ce502f84d20cbc156502d98621604606502b971e16045be5029868a1a1417b502785260ada812c5011941) (q (ReplayFast.packedGroup 6 0x46e2842c237210948762f58674a43714943db521987ce10e28ecc23300d2476290bc73f0eed48561f9842ea4270e0c367508586724212908c4f70ad2115a907c5e50ce9483625a8514a417180c3675209897a02a283cc11920f1481e2758450a40b11cc2285203821e1462900c1ab04a547fe1f6842aa3fb1f2c34c51fb806610b28fac8210e9e1cc43f491f4a3f3099c14551f788de02028fac07f000e10e28f9c16b0eae1d428f8c55d02e143de41090f6a31320848c451ef836644028f6c3ed08b1465612e91030f2a0a5c8ca82c6a3d7153c3098458a3d31cd403f51e7809e44028f2c3e70875478e2758458a3c308cc8e6c12b0309471e3ea8704a37f177482751bd87da11cc21751ad8c0e10ba8d3c0a7000a0b128ccc12904221d0439e91170ec605a40e4919586ce46461c983d68277029c3a08755027546361f6842ca3071c143ea83dc87e70fcc1f886cea30301ec8789104835f04540d7804d220145ee0cb9104a2ef44a421d474980d61d222dfc2230b7d443e049910ea1cf018c873511380c6444a84ac06d212945ae26e91ac8e3b019438e510d84264432834c15120d10b0e04b82c2a28704148cc512789b2142a890c3172241449604c9180a13f02648d3507589ce172a81cc321232940de0329142a053137c892487d812645aa43dc11b20e921e610991cc90ef01b48df487380da46f2438c213230521b6109917690d7135c8c648658126464242ec31b224d2146237909e80ff017c03f407b80be01ea03ec05f00f9020602f80808ccb1bcc33246638de6198a330c6f30cc117f636985fc8bff1b4c2ff41c9812a072214bc063052d02ae04980aa858b025c16241cb812a072a0e6c095039910f6032843c8877019421d40a78126029a24bc099092d10e6032843888830194220443f80ca10fa14ec06305390a6603182988537018c14d417180c205c20b5c06102d505b6030816c82df01840b7416980c205a224ac0990929126604c84988153024c05440ad812602b22a0c6d50a810b1e04b82c68937026424d46f18da21bc21cec6f70739167637a859c8b371bd42cd43a18dee0e821cfc6f7073d212681c9036908f0ed481446018da618022fcc6d30bf117ee36985fa810f01a404348458356471a419c86510651e3e432878e904f2194413484190e621c23d1c8730f45005e42e80168eab21743aa482190d645ea3f5c86b10811f5e43587ea8fab1f5c3ea47c18fae1f023d4c7d70f511e4e3eb87928ee71f5c3b948179042205a403c821100d1fce41087f28ee320843b8483f90a220fa41ac851106920a642888288e4321f4390483990fa20e2417c87d105d1f2e3e58848903f1f2c40f480d8f9620323ffc7cb0ffd207640e88469037211440d480b908a202a3bdc8450ef51c7e436871e8fb721b43ed477d90da1df2382c87b0e0921d643c870490e321c4382486f90de1c1242dc8770e09216643a87048d8f216c363485390b21b1a390c8530d8d005e39080168e3f1c7c00b51df8732086c18e83c2a1c7018c87151058252018488251dd821a012c88051a989d646a28a9c06b22a5452e033914aa16b027c85a50b1813e42c2859c09f2165417e036905ea0bb046482e51db823a41da256c0a10959030e04d80c28183026c06042a580d60a92257c0a1095d12c605084b0855b01ac15642a980d60aa2153c06b054d0aae03582aa85c7027c17142db813e0b6a16ec09f05b90b7e04f82dea0a3027c82842e1813e0b82229c06d08a506160348184831701a40c5418d80d20632044c0670111023e033808e817f026c05f40bd813602f20c4c0690311061e03481868117019c045503f813a40fa0f1c09d03c5078604e81e083cf02740f3445580da115222bc06d08ad11460368450a2df069c8b7508987ea4222838c04f20e1447e08c911ea05f01ac81751d9867245228ebc069044e06ac0c251d58be200d28e9c6a306751e9e42887a6a273040c89c51d1821e094a8e7c069044e06a40c25173862e041c1ec83488eb701a411381a90eb5459e10d806306d6459a3b4c0950ed116fe2df81710ebe1f241e445bf8b7e456e8b983c8a27b0b9c13c445980da116287cd1170f891da60e682c722b61da23e4c81d0f911fc63e587f0a14f013c8534087809a021a3b1c86b0ec51d160838099227a43e43a251cd824a06440b451cb806210c28e4c09d046246e28e3c06b044e0de40c251c5844e03d28e1c2630515414e22585748f2f1e5c163474b813e414a2ccc067009e022a2cac5990b2a415206bc74b01ad44f626a913ca383013c83e51bf88f6022a8dec11f09d603d28ddc51f20a946e608f91b789da03d2887d10f01551d6e3ad8184a2ff06a403481870eb700748a54087834a021a3a4c05f01ae017c3a4885d0eb645fc0b451b58d56141a8d9c097227d46c62ad855920a946be3ef8730a35b017c04c8727231546ae3b287e0a35301ac23b863108ad45768ae8246a34f0fac8c05113a226035a871c31b21c546962dd9054a347047c8cf51a18fc21fb643687eca33f027c19380f4a33b017c06b874510d61cc403f800521cd445606b911502d51f8e06b87450e9221ac42e87310fc601f4003843889670284259519b80d60ca407a519988d614128cac21b012a46528cbc36b0f0d4656094919386d644fa8c8c0390155463e39a8798a317) (ReplayFast.packedGroup 6 0xc6c14e53b5826615940c653b3843e05c224ec49d0b994ec6086808aa75f13d433383fd095d205641f8814a75b061c1c653ab80d60a9c01580f4a753218441285f8902716d437a835b038a204a9d3c525274b1bbc36751e38916478c24753a3809a02329d0c405273f177c2fc539d871e0d829cdc52d0b4e4b3c2bc5399894a133a9c0c5e327014b1e305860900ba4b1a9cbc6ef0add4e560a58362a7271a3c2f08660a72302ec185538f881e108401a51cb803a472a9c6c689076a09d41a082fca717015c06153898142027c90e5387904e21329c2c4010a914936926807ea7073e7c71482eb1f654e063268608a6ff1b842f09054a6fb09d430053718cfa4dc29bdc5dd0da641526f5c0a1013a16aa6f2d37b1bd612dc6f2537b897212ec76149018d162402461c5b51c852306050809f0d0e19f4460920f11854d8e04d809f26c54de604d809d02b6082a9bbc6dd0de1414e3759052a6eb1a6c40e874c8f7b1ef41cf51518b76390a725c6dd1c871b448a84e03813e390c70181ef03e6392a701ce430136027c6e381ed1c051ef63de937390c61bc2480c0a1013e19fc3448900a6df028404e936ea1731b8c85c53718bbe0b042498664a6df149c2d6536d8c421b3a9b5c85b0e561ab2427c84f10b53b9642d88290bf1390e04d809f013a37cc77281f51c854da641f8662a6cf027c9b2c09b061603641ab5363850e0c3294dc8610de1240e94d86629203240c9078900a6c34d844a0868511854d8633c867f11894d7e2ef85faa6971bdc9a5535d8f761eca9adc72d10d14d5628c84cca2d3028404e935490cb00e403e916910c94d6604d809d04154d5e41288410d8217ea9aac52d0b9e16ba9a9c0e301b209429a8c32f04d20a9a9a7d0f102d14d361949342a69719fc160886f22760e729a4c26d0d9d4d1e367826d07554d1604b83130e994d0e13182a6a68313741f584412342126a99fc3f10a4a10c4326842aa4730fb491c533d82360d3a99dc4e107d6186422053398c3210fa99bc12922294cd696b84b2a667026426f8820a6630c84111912e84f30ac412c8278a65f15941fb8458a65b066c0b7532b845e0e8c0f05329823608a407a5327823608ac07a532589f2115a991c4eb0a294c8619382ff263f099416d531d80624b9481a815ea3cf04548f3531b8d024b6298cc5df209d4c5e300904da09a1bc298ac3b507b9110e2218034a60301a498052a38a5a4a8a989c5df0bfd4c4697880f5261f02741d5530d897212dc6e7530b876a0d1482c528ba516198a984c6af260f1cac43353059e9e10e2981c19b1b794c060368570a5ff04740878dd4a5fb12e405452fb88ca10fa97cc63d05594bde32e84968393086409481c8a5eb1b5482c52278e661cfc91352f388de01f2913c0f9007249f428981eb244d4bc604f833101e94bbe33890a4a5db0cd415252eb824a04a46df511580c244528c7d18f22c94ba612e9164a5cf017401a52e58bda4b8e37686cea5c30c4c12d82e705894b7e07980e1054e007c045434d8d560d3296ec22d02620632967c4f1259d4466109911902dd4b6e11783a306620f5a1acc3a321650d461ac80df06a12ede05d820c93f327e41db8bb6a5b317742fd52d78a5a16a296ac12d03c14b4e2938544a5a3044c28b52cf87ea114a966c82710794b2e42d872b0d654b2602b84c5258f0fbc21552c5900e21d2961c5270a8d4a3633d928ca5830a1c1b152bf8176076410552bd8dde15e295dc6ef07114ae62928548a56f10742a652b590b620fc33252b38a4a151a958c4230c1d4abe377817d07114ab616983aaa557179433752a9894a169a953c77110e94a96377817d0ae54a8e0ec85a8a54317a401a529f82b2152a94ec5e90bce00d294dc83910dd4a6629385a6a50f16c49435157a2ae0f7294bc15b06c54a561a282f88edf44ec3b7529385a619c2948c86f22760e82947c26505b94a3604c809725114a2e431883ca513177c33252878a421672942c6e70e354a0e03187e7225643a4897800d0531214e30e883510a54a0602b80bea4ff0e641e4527d823a094293dc73f0fc149e621d91af00fd388618c83251c4149de27b82250ac216842ec5275845604748db527380c21574814909902e149be020806101f649bc43c92718eae1cf2937c1f5014d0f0e18b83d9078549b62f5866ea4d70c5c1ec874d0f920f0a07ec0fd0976010c055526981fa12ec021910ea4cf00fc230843b1e9f46bc03e4e0b9c1612f47a75265809602fa8e7c131239d17362e692638a5a169a930c22d0262078292fc5a1207d485e05392170485497608b906f80a241ba92dc21f06d605a292cc1bf0309495e07f8043097a02aa8eac1e103ca04d42d351a78e7e44cc8d350198be64752804d00909b2138c8035009a032135c80452558c6618e436752538bea1b3a928c3f907ee1b3a927c7e9087143f604b831d21f91e5e04b831d07321e5a926d0ef0531492e40d85c8a4930cac91e524787e610aa922c4eb08a5490e2aa816aa483089c129523f84b245e48778296a47b047c1ab523b89ee116291cc47308a548de034823301e948d611a8184a467045c8f75231835a451c00e9100a45f1794304522d84660cac915c37707ad47be02691eea4530cb41a951c580d24712913c4b5015148962c981cca4470cac836522186560d5a90fc32b046e))) (q (ReplayFast.packedGroup 6 0x4cd277bc1190906022274dc26921613a5e11783a3066248aa728c131228d36c62f884a30cdd36be08d82529b4f308c2be8c489b4b098c1564d9f85a60c226ccc329054d364e02b80bc9b1b0254094821921f5360e2bf8585198d1c9e04a80650aa6087439393da9af3014424080889aeb023c04680e1004211426b9c6870bf135a636c85dd27521bc26aec90b0afa245209ec61927ad006600c813d08ce01a403384631ad235d246fc201017d223e37293ea910f09649f048838b46078a3a0c213020e4452392d1650f3a4d1213ec36725b509ee3e5869a84c3426422041a18a6e1b3a09ec2610032155c09c89152566506a055d11702d50116110803b8aba05aa00cc741008a116c036888f003211bc9f38fc28033116c443874104c2011401d806d004e00640d08193024a02ac13d8d5d27f60acc18a91390e621ccc88187530efa1c94a0c82590532184c09e842f0bee09f209ec13d0846194209ec0db004e006405f842b03d604f213dc06d08b603b406d88830a26359a055c1a10326116c07680e901b601b403580ab1ace38c47ca9227227102ae0d081250326040c01d845b00da4f9c9fd82b322721cc439987570e7e1d4c3be8725283202ac2378e2e81570964013801901560bd425a827b0bee10b2055c06d004a02a405581f328560b9417588df1dee0d647b94725a35a14e409f41a1820600ec036845b00d601a400c80251d360acc23781a11d9601ec76687330e7e35746f38d73096a02ac17282f50e4a3a5a6b9c0ed01b614526aec0ed2405237e03680691d2e3dfc092925a910f01140368d69110d22f61a283b507c522467fc846b2021223e075906c910f11bc2368ff69107359c26394248e8301b43a088831b6a3cf2441c261008a1d04036813900d63cbc1598e5100ce1d5603481b7110d1d06022806d00d235a44418db50e82084c2378eca8e830114130819d00da01ac03487411f263b2c7e1812522721cc43ab942f10e11d060228261033a040401d845b00da01ac034846b04861de439a875500f61d0444891391d363e3c4478f94912301b40348fbb1f8e3aa4447d1ad024a04f629c813c910735a40228261033a040407480db00da01ac0348023003207ac0fa81ed111e3e4c7658e2f1e36084c05e81e105ca0e4c441913706023e047d2917904b20c6c8c74883804603a40f0839300d201b4765806b1f263f0c44191390566465c3988fed0f2a4cac9748fa4911f11bc022488380da008c18a832106363edc9958f9a814f1cfc0534741a84601b47b782b11ef10116130942f008909560fa82548e3f025c12e871e84ab03ec0544045808a161c49c404580ce01b40348d73032a04e40748023286a1d046ae80451af2078c100888e808b04e4a1a845b008a0954033806d00d235cc0ca81391b0606dc0f68882808b019c03680691ae60654092821902d61d643a987650e82357409c80ed03d604f40e58047008a369c6c693cb1b5e165c45e8db0911f06dc44792b3112122f6033806d01da03ac0748027003245642ec8d9f2566237c21580bb11791d06033806d00d235cc09287411af208648f994328e830104033806d00d235cc092806b1b2603ac074802303c6435c0f5813d0ea21d543ab874124b605ac6d280c704260e8c0538d831b320b94175933d1b3d50d6961890aa86701040f9813ca8631a7c325542f8b0224e2a16c36b10d950ae17a80aaa497492c3f247258c0e0a2a284c7250a1150a61609030a84f040c159831510424454398800300f550962368ff8a47f09748735131863644c2488c2b1247d237e46f83451221508e19e82b31edd50866d9845f1b594f8615793e0a83f066410982469b6b03ac06d83569ac336d425d8d60a83b07641d353f18dd24fc2a0dd41b1271098649c82612837161c4854261927209842c6815511294fee036806b27f63e4aa0cc46f1f01359e237901084c3098403680671ace35a42378e6e9ad3116c9f3426188ce019c22d93e71ad1097e130825f0e41505e390885e9ad3118c6b454158fca44ac84b912f001605aaa09c81d0d3550462ef867b0bf5503e2f1860a9b431b3436485749b2b36846ca540d8cae19542f1860ea81717742fc53f98642465a324c6eb27f1191632486c90c8946b6013801923593a263ab81689ca301b40348e8903263942a04c4a50cdd501e1b583212231501605d84d0a8070fac24a533784324cdaa00c015000a49e29ffc03f00fa10243ed8732a6fb1a249be53fda2f21cc414a8820a4cf0f9c9334f6f80da01ac0338d931ede0ad47c353fb80da01ac033846308de364a9fcc06d00d214942ba53f7919a24b414988b29ae306646b853f5853a1d740b84da1855e36829f9c197033a38fa9f8c06b00d20f341c64f7785660ac47bb53ef850e0d7a9f6c06b00d20e2a9f5c06d00d64fa62f18646a7cf03b406d8518a7cb1cdc3f284650872001c03e53e38cd619b432043c3842a0f0a9f0c31521cd1c7638e8298a187086410d90c2a7bf1b3413753dd874e0b8a9edc3e708be10e29ecc25927af0c8c14c53d58a0a47a68f487f88fbb1f743f753d3a122114a9e8c4f908a54f3e2f58676a79b18c49a153cb898a4f261f784ac8b43168486b53c7a1aa0a929e2c59703994f0e10c812902e14f0603082210e994efe29793bd87fa1b3a9ddc05b00694ee62d18576a76f) (q (ReplayFast.packedGroup 6 0x3841a951d1840e474410555478dea1bcc67e54a3a946133aaa2c34716f1550e36d86dd171d54561e686e92a2a0e32aa0c3a5216a1b3aa9fc86f101e4102a9ec3ef095d54ee2f486ce964f2c9c33e867f0cf22ca2891c0612245345e68b867f0cf22d7aa9cd5390cfa19fc595553996ba1a2c6585537829e1532a9ac6790cfe2d2aa99c5250a8954c632386432a5f13e4228552d972e16cc5c1552b838216723e8c7a50fa20f6c1f183bb04760e9410682bf01460be21efc3450f4a1f4442382fd057e028c1d2820d077608ec1ef55298476081aa93c3cd074d54961e683a4aa4721043e783e29a2f34843428b5c995f1b947c04b27964e32bc3458b5a964f1a0c3428b2696a3345c342868116a1345e68b868916b5548602980bcaa3f33c42d98ca0aa3b1bb4a8dc5ef0d9d546667885b514a1545e43194d8aa2b3a6c1d2550d8d9a1b2ca86551387560e9c19882dcaa23306c2d98c36aa1f32642d98ce8aa1b0a84325550b8a8a5426200904c8fa71bac36747718ee21f4aa83ca510b763282a82cc1b0b76284aa81c5bb1385540664c85bb149153fe293805d00b2152aa7ec34120b153ee65f8b2f28362a9aa2dd45b05b92cb62918b2ca9f332ec2da8a368e531ca4378504d8cf641349cf54f784e2413aa7ac6891081336628f8cd8a9e316e4a78545b8bd2516aa79c5b119d953c62d88a42a9df017421754ed83820afc1d554eb84ea413aa74c3b510e9539e2d885b719211c8628f8720a9cb20bc42f54e38bba1b6482752a18c22182c21392a0a19b0eec86654e18dda0e2aa6fc5a50d9d537629692a4a9b70cf482c54d98db21bc2a6bc05501854ef61fd93bca9ab15f466d54d18cf65342a69d4d30d121a1c59354d396a21a2c65254d18cfe19f459147f3a08e0bea25fc0a510ea1fcc25f54cfa99e28dc2dd8c80a99f16dc2dc8a2ca99b015405f54cb867a0c22a64c2af07b5531e33e867b1951531608980bea9870ff42fa54c187760f6aa5fc53503be16a2a5ec0a3061d52ee2038d68a9731bac32054b787ea13c425754b5890a014424654b38afa28f2a58c57d19bd52be00c88eea95b1bcc2ef867b2957422c2fd549f81ba527aa54c6e70d9d521606f80e12909529e11e89a2a94b1bac32554a3896613a426854a18d0235a2a4fc1e301c200c4259529f884a4a7aa4ec58119bd1efe3df83a0a93700bc01882e301e612caa4cc0ef01e25212a4bc11901154dce01790d6907b4dcc41e54958a1e03d2a49c52f00694a2633d9288a92305f42b8548f849203d2a46c3fd0965522e1e686e90e3550d637285e30c954ad62a0880710551ade95a86b50d6e199440a859ca56b21bc95a880f28695226372864aa90f203c0e29286a90b0b8c01984b2a90714c401a54818b0e31a2a3fc58718d551f620c9380a8f70e24a3cc22d0262078aa3bc11d0a3151d69df84b2a8e710042a05471a54e07f2a37c8070a8151b62ee86811dc94b1696285408d5b20ec42586aca21f0194887546b806a51a629886cea8cf14c40c092bca8cb042c8c454638cf63102a30c44b2679517e5fe931b17f1517601280eb05c5516e132860ea8b340ec68854578832183a20dc50f0836134288cc06122314ad637992b4a8ab4b342fd54538cf2346aa28c32706ad511e3699446a89f09a419782e2a89b11dc325864ea897089412854498cf219ec6824cc98cf219ec66454478de619ec2ef92b4a88b34843408d18a7ab04149ea521781f6485a92cc23524b143f610d90fc8f2f086c3cb5401808e5002797c4f51e5d1c9e2718726a7cb04149f2434d82160d32998c0632661510e26c85c8a4e70884939527f863a49fa8b5c10522d5496e33d925a912313fc44841fb876607eaa20c11b24811c7e031871ea84b119ca1253c5843a4f129d0c67b274109e601e8278a673139499c520981fe4822991c11f26454ca61959328a24f047c1a942c3863a0b0a892c109224d44860839120a13f1384892507589ba427a81bc22320e940a618f903690fb01948144039807221f2858c05d21613dce26a8f72910708c4441425580820952a1fc32d20d94c4e33d9312a72719e49c952f9866e4be293ec22b24f948c608b923090f3018443c543d822e21da2d0c2310b41230634588c0a87705349ce53b180964ec292fc23124bd42d633490b4a0a30cbc82854398bc21992a1bc6190e3950d6362859ca86707642d5542f83b23e4aa15c2630549508e82382f8a83709d434492d8a8330ca415554018a7e04fa3f1c7e30002003c98253fb84c60aa29f5c6810bf14f9e2f2860aa7c3040c38e53d7a1e201f29dbc3e7087945ce1739172a75313d4199866b0d511c76a00871ca70f09749db533d8dce14b42e7856ea5d3173c96b49f993f20ebc1d98a0ca4cb0ebc1d98a0e945716c4515525b880e4c4a915d22724561a0c3408ca4a457489c68b8687195d489e33c867d0cf6329a901cb310d0a333a515c5b90b6e28aa448c465112147ce37685e30c8146b608b83569acf0eac17f90ac90a3359c4288db89acf119c6b34cad999a101c656518fa70e1aba2d0c1350b4145663ae816ea27309641908296a26f043493250fb809a04ac0d2815ea1630bfc3038fb784ca0a2a7c9c5270b513e3e11892d483f716d40fd4f818d9e0fcc7bfc5ef00693de61f692069ee70fa425b84949edf18a49e84f2f8cd6) (ReplayFast.packedGroup 6 0x56ca394c3b50d120d14a5685b1172e1b7439454ad8da641629afcc4516e2177c36e94f706c60534ac75319aaf2211a2bfcc232b5615fc5978cc305de4c641d282bf198a0d1455382752af20bda98ccc2307760f345c586dd198a2cc61a2872885df10a4951957f0dce331c67895692ada0bbc68785df0cf62d343698c49084f0e9c1d281c1057e0ed4213886f102e20e42cd8b310cc50bbe6638429254631241dd8d0f0cf655b45a6957f0da64c2c68842e98d121b4c174884110de52b442588390d5e0b9cace42e985d2212c412883b26be0bbcace4b318b7a244e346871a8e4b0c4c392457f8d1219ec5984429ab8210a4abf83df07262d442bf8da72b8650ec0a6954306c609c4489931929e5244e2be903b19be2cdc489891722b62abaae1d5c10afe56be2c5857d1335562e2c595ae9b4f369c618457f87be2d44ae084292afe1b4c5a68c491a2255b41da884110b61f3c3d3958b047615fc0a68ac7041a028c9c6457f8afe26aaae0ccc7196a1b6c66185df0cf62cbca758aa6ab7f369c61a55bd87220d82addc39106bd15fe2c5857f19c556e61af8363029a0e42adbc407080a316203cc079057956d606b881b0b85463e33d8347231e4d7aaaac275156953b6a76859c8fa30d04aaa87d0ab670ed482c930b06822b12ad8c0b7041956be4c183b512c956ae59783b51845515602c91c285e709c41af42e98bbe1abc17482f328aa56725a8cb510cf219fc33d8b52ab3b177c3315579aac24d7a9a3d3472a2555be379908b273d55863d4882caab70ed41a29422aaab209c9af536990b6177c9b44b5b868e2d6aa9dc5e10dc21a3c30ec2930c3953a60d381ab040d534e20b9536a9a30a4c69c54c18baa111c2b8549589e61762a39c4f5277a12ca819c50d2929247e0198536900b20142a0491d87e610b248dc5230dc64152486d4d129a520164028829273d2426928845891f31b4ca5646b1806654ea1efc3df085307648568363029a0d7ca938390884f1bcc33f94e887bf10a41ef8cc307be33b41ef86f51a1a2d2434288f887bf24243589561084e10a44858cc72af20f7c1b1860f029a10644cc858d18b50f7e358842918462cbc1da9561084e242cabc8cc7198a480c13882832aaa569465a86db0b0a1bc44cc8863029a0f7a484c6b12ac2109c486891d19e255e42c3857d18c2242466a490d8de61ac4ab084272a6a23e445f8b4d2af2161c2be8b11166e242620c94a92b4a183c298905691f316c436a86b12ac2109c4848025004e24d4472955b068a0ed447c49098b621b543589561084e10a4ab7957912120ed4420886f10ea212c407880711fa42b414186070382555494395a50922132427f903328b12426ad78c4891fb16c429083630c1e04e4a3948f9a0b20eec1d2483d8682409a358d57f29821b44593842929ce20f46768cc31692327462283b51c86210443787050dba212c40787a90d622e8241ed57f29822c9c21494e7072620f45978909121a3314611915b154d20f6abf94c1164e10a4a738393107a2cec48f891b19de30dc8ad8ab4907b55fca608b270852539c1c995ab107a23f447c8b2118362a748adc6d1076a210442587cf068a390c8af92cb0d5e416436e821509b60424349915aab1f162c4c1483d892610a4a7394c12afe56acacc9561164e0d44ac788bf160a29b4abc83470b0e2c44ace8b470db220f49c9559d8dca19343678fcb07f612c2ac7d57f0da25664ab0958f2b3a2394abc95af91ca162c2be898318620534a54853106c656b62979056ab571b445938c9f1696311c1da886f101e560c0e090ad06c60534ac3c58b13515306214957f164e539c6888b4d198e312436a8345076a210443787cf101e561c0e094c1074d56a615f83a4ab4f1b942228640ab4b14bca545307a60e1acaad1c34506862a32acec3b510de416440783bb2b3a560aad0c3430d5d567e29786ceab3b07041d3556faade0754acc95612af21824305841320ad566e1a2884eab33055cacbc28906c5565602b820aab270d14357559188421832ac7c34506862a3aac6c4f3095d55f62f1957caa530704a9454b9a9720cdc152551582fa5452abec44b29711ac65a485212a4e54940e082bf250e166c68685bd188a0d14a4582f90d1a12e435854e7a9ce55f2ac5c34507c556260e08204ab0f3284ab48cf12082343aac2c2070416043c06055838a424102ac0c01f006610aaabfc6f50de633b2abecc810b6632eaab7d56f215a182aabdc5e325c555e62f485e72aa94a8e2e792a28b1316244d555778b0e55d62c5898aa5174a2c3785203a40619e433f8b32aae742942b74427804202dc21394a28b131624636557186860bdaab7c5e92a2555b62d88cf0aad70d041ed556999e2148466355679716161c5be5565868a4b2a9aac09b014203640739354aa7700bc29b953a8af7559cab2857aaab7556caaa5567996a331c2c08c5aaacb15f42c38c5eaac711443225561813a00aca89555f823a43422bdcc6d0af6338a214d5570852107420a815b26b20d8c14194af2aa955762f0868f0cc5556e07582dcaab308a4103555782b615321d4c09d013e0ea2aaac03503aa544aaa8d52703aa5542aa9d5530b0a163462f5553931616044cd5551aa4e54540e88186aa9f03842ec554d8496083408681b696df1b7436d8b6eaa97094c104554981e6)))) (q (q (ReplayFast.packedGroup 6 0x1aa434686d900321bc447788670e5623941a386af0d0a1a0c34088bf11f6249c20c85e52af1185e2f586171261009e035806d004e50d4a4485eb1262249c49c8617803223bc36680ed01b601b403480671b42357448a87b70db6145cb314027926a23941a3806b00d224b401393f712721b6437888690faa4fc437488d5075e0f6c1dd838c804f24e4496893501b603ac1ab806b11ca0d1c7c5868f126201b47c3861700d23a647e880ed004e193c32a86f10aae4aac2f28867122a1e4498085cf056e12b413894569fa301b40358fd11f8e18647c45663a09a10042435661868e4c22b2fc41d2701597631e95da869b0c641a6527f843649fab2cc1912cb140262de9008ab3b02ec26746618cf61982a7cc67b2b3953c6a7894f8a73f19ec9cf532388ee4c8a98ec03326394ff603193fca6ff1bcc9bf45958dea16522dfc0610b7d501e0319406a223018488850c38422430a935c21524d5465618d9194a82b0184a0a565b8c3245dc09e5659842657fab2bc46b007e01f29f2c7850e6e01ec0028298a60b065c9f28465212e21c400980032609595604a9336aca7013c86554f58da653d29abc6d326ad59462d98858a60f4c1c378564f868e4162215c05b0855593608e9148a2af455c3785327865a4c9aa40d4811985592eb258d210d0632c2b25c6790cfa32cab24c0510119591e33890510c95552e04e809b2a95591604d80a1099d590e0c08da0ac8305d41c5562f806a05040ea85312c5d043608680c0882b179c20a860891ef16c42db88f6ac43037412596209adf06740c88d6e91e7225c2c688f2ac7f1b241c4563d8eca1ccab1dc63b0d9d58e63768646aacf559c5d256378a4e14ac86b42818bd20a043055635825e082ab19c22521ad58c601a81d5074d58be0bb8136a34f469c3a3559f8dde567ab16c26321a558ae1be86ceac530b0417b5627882a14a42a5562597d616cc5ea560384ca580aa34c6eb28d1588e66385b719414dce9b982daaa970364071954aac43435c104560981425822867c14d219d587e11b83a6ac3b07540a3820aac370534129561981b2585e072834eac2b051c0eb820aab1f075cac756138a5a4e92ab1d55b2ac558461168186ac1f0994170560d845a04c40c2560b845e435ab04c3ef0069581e5e3858717bd581625885e707de183ab01c0f305b558060b5800b104157fe092816aa013137c80455fd86620b8aafdc65d058957e61fd84acabef01a4119813329260632afac38b070e08cc0c3504b86821b5482555f3a74a56b6aea95acabe30ed4ab555ef82fa434c95d95ed866a0a9aaf5c4f708a557a60e78207044e04daaf3c55d266d579623582bcabc7128426455e189564aaa4acc39912b1336629a81d719b256342d64cd98b4e16a425781d721210f7e1ef8cd919793dde0e985a89edb415c0a383609b2320e43314d8b9b22362c7bb8f6cabbf0e2caeec1330d9d36760a380349b2336446ce55db866e0a9aabad57518b5509e0319426ab6756cc8e845898b12331aaecc67d1835364615a82af1b2109260e98249040d575e6d18fb305663e32aeac6ef28d1574e81a80350292151aae8c20d0416092486b55cf850e0c3a869c6ef21a5573605d84ccab973124ae4cc230b0e30327c2cbf520622e6a6cecf851eee36723f1c0650fc5571e02d9246ab8b060c95e55c3825e1b3aae0c0e101e2094aa47c24b291d56ce1158206ab5709743cb4d459a8a4b2aac7c5350b51562e1968356aaf30a1c307555b8dd6190a91ac575246a15baa5ac48d296a4402aaac2bf09221992330c5df0cc155461e59310a85f10046b451bba1da4c6a820c3d103a20e9a596d31b18a124962908b2c8e2f1b8c8dd43df8a42148c65c42e98d1e0ba2177c9a30b0a336a13bc2ef04ee0f7c38b8ce91a062d1433f8d070da2056c1b083630a8e4acc856851d19b607042c08c41124a31941da94d3285e326240ac815208154fe1a08ab6aa2b0bf411d80a3041953ae2d88b96a95b16cc64e542f8de616cca9f515b8dd61b3c7bfc5ed1efd1f46a8e803484ef1f441ef915b04ee2d440ad8363256615341388cdf08021b6c98b515b8fa20bbc2ef867b02b64acc0ad836304e2456ca1d9543209d4c6636e9318a6bf10442a547d185de056c1b18271169a109c6878ac718920ed43e853198bbe19eca7552098802153238bc1d9074e149ca178717268d24964928390a2b7056c492892982b656f2492d2b32aa1205e0c783908e431c8441147298f461f3a2bfc52f0bda1f4a214c52f25c9109e344867b16b90bbe1ef827705de32fc1ef8abf07be2d1468186f30cfe109c67485b1188224a4492839322b63412213d2a329a90bbe13b83df1a0d09de2bf82ef085209dc2138ae12a2a162c4b2442785de09dc5a485df0cf610a49518b3b0afe55fc36e85b10da6413c378827110c20d8c420814d2b1509de2bf82ef08524a8cabf86e70da61a2439483a703824d7c1da827719da53cc29088751082205c425859b0b7a1c6c34695931a1909de1d282bf0d1209dc2d88cef2aaa4c6213bc5df074a0afc34486d303d609dc6778521084d09de1da94470d12177c369886f1072198c2708859104e4e84420884b068a4c64aad956f0d6609dc07f9209080e1d0e3a18504a6bf4d7ca8a958e8e530f3434492a32afe4d7c1e683bb0d121b4c3948cef0b62) (q (ReplayFast.packedGroup 6 0x1abc416879304e20d8c09c8693100e0aec037810508de262cb52844b28c21cdc243899f101610042c785b11009201e3c789a312ba5b1cb5e89a913060d1c412884b0d6613fc357868d135620a443386f10db61af4415880704e20d8c13983670c26225c013828d05620a743c2880b2d92262c32b95772746587c23489991b5a4e540ae8caead93266c09c86e5112e009c22d844b28c2163c325899f0b6215042f685ef2c86100401a804d090d5b1e4d4878f13462574b5e86e5112e009c4d58983068e5b1c2ef9411231e413c41688250d1a1b6c3c9884b13360af415b86b300de0a3427f846f1316112c32584870d9a590c657805d00b60d8ab63c9a9068e1e3c4d196bd0dca184c4d385eb0d3e1b3cb63882d10521e4c43382b70de20a34b0f86db0c96262c225899aad8f18042fd86bb0de2219c3c8872b057a0adc35786b3020a595c19184db0e621fac34e556185825044ab08846a9ef53dc4d556c5866a4f1ab61c3fb0b3e12caa7bc6e5112e009ca7b89a70bd61a7c338926d0d9e0fec1af836100b20994b16d5c3006953de3c789a30bbe5af4a7b86dd0db625b44cd895d2c5a209417985faac5b2184b1654f78f1e268c2ef96bd29ee0d7a7c7c5ad1f1e169ab14c3b12c5147ee00f91faad83014c06156bd8f1e268c34089a88f1f26ac3c7947d2d7a178c30484232aee26623c7c9ab12ba26a4b6089910d065af4b5f89652d86260c1c88351076a55ec6a496c51c861b6c3c7899aad8b16cc2db899f0a4e2662b61d6bd2d7e5b041a88fb2ad8326a4b5e895d06862594b5fc287281d5af64d485e30c9a25744d5898b2aa655dcb0f89992d76264434185012d7a1acc1a38982ad7b21344319377274a25b2b5dc4230a891e3e4d483471356009c44b89a90bc61b94a0782712d761a3434f89a70cf21abc426878f056e0a34323844b1316587cabd56bba81e178c304805d2ab647cc15083ed2d73575401a562d86be0d8402c8027112e260c372962d0bda17bc01a818107165ade31b9642ac5b58b402c86e5112e009c36795c32b4a4e9c01a89992a1a112cabb562d84e2225c013868d0d3e269c4d486f1231e1b6c4d1962d13354c9e27d9326ac3f116c2c395530a4a2662a19c4a528653dc6118961e9dbb1b9434f86429b2b14b4afc436f85260dba6c7cedd1b2a363a76ecedd05660ac47bd4edd9ee20ad47c44e8d8432087476e47dd8432084410e8e8c8f5b5a4415a87ac821b0fa424b87dd0811012e025810ca54b149495254dfa9be0eaab5ac12d025e16a26f8c09f066659320f6c1f503da37c2781c097012a3c0a976c26306fe4bb2a1bc4e5286d5ace2ab9658ad630854084874ead5f0ccc17156ab8dc20a4c30b472fa0620ef43974eeb9f660abc7c64e4f8daa16e44204df59bea07cc0f68e069beb37d40fa8eea9c8339046e24e459c8a07bc7274e4989ca5aaa720ce4103de3922b56cdcf1b8a374427282592d570f9c22f965aad53117c1f3825d09ca596ab53c2b31c2d5a4601e9690ad4b00f403e4d71834635c26b6c1a3033235b2b51c2b327c95a8615582a706f64352b4fc12902d55a769a482daa3ab08bc1d191d4ad3709a431582a6ad33170c091859303c55a5e9a490b28f5b1eb41a456958c4a1b3a73ec2151cf95a4e1b5816ead230ad403d568f87d6137421d4b7b8dba1b6c5bd553d89d254f21cfc35b073d35be11881e09acb08d40c5419d833a35bc6b2568d89b61394717515d842645740b4568b8322372ab44c10904855a1e134832f05495a16095911d03095a0ea15804f01be4402b40c1172cff0ca41ab567da3a2089c103561182625842b3dc11504a559e627883f508b159de941843b2ceb003c00a90e6ace7118c282567189ce1a72b37c4a50b5906260958188acdb0cdc15541bd82fa06f2b35c4d50a0d59a601a814306c158b62f195f2a6030e3cb169300accf05542a4558d8d9a16a42d683fd2b19599627984acacc7056c96155ef92ca162c59755739fde3f1c71890b305d63e9aa57c49f099d4fde25585a6a7e316d49f6c3b3108103ae2ef8829107e03ac2fd53e1a10e55ca9b4c05d2c114c061c795eea5a3130c96852638b9e498a938c6d326d12a5e54b8a990d1e2a6a8fec069074e04c401a51f1862a4f828dbcd190d0e32c28dac2d7059609da3cfc10b23690026355810b0cba0c7c26a809523fa1e7c3a780090589461e2b385612691422e02f91869fa343541544f8b813e026c18388ac9f0f18c491c4e9988b22424019837b055138f627193da9b0b135c2ab93da9abb04640338237236d24e604f832f01e924d626e83eb087124c616f82db04da19ba441c131110524b611091f084ab09549388878833b06740cb8e3c924f17943384915820601fa485c73700f923ee2f5929291df1f94472d09702d5235627282592cb50dbe1ad836e919b13fc24348bf88c24002459c7bb073922568458d72911f064c0c88d84804f009c45946498aba4c1230bc35b077a0dba076c67b104a20ec96c80eba9f209c415f8308804f24e401388cd111e24d2013c02701da249c075806d00d658e430b8938804f03ac0138627127222fc46693ed071e22542c2858b122a192448548bf926a24e4447c0ed124e1a04013868d0dba1bc4433872b0d5e0d1c47240ed81d603b432694ae81db223c075c939126a24b401380ed01d6) (ReplayFast.packedGroup 6 0x1d343d5825704ba20741728dc70d2e0d6485986592a255c8e111821b1bae168c6df47fd903a1ff2728ce511b955c866e08121042a42146e6524d80020034926571f8c523762b8ec13325c55c6e9da9254a32f36f49819196910708ec10982111b7a36fc1068882ae3301c46e55717801e0c64355810b09ae01948b657158ffe142ab89d3511b8d5c4615a8dc2ae1f0f646e656c5846648c40c2801d08c6119c6ea8d531dee3762918cdcb1e9f06b474bc4671aa501c60388dc103560e42038c211042e08546df8dd71b9a4b742b1856b00e25b146e24071a5ba15a474b8dc71ba258340d68d5308ce153c0c780710e3f1c646ed407180e24ce40038f4e80e3139430c825d012e0c8c03480632cb610ec15982b10fc21f9c89587e91b92370c874873b20520d9c038912f2462063c0d5926700fa37046e780370422085c6df8dd7013a04c496e856b0ac6099c1f9803480e304040388dc10e3e048c8eb5231ac1a36fc10894411b8145de6ec970d08b649746e7847b09063744b46861907ce45dc918570d822e5c2eb83808ea46349746e78117012e0c8c0318619205213941f383670eb637046e59231035a3734047845b090610ec6cb8dd4ae13008483c4843864a136c22884530a9e15a43098dd704461a6ca21881b10855c1e0d68dcaa6db18641f384e5088144f612d913c8c4f189c9b6570588e63dbaabbc0b104192fc63798bf08b131624abad5752aee16344cc570386be0d84b80c05902bd5bf62c58cbea9cb5364a7296fcadff15842b390d49b0336040cd8e84adfb177430f51418202450274ad34b03cd377e6ef82f105ce378a6efcddf05d63a52b7dd5ef16995be62b686ceadef1bbc2b94bf18dea1bdc5f856f5a61a39aa73ad6f51cea12ec6ea56f5897a12dc6e9566b87320b1a8f4c10523d259aa8d3c19702dd2206048831f0cba138444091a6ade713e4b2e863d00661162b78ccad1a295bbe109855702dd5bb626b84630a155bae0108452adaf025cb6b517d89b645f2b74c05d0861219607c8864adcf12dcb35865d2dcb1fdc3f68496adc70d9c814566b896e59aa8bec10508de142c8be807c82e705cc09b56e183ba0e9ab53d115282a3df600984389b473df47c682b11b454d2e1d5822f0749358e71396a71ac5395e4ae8a8f047a270a712ce611ad60acc72b49f5876e0ebc4fa4e0388ca11746d6491980a2022a487c5250fa523a60528e249143228445c48e3829a4d6246ec3af06b60ef49a548d78dee1bcc46b48d9921e15f448c48d187620b041a2872e9153026c04e82051152236470148a1914223a447188dd1be62342a23c493288d37ce16080a10136027c04e80a51c3637cc24981c511ad241e211964491ff1074a9948d38dea1bdc46948f791fe16cc49048f591ee241c2d988f4adbf026c04f830aadbb1494b3356db82aa4acab6cc09b013e0c32b6bc31d22214f3e050809f279d3646b1482c11b221e82985c6852615380689d90309b13393470281f31dcd35669aa84192c89355e0f98e009aab355c6c48d5505ce35626c4c2eb05e23622987c1ef048546ae895843a9b2f1fa4b584d87813e4c3a4a0c87d23564f1246cc8c512820b0446c4d579aae361c17a8d96adab1bcc33e85bb1081546e372951aa8bb0c34187945d233d5b4e4ff85b917bd5b4601885331adf16b46b785a6ad9f2fac2da89fead9b284c2da8c36ad975b2c16783a4ad9700d40ef83a6a95b52b467656c9813e02849074d9f85a6367cb63c30d022202fab5eca4d0b6a33b2427c6d1109d587e1af836100b24332affc407273d55be2d1907ea62f1a0498b48378e5a20da876d0ed0bf14a06398807a8fb31f7c3ec44c7898e4a02aadc21f2bfd3b962ee8ee4a9ef19ecab751578dba455aa65c587197d527e0d58572a90f162c4d253f1889e15c29d0c6ed07194af6aad94a50896195a945c5eb0ce1433616982d905151876370861c995f1784347928a933717ac44bc69f0ce120ae18490cd0749202e1d783bd20620f6c403c2bf29951e3e1de86bd8dee0ebc82c40eb867a03aa15dc2bb072253da15dc78f13462574b5e86d3112e009cb63827104ea25941b189ab0576266c36d86f110c256bc4cc939502ba056c98e803512aa5474150852727be267c16786f527e225d215dc2bb12ba26a43c789a32d8e260c1a389ab04e209d44b283632d7a1b4c3728897004e201c4cc86bd0d1a1a7c35789a72aee212c379939f28c21004203853d28e62644420959d076e2552403d3a7272a05747bf46bd857653dc3c789a312ba5b1c4c1827104ea25941b196bd0da61b9435e89a72742262c22588070a5a173c974871b1ca24af2403c2bb0f1e268c36996bd12ba5b1c13a896504e20d8c4c186bd134e4e844c5844b273e101c4c88401112e009c40385ed0bde202cb2180349017014c0ab830d061e0c9c171923d06ae0f341d3949f0995201e37286cf2baa567ca86803500a6528a35ec897004e17ac33882d324da584caea959f05a225d4248899f006a1bdc1d785b102ae21bca438954857725744d4878f13465b1c4c18347135609d44b296bd0da620a4412882710ce212c37886af0d721b6c346899b0576269c2f5867105a6584c9d38975133e26641d785b110b10aee3c789a312ba5b1c4d5882910ce1bc436d899b2d7a26a44c18347104a212c35984ff0d7a))) (q (ReplayFast.packedGroup 6 0x1722bd3c4d509ae13646e98dd11bae5bfcb3c510d812e065c109831b056244349fc84d909b6373438f8dd6af4b063c0cb97a3830a36f2bd0c54f1b8206dc2b48dd709b2085c2e4579f86260b9c8c89164af3b153c2ae975ea39f088410e82171b7a36fc6e091cf2ecb5d946a9579ba0ce40bcbccc62b1bb15e5e2b48dd6af2b13648b65709aef63752b2dc4db1ba944f623d8dd8a0c71964171447f8a9e046423f965b1ba213ac89e97950c26418cb848dd8a27b019c3c087850efa425c0b7816b06d6000c9758dcd013a166411792f11b8603d46e3832b227a3722bcad3d90b32370ab2dc54f08fe046419186192cb64cec9b68dd31b9e13a4289c4c10a25596e3f287e7212e43a40b588e580220a6223fc45b08f211fc6e88dcf07ce13949b6965b0fca004447256938a9e36f4109965509063762b2ad0651b9e0464045859922b2370c6e882af26da37243f29249212e5a4c6e65159809e370c1578dc92e1a36f46e58117011e06d46e08213031e376412c806300a2373c0108f6f1bb60c8cb2a8dd52492491482f8dcd0c26153c1b59159053959566de8213011e063c084906b08d2136c6e9908909e24b3c2a786eb2caa36fcb008505096a4ee46ca8572ac031fe43fa91172c0141ae26a8099021211ec837808f0116373c98680211ede376cbc98dc500c60c8c6e581ad1b7a11a4109906aaf2711ec31892df08a55e4600d80a101b2374c6ec808b0906375423d976b1ba15e3e033811701e95e366e0817906ce063c02f806f01ee06fc1bc83771b8a373419082151042244404b978b9b865e266e3978785fe0d42998cdd70aa64cc2bc2c39303d60782998cdd724621f7c0bc818f01ee10e400780071b9601f41bc83770e6a37149988dccaf07047c6ea80f71b9e4c34b2b846b0e765e063ff8504aeff085418b8820aef336fc1c981e0aeef025c18e912e82f305e4bbc91a38356372a1c1c315063637248d18dc682f305f40d497771baa05e46e683832efe3744272907d0672376abbfd25120bd5dde0d6817d00d2135c26a84db1ba2374c6ed96792eee1bb431e8386aef305f426981bf06fa0ddc6e681791baa376426b84db1ba2376c314890882f337040bc811f023237246a981bf07b20de46e282b3151d05e60be817900d2063c1b397071aa606fc1bc837d1b8a5de46e892512efb481cbbdc4771bb15de606580d509a6119c26e84e51ba6376c05080f506660cb46e38dc904ba0acc14b90ef01015dde26980a109ae136426d8dd11bae376c1fa8451010a4212bbac2b12ee7372c1bc8dc4a5cf0fcc9735771843e5db66e583791b795dae231810900ca135404c976b1b925a6cbb687f9225e085410b8dcd1bae5bb4bb7c6ab0e3d5dae08483eb09aa019c08b925d261a5dac6eb976f042a084c1088dcd1b7a36fc04e90852ce6376c3fc912b126a10ec2a7861925ba0dfc6e2576fa4ba4c3408b810900ca135404c96730fea20841888356aed74974986810909aa14143fc912b2ed55db689589350a9e5db410982111b7a36fcb839610aedb5a6c032809909aa042441087f507d644ac21d861302121354b39930d09021952b4dc31106260c5418c8dc71b8a5a6c6ed5759855e096418a84d700ca042c27d84f51bae374c04c97591b82085c897912b08c65daabacc09909ae019423197590fce44ac874912f052e088410e83671b7a473c6df576588c601946e4810b056a00f403f87310fbe440cbb28dc5062a0964b9582971bb60d9c27d84f51bae374c9998935044208742a78dbd25ba36fabb2c4631b92042c15a803d00fe1cec3ff87390f5e1cc43ef97650c265da46ed84fb09ea375c6e9976b8aa624d2bb4cdc9056a042c18c86ab26a20d2cbb3c2e71b8d5d96269810b2316374c27a8ddb2ec71aac2855761822a4bfc6a98463056a00f4baa575f831a36f2ba8c4db1bb55ca61318362a0fb138cb948dd69b1b5d3c6e28315022a01948378dcf07ce372c0da91c120fa023c6e18037090609641578dd509ae042c6c28d8d0fc21f9c6df877d21d20a5c1b3836b1b9a44f496d8dc6ae9f49046ed83370c560a9c00f974ea48349046de97611b925d44baf5761aea249746e784e522fe4f6c3f390e9214e370cbb0832920d95d866e283230c32096414e836b1b9a08a46d7575f822a35e46e7917f09ca023c22d848327b6375489586ab02161fe4285575d8906023abadc0672336467c6e291771b8d490608a81a924815d6649a917f8a9e155c6de822722fd5d5e2a98dd6aeab041403f5753811e5d460da8dcaae9f41f46e5574d85ce0abc1a5574b82161fac3fa84e508ca142aba4c3791b955d1ea158dc2ae8b24246e8574389e65b0aba0c17907115a2eb43906786ea372a0e4d44f07260e8c6df92eb278a44140e48dd7031e5a2c0f590671b815cfe1f583e91ba2373c23a8918ae7b0384198973b85fe0d5291fc097247d5ce61b397379b8e5cd696d8dbeae67025c04c8dc71ba613a497852818536444c881800125015cc688f8dd8ae5f0abc1598dd91b86354cb8b911f1ba95c5e30c84e502161aacb958d531b9647046e096ed08c61fe4895843b087e0facb8b85531ba6220c6eb572d8c32139489587830876005409e572b82160c8c1598465286d54f6260953cae53137426b8dd31baa02846ae57278982373ab92c5a321491eae18a806321ce) (q (ReplayFast.packedGroup 6 0x5a940d481b906f65a2c92897d0ad1706a40dc818f1b7a01dc6e885572d1615c4557568b9ba25a941bd837500ee03bc118968b04d24d449ee97e10c2617ac6ed82610c815a2e1188dbf1b9a3a666e383ad07322a0203bc0dd01de3a646de968b00ee5db4152801f2fcb5c1c880576d9d325db2b45ce991b7a0374077818f2faa354c880801f2e920a9274cd68b1d32354cbea8076afb71d843f4843ead17037407782a5003e5a2c0c791012faa354ab45c0ef054a00cc03b968b2fa35e4c6ec568b81de0aacbcc8dd101de0a9400f80dd00ee022cb438dc7012e09ac155820f1bb6139418f968b0dca1902b45c45b035237042418dd50aae0424b534e999d32184c0d48dc11bb218ac3188ddb1ba20664130c4e501ba41bc6e7836703523704077968b1baa120c1308dcd2fa2041cbbad23d1b915a2e27283e702121174be8843b1b9a1f941178237212e4bac4968dd69d33037407782a70556007c01983672202022c0c780e91bb10d4e2728dda81d306a46e0906f2f26120c6e78dd11baa5bbc84c8d8480ef083c0778d5300ee4d0c15393510556370cbed8dc706ce0ad4bba8ddb012e0c7c6e48dbd1b960dd491e8e991baa3704bd38105044a4bac88840779bb2354c02f820f01ba03bc309862b0c6218bc6ed8dd109ca01dc6de8233045a089c6e68dbf1b820c9404a810124ce1d1c3a68dcf2266207434d80e9054a5a1c12b8dc705860b941a183531b9103a607480e305425dd40bf92e71b8501de6ec862b1bb618c46e884e51aa65f9403b8dd7046e08acb4557e59aa6037407782a504c6370c15a97e386ae3722b45ce991b8101de6e8855d1bb6184c107836702de1d843f497d3088201dc007801322220c9418f968b1b995f8607797dfaf320a9abeed09902dd5f669db8dce92b3354c10782631b8600f4bed89591b9a08a4119822f046e37046de92eb1bae04042aa807b21e205aa4accd5304c65f6c1348dc707765f646e082251b7e0eb44ac57d984d2371c6a982632fb6370c01e810100f61ce43d791732fb148a69148dd8afb7370c15a97d99bb248a46e4472781ba03bc0c797d51aa606a46e091010332007c6de8dcb0e4e37141bc82a48e4f5f546a981a91b8206646de822d1b7e037419087271bb15f5e2a9924b1c7935e640d87e48e4f068c6a9818f1af2373c047847b090637446ea81090e4d5f5698181a3044e3702879d0f31b915f4e2ae843eaf970d9cb52c0ef2e520a9274ccdd91aa604046e6820f01de017c74c836728565a1c1558dc31b8e18c43158dd11bb61394bbb873508ce5a9274ccdd91aa604046e680f101de5f2c6e182b51b92372c9148ddb064a5f446e88631054e4d4474c8dc70a9e5bfc04b8dd709ce4462914c0dd0c5648a49a8830cafa3083c19284e52f9e15746eb82311b7e4bac04a9110af9f505488c80972f9b003c6e384410c264d42be5cdd91aa604046e680ef04c650ac9e693431ba21bb43158ddb064a13943a48dbf04621c6abe4d17b1b7d5f1eb488dc2af8b5a1c04b8dc68e9304a404a820f01de1d22be1c36705495f063188dd8af7f155c6de57b589f21162ba9c31f1bb60c4c6e4979922195d3e119818cad175a2c6e3543f862e0c946e48ddb023e13bc8cd5241ad0e371a8bfc21f2eed3636194934d05565dd46e14d5d82364712024c06b0d9e0fcc09990350a6d005e0d48dc1021210cc22d84811b9e5ab400b96ed0d565a046e4401780920f9c08484d700ca1fe43ff912b1b0a4f6c21d8dbd0a9e154c3098dd726a208d46e3809704b60c7c00b874f02465ed40c64261866a04640d48dc104265e44832808b1aba373c00f8dd707ce0a9c2ae861304c205ba3adc3eb087506a66ec97531ba249046ed943f0352138c26b8dd71baa120c8ed41a9822a41bc6e7974f1b8a49046ed969b22fe4f6c6c687e71b7a43a43ad81a906ce479cbdf8dc2aea711ecba957bf84b20a5c157943fa87e3722ba9c1152ea55ef619c8f6f09f200b407a57278c264dd46ea832f1b8e0ca46e483371bb6018418880f301be4d14bbb881d22561a7432e8dd91ba618c46e8843f0882116c1f397270a294dd61978dc7012e0ca46e483371bb60184188810b09b61aac9ba541387320732421cddb0d56136c0858613062203cc2a7844b108636f4030821f2e9a37141978dc728264d12ba6c21f00c20dac9fa912f227e1e0c008829ca7eb002c00693f4a1471aac0858311066a0cc46e28dc72e2e5cbc6e1913121465d32421c44d10854f0e1888329065637146e6825d06d60a743ae93c2a8cb1aaca3257bb9bb6139427384e11ba2375c6e9928b0b9e4292bdcd0951bb15ede18382e7056a2992bdac213042a5ece6de97b186fe3732bd7c55d2f5b1c646eb57a986fe57740c6571b84b60c6c1588298a1df045c6a9803d023e375407b80dd01aa135426b84d909b6374c6e88dd71bb60fd42b4952f2cf2116cb8d863d06ce5dd46e2829721de01fa886c1171aa6046c6e0811f1baa03dc06f910d1b8a5ea4bd382a6af5743c48d357a981ee045c6a9811f1baa046c6e0910d1b8a037cbd58dd12f520a9abd5c11b1b82045c6a981970426025c02f811f1baa03dc23293050aba5a946eb87310e6a2084bbb831f0e3e3732bd4c0f7022e354c08f8dd5023637048868dc50066065c10980e108a6116422d854f2dfe5a946eb87311032) (ReplayFast.packedGroup 6 0x595211ad065223e046427682291ba2019c01d8dcf07ce117c23f8dd3014203d46e5969b03523704083833d1b86490c6de82130aae1c9c2728ddb066e0ccc6e28dc7060e0abc11a4727a82a10e223fc2291ba2373c22f969b035237040838119013213746e592431b7a084c11bc5572d4d08d61738a64845308a40108dd920f208ce010943d1b925a6c0d48dc1020e0fd46e9809907da373c1fb8031007637542658e7509aa11a428288ed0fea20841098dbd242215a4972818c84575f046e2422780760c4418c8226845313dc22885612f71089ebc78dc8841f1c646e64105a1d24e1a067c1a91b8236f4109969308fd01160d481991b8100ee0678d530076116c0228dd501ba24642348dce819f00ec022846f1ba901deb2b8dce807701dc6e280451baa00ec26c8dd7046e373411a8dbd06d608ac6e0823125d603a40cc872722b900ee0228dd5041e04146e0803b1b9a08cc11782371b7a4bac6eb81990aaa05ac3b0881f288500ee0228dd501d200ec06781051b8201dc6e28063041e0c8406b877b044e36f43938229048d1c9e06e80ef07b25f8a114c2350e4e375a113c0771b8a018c0228dd501d2033c1078321225e1e0c1b5829d0022066488840cf808a375407480771b8a02540678dbf045a08bc1188dbd1b9a375c2aa974c820b01146ea80e900ee371410781a9044e08941148d531b7a36fc9758dcd012a0c841b597d5222103a6082810912b100ee309803b1ba203a46a9913d0352370401d8dd1008a375403b8dc501e203742298457259e00841f683f70a9e374c265808901324c340c7817b1b7a501c6e6822f046e36fc2d78dd70b2e315a074d03900ee3714190829505223734bb697c901d140e6309803b1ba203c481c92299b9e459e91c8dd8a0735f540228dd500ee3714031820f007e595cb35873105261d5c4108095001636fc0b4822d1b79203603e800708751dde01f8dce8b23117490c403b808a375426b803b1b7a08b46df8095041e01dc6e28063044e370408482331b9a0c8406b881b046a375c2a99442807701146ea84d700ee37142ab803b1b8206a411282291aa636fc6e68105207100ee2ab80451baa118c26b80771b8a018c1078d290212066401d8761222e1fa43ff880d0ef210e499c85052dda163c2c89689048e003c34185b7076e44bc18a884e808b01146ec403b833201dc6e296ef007648a2022c0451aa606a46e080771b8a459c6e48315020e1dda8b3c0ef24791dde0228d53090603743bb9127831e023a3bbc0451aa6120c03b8dc522ce375c7979127012a002c6df822d045e36f46e6877706d64f5a8b3d167046a36f28b3c2311b7e08dc6e680771b8a0dac8b393d78eba4f5a797c4e31e5e37429ebcdcd00ee37140228d53223e370c0779139055e5dd2893c0451aa6120c03b8dc500c6083c06b909727ae36f48938dd7046e08c46e691671b7d4f5e06e970aa48706b40475127808a354c0d48dc100ee37143bb92eb045e37342aa94068eef083c921404580ee3714031820f1bb21ddc6e68229046608bc11b976d1b8236f46df92eb1bae040404a93d7008a37447979127212e21c42a792491ef237246e78315056600fc88551279bb21ddc6e682371bae5db41198dbd045e4bac1148dc102024f5c0228dd11e5e36fc04a80771b8a018c107873722f2370c89380d69e5f139c26f8ddb1e5e374a893c0771b8a03bc18d83152f9501163bb8dcd045e36fc04a82291b82040411b8dd7046636f4975976d00ee371410780ef09c6157402294272bce425c6e4831b0e6e371c8bc91271b854f5e22d847d08ee373c6e8803f27ae01123bbc0ef0eee5dd2797c3f51edd1ddebea97d11b7a089c6e0810100ee371410782b307b2091cbea97d11b7a089c6e08101045a36fc04a82351bae01dc6e2832100c6083c3bb87750ef644cc41093e52d16138c3098ddb1e5e3742be8d7d500ee37141b5820f2fa2459c0b78dbf04625f862aa8dd6afa301dc6e280ef0ebe43a4be882b32ee95f4603b8dc506d6083c07793f92272438c0818dc32f97371c6e4912785fe449abe4d0f101015db611482331b82065c6de472f875e1cbab35d7d500ee3714031820f221602546df822d045e59aab94d34905c55a962f5866b0c855a2e06580d500ee371410784e71bae08d411b966ba32e3732914c36b1b99489617184b307264892797c0cb01aa01dc6e2820f01e216f426f8dd307ea59e48cb822d1b7e4cd479786591b8e0974b3550f3820e040c4accdc10352354a01dc20f046608bc11b8dbd25d600ec6eb40e9845208cc1178dc12f9236f203bc0772e925a9203bc0e92f9601da074cdbd035237046ec819901d109868338dcc81d35a941b389591bb636f406e80ef21e637441308613054e007c01980e9011543ce07797290e9318c415340779b7a01dc10780ef1aa65f543a481012eda4cb484b8737010201ec233803d1bb237449e68dc292b35f8406e801f12b25a2c8804959a1e6354c6de823b032e06dc4ac50f384c609a46e380771b8208941148dbf075a37341cc92291d33371c6e18dc9060e0b9c53047499b8208a46e6822b1bae08946df8e992fc2376c27383250e92040c8794e999b8208a46e682251b7e01dc1348e98aedb354c03b80ef2faa15542ab8dd71ba208c41158dbf1b82376408093cd2f96460401e8dc2ad17))))) (q (q (q (ReplayFast.packedGroup 6 0x136407487ff103e141425a8dd90aee11cc2c98dcf1ca2170a2e0c4f1245217046a94e5188b603a4110821d042e088c6de8dbf1b8237340988e512cae1cec3ff965525de153c2e04e51831e39422e0c4d901d2595c398873b10321ffc8a184b50aee164c2e052ef8076468c0c351fb80be1364074803b225e208439a87f52cae450cb2a818f260612d41fa84f10aee164cada854f08b247ec0c586230a6a4b8a8fdc05f01d200ec89795b50e6a1554b2b8dbd031e061a870d1fb2dfe375c1358ddb04d2371c18f809709b603a4019801f2a3a114c7c3845b08f6373c6a9805f2ac64bbc29690d50ada36f4981822121c2595aab1c4db09fe374c73a96550cba0fa4b72551d9bb6371c07084f1088e374c33b865d27aa022c6a953d588de31a28fdc03308b259e4bda845509a6374c6ed91fb1b8a09a46e3865d1bb211ec2398d531b9e4c341f496e5228547ee2698dd908b611ec2398d531b9e4c341f4803f22864f543fb82b10fda370c24b82650cba371a012c68d04ae00cc017801f0076184c2f7802506ce547437682a10aca190c6e28187287a0c8c14e818f1aa6440c39893b51baa03a4b2b91791b9e370c303847323f6422426653b588ee481a012c02f007600940c68dd5089e112c08f8518804b17bc309868d006600bc00f803b01d200946de818d030a4ed422786eb0896063c9a4826721aa558c6e38dc31b8a50f46a996a92e350096309822b2d2603a412b802b004a00ec1919699012e02646e38dd3064e09942788dc32f1e03d46a9811b0562370414c81972d53440c3989178ad330c8c03084db01d2095c01d912f0e9a1e0c3ce829d06d6373419583d707260d4417282cf22ca371ab49c02b004a0884109821f1bae37046e684f726515a2e3278dd8aa1b5434a8e47c589b613942708dd51ba2374c0508872878f3704109836701ee03646e48337007601bc0cb81211b960dd46e6943f07b20f1c6ec87c50c561cd49a197c6ace7087c39a806101d25ddc6e38731001620841908dc52f324d428d3c21f00c203a40cb962b2cd61cc439a87df0eae469c0b4854f0016004c9ed8ddb2de6374426b886b2eee184cb89566b81d24bcab15c21f00c203a40008007000600f40b48dc30ec2445c9a687e90c2621ac6e8863d1bb64f6e26d8325225d46ae6e682151b82046c8d5520180c6371c04b87311042372c8d5cdcd043e36f410a8dc10076480248ac2b31229235630988d4a2fb085c6e884d72fad23366e78dd107ce135c03280a108b603a401d84f322fa376c9ed8dc1119a019c08b978f2336467c1958dc51b8e373430c821523565dda9edc4ff0352121a8bec4f309fe00ec196978f090d449640f87e91b9e116c074803b224a374403284d72dda0f9c6c293db2ce61aac21d8dbd0a9e154c25a8ddb0c26375c9d793a90e32371c6e68097042a0f64bbf8775048e063c0c38d651b9604ccb15512588b603a48be8dd709b2085c89285050d56376425a8ddb0aee18a42c996790a9e170a8becdcf1bb211ecb358d531bb600fc0d186ab22f959ae22d823b01d213fc27c806d067a11ec31492391aa604846e781a32cae1cdc39d877b0ffe59540509721210a5c3c123565581d213fc6e98e7509aa1412a03c4f900760cb4bc7801b287a376299bc09909b203a40d48dc100ce00ec0cc8555280e37343a28dc9022e5ef46ec47458aaa06640318099042e1364074803b062a1d143a79337222a07ac40f96991b7d57ee2a785930b854f5e19c91aca0bb371412c8dd1027a1e243c187e920ba5d5c0c782351baa03a46e28dd104b204f43c487ff2d5a5bb43558dc924ba376282ec4e5064618640c7806326da110421f8dcf001e014482e8dd7046a118c6ea505d8352370410b912f01ee022a724c1a91b82120c08f808f0076019cbc891491bb649746e7911f1b865a046e282591c9241746e84e49835237040c782351bae085c724970d1b7a1574b2a5149865a4522975c2af2e62370a911c3e709ca117c309843b0fd21cec01f8f7d1b82488c6e2885d2e5e3722911c03f07ce139422f861308761fa439d912b00ca44a46e48103056a01f46e1930322120de46e6968700e24846bbb8dc6a2530ca491e4f7d8202068c03e485d8c2610cc34681a91aa6047c01d8dc50c8a0c8c42e82b11b96370c924906d06a20bfc6e680f31b8e09741298519035611f46de8dcf06d6155c14e912926d921763468dc50c2641b41a8832705ca4a2c6e3885d2d5219746e7953d1ba536366c68223042e37349118dc09b1b119407484e500ca0c7c04b80d710421d3c84b87310fd2484497586191b8a4d34a0c8dc306ce00f403f8d8d1b7a15747be892ca5d7025c18f84e524220194074874d21d21d3c3f488210e62119401d872310d65f4c21f80071b7a153c03e8d8d031e3714b71818aa4230194074874d21d21d3c3f488210e62119401d861310d65f4c21f8007002a36f42a7807d031e062c1b3829d2ee540e632e869c98af4d441538dc704ae256618f95fa91db23b448cd67f1b8923b630984d701d2019401d86191bb613ec19686a90e3219646e68db5233e03d46e3809d04ba1e5c6df48d58c3211fe9a88dc4846b376408c84ed045237440d48dc100ce00ec88f8dc3046a37248cf925d1b8e5e446e780f52336487c1f3845f065a37146e68ddb042a23548bb8dbd0aae) (q (ReplayFast.packedGroup 6 0x1fa410e85951bae0fac2798dd28d2f040c0448dc709a603841b48dcd070637140988dbf04c200a427591d909da37446ed8dd70c32087491f410386d237341c18dc5026236fc09980e9101a37546ed84eb09da13a46e88dd70b5e374c30c85970d2e1c4c6a98103020237246e0855310ba335c0bb94408e2736fc0748dd509d2374c2768dd70b2e13ac6ed81a91b82041c6e487131c921912389cdc501d237542758dd10c322ae234bd72f24923722044c3691b9a02246e5836d86ee01c2044c4d301c20e0c6e28063026236fc04a826101ae1d34897874f220e43a489587f106da376c04484f109d237446ea86190b2a005409e972f2fc516562698463087502260988dbf012a098426983831b8a018c06b91070e9e1fc41b68ddb225e44ac07083691b9a048c00e802f1ba614041718393278a375c27b84ed1ba2375430c83eb231610ec6a9845b2d8a05d404445019ba6376c269809504c2018c3a787f1225e44ac3a6881d0cb24aac2ca85971bae13dc2768dd11baa18641f586970876140424b459589a600c400e849b09320fac1f484b51ba2373c21684731bb10db62698123005e13e427d84f51ba2375c6e98597278a0fac83143698706371403181311b7e02541308123005e0eec10d879b101a1e14883836909a613e427d84f50e9e37446eb8dd30fe2165c9e283eb0732359424d43698f3604cc3248785220e1e6c40681311b7e086c1dd83831b8a04cc0918031005e3dccb2483691ba655249ee90871b8e164ca09436980621e6cb24880d026236fc04a826104360e0c6e2806302663dcc3a6879d0f0a1f1c88383bb024600bc693933527ba371c389825d073243f493f82c30d9e1e5c0e683b906da0da42ed867f0b294cd603186590e261b3c3349334ac931e6c40681311b7e0254130821b07063714031803102663dcc3a787f10f0a441c1dd8123005e375cb248dd30b2e4f141cc8dc727ba19a432c86cf09360fac6e8856d2f6959266df95492b5716a4259554980c619643359335ab56371a7b9cf731bae138c26f8dd11ba648eebda93352df13dce6bc8dd1247613746e94d798ad25ed23c2c79b101a04c46df821b0706371403180950266098401880d71ee6375c3c284d709aa37446e9856924aa59e23c2c03102661e6c0988dbf0436025413083831b8a018c40680d70052008c01d84d301ea3dcc6eb8785077600bc6ea91b9023237246a982b31af2374426e8dd32476184c8988dc70cd64f7291dc6a9206f199c38986ce9ee713642718dd11af34954b8493d0901b008c014803b01ee03a407a84ef1ba91e6e0988dbf0706371401180290076376c3cd80f701d203d46ea84eb09da13a46e88dd71ba6165c2a9880c9acb19649ee8dc6901b4cec6bc90368f37376c0988dbf04360e0c6e28063012a0984aa4963d01ae44bc40d912b0f36153c0bb880d1ba24db499c8dcf08b6592474b480d8a9e04c46df821b0062008c014803b0ad2375c81b94430b26165c6ea8dd3248a40cc2bb479b826236fc04a826104360e0c6e280632c7a1d3c3f8874d103a43a4018880d1bae1e6c30c8dd11bb259e422a93b51ba611cc6ea85971ee6373a3cdc3bb070637140988261005e00ecb38865927ba371c9c383670f36062a406d63d006248ec6e88dcb0706371430c8063026236fc04a8261043644bc39a912b2d2635940c781ad1e9e20346a956938706371430c8063026236fc04a826104361d3487483bb02660074017836706fa4e1c14e91130d9e371c12c972f27ba370c6e485e5219a4c82b1ec13109ce13942708dd71ba2374c8549678aa931b94b1e479b826236fc10d83bb07063714031809504c2048c018802f27ba371c12e83990f360b0c1638dcb05ca19740d68dd31aa658ec06b923f220e0acc0e68dc90b265524259563d9bb604c46df821b07760e0c6e28063012a04cc1308123006200bc36785eb27ba371c12e83990f360b1c32e8dd32c76035c88381cd0b26421c38d563b826200c401180290076134c27384db09ca12bc6eb8dd51ba240cc85492068f37025413081230f3644cc8838747039a139427085931ba242946e94383ae920e0aa97c6370c7e1b3a831c49b0726418a97cc6251bb1171e018802f25f218f433395d52f690e0e01782a484c30e0c188802f054a0e0c2e38ddb064a09823b6c171213224d22e3c383062200bcbef45c38c6a58ea1c1c0c90622048c0188023005200ec6e2832306420c5418d8ddb1b9a37246e385c726525e3c6e08d5307060e4c1d18dbf0b86359c6e187190d52375c32481330a6a36f425981971ba645e4b1e93c48c93189c6ec45c39b8a0c846e683231bb65eb46e2831b1b8e0c8c6ed866b1ba619641908dcd07060e8c6df8393062a372401d80290622171cbc78d5300464ca46e080d501a2048c0188597278a1d9c3b687350fe2207c24d85c3000e0fac2a78dd12a5e116c7be43839b8a0c546e4803b00520c442e3978f1aa60c846e68023265237041c18dd50636371c1918ddb01aa0324018802f05c619a41eb95d50e32547434f8dd702665ed46de86491ba1171e6e283231bb613d46e984fb1bae0c6c6e383211b9a03540688311024600bc35082e307260e8c6df8597278a1db440f85c687070c8c6ed803b09de0e0aa8ec7150cd21b3a99ac4f50cce4cd2977c22300e20ddc6e6514388b6) (ReplayFast.packedGroup 6 0x354c03190f3070604c46df80950b261854399874709ba135c21a8dd31baa245483087768c2b164c04480751bb60cb419c813106660eb46df8dcd1b8e0e6400e80df1b920cdc6e285951d32372c12e82611bb2172c6a980f3006200bc89987db05860b1c1728659051612cc2fb86071ba6373c1f5849308c200fc20445cb835a44022cac2b32fca354a24dc08900ea376c19b8dc500c604c46df83391b9a0ccc6e3839904ba0cb46e490f3070603cc04a8261024600c43c0878322661d9489782c7039a137432c849a86d301d46ed81330c9101d61c18089026236fc04a813304c20da46e483270652371c6e2859500ea45dc6a98dd90b96424c6e845cb9b8a018c272874701d204046ea885d1b8101d62ca878101120da46e483291b8a018c0988dbf065637341938dc7073209741d68383012a0984b1e87470b96374430c813d22ee372c6a9810100ea37040d589768b9702241b48dc902620cac34680f30062116485492848b2b04c46df808906d237241958dcd064e371c1cc83291b8a09741c180f304c2048c01891330eca0b1c0e686590cba126e2c984b31ba50da61b48dc5005e04cc6ec8dcb06f20aa4317969486d3022406f801d06d20accb978d531ba221dc6ec4369a1e60e0c04480f3026236fc04a803106d2375c273849b1aa614046e885950c26165e89e84528b2b14046e890f301be221c6e1913d0b3114068798619110e370cb8b97311ba9126e1c18063026236fc04a8261225e44ac3a690e90076126c6e88619027a444c00a800506ce1104885854f031e062a24dc383026236fc04a8261011203cc09980310736125622d97b8873746748458613007e48a21b4c03106d2136c2728dd51ba215a4bbe4369851a018c8798383011203cc0988dbf012a04cc1308031003a1d343d790e906d237341cd8d530352370489086ab1bb2375488f84831dee370c84a905c87370e0c03181311b7e0254130912f011203cc018839b1ba2119cb96439b8ad211642288613072b116c8ce436981e60cc46e3825d027a0da46e84383811203cc06f81311b7e04cc1308031004600a4063821d0422086c6eb8dc11b9a42140d49329066a376c6a98dc91b8a0acc1b48dd10207119ca1b4089826236fc099803101120e6c6e88103043a375c1b4c5690935040e01480230076022407a84951b824bfc1ca8ddb1aba372435584db020603dc1b48dcd070637140988dbf012a14043d544958736374424a8dd3072a376c1c180310b2a139c26d963d2c76375c6ea85eb0ad24ed476e4595826236fc1088501092a374c1ca8ddb020600a4011803b011203d407b83831b8a018c04a8261024600c401780d70e9a441c40e923f0d3a371c32c92248a030e6c6e884951ba602240988dbf012a098401886132cf2114c6ec90a908b648e423b847b1bae373c6ea91fb1aa50e6e1ca8ddb020600a4011803b011203d407b83691b9a0e0c6e281311b7e098430c84e5073512561ca8ddb020600a4011803b011203d407b83691b9a0e0c6e281311b7e098427084951ba218641cdc5011b8208441cd450181ee06a497f8463286e354a24ac089026600c424a849b88b21b9436786231bb112561ca8ddb09c200a4011803b011203d407b83831b8a018c0988dbf012a09842a790a91bae08742cb95b487370254889967706ce5b121cac1030052008c01d808901ea03dc1b48dcd0706371403181311b7e02540998261024600c401787150e321b3c6eb821d072a374c26f859701ae1d3c883881b0fe24f142e583930a9e0e6c1718dc7247e184c354439b8cb217ac24d97b507d63742081c029004600ec04480f501ee0da46e683831b8a018c0988dbf012a04cc13080311bb2040c6e8909508b611cc23b847b1b9e37546a9803f056637249948dc104223df48fd87311bae208438c9750820700a4011803b011203d407b83691b9a0e0c6e28063026236fc04a8261024600c40818ddb0c325cbc2728dc92f1e4ca408f8d531b8237541088dcb01ae1d348b5922d220e20746e98393039a164c34e86590965040e0448dd906d237340818dc70266189ca8e86a8820700c40988133011200a4011803b01ea0e0c6e28dd90c4e3dcc07b83691b9a018c6df809504c2048c38a86cf0e32375c10e80d70e9e441c40d87f10206374c1cac6672b55072e1bb8dca820708746938d2907d6165c9e2849b092a072c1ca839b0cbe196c2dd91b10b9502261b48dcd0706371403181311b7e025413081230052349c69480e109a6040c0448dc70a021a5c6e887131bb6476427d84f51baa375c6e9821d0b2e118c1f580d7225e1d3c883912b0fe24f140e58595126a126c24a83950736185430d87848e275cbc6e48dcb075648b234bc5010706371408180891b8e097426980e106d2373403181311b7e0254130812309ee13c427c8dd71ba6376c10e85970cba1d3c3b487f10726427cb9f8d530566372c9168dc88a030e0c6e281030112371c0988dbf02661a5c6e884f709e213e46eb85af1ba6376c10e85970cba140455d46978d2e37541c18dc5020602246e3825d09a6018c0988dbf012a09840918d271a521c4c6ed84fb09ea375c6e9821d0b2e118c1f580d7225e1d3c873910722561fc430a861b278a072c49a849b092a0e541cd87858ab2196c8d2471384ba134c0988dbf04c204f430c8789247e))) (q (ReplayFast.packedGroup 6 0x48c018802f06ce0da46e490f3054a5a1c3a3874d01e6371c3b2881d073207342c98671096640e46e9427b89d63752115c1352a5d01de24d8d5304f6184c03b836700ea36f41308031004600a42ca8dc506d6373411580c70442084c10c81631bae37046df84f7026a4b6c9948dc71b920974159829922061cc424a8080845701d46de80770b2a37141b58dcd0936354c115827b0c260d9c0308261005200ec30a83951b9221cc6ea83d701d21b9430d82b11bb2370c31186290d9e376c09a8dbf012a1d3440e869d0cb2359a30dc031005201d46de807706d63734130827b0c2608ac24d8d530c2a0d9c01d83951b9221cc6ea80e9247e371c96d8dbf026e025429890e7233a096422d8dc32e7a11421cac27b0c3618cc31c84f904c243cc11586130936354c159923f1b8e01d46de807706d637341b38031003a008c014802f25b651ac6df8451012a0e5230dc26121e608ac13d86130936354c159923f1b8e01d46de807706d637341b38ddb1bb2186c3d580952e69186e13d862d0c46376c018801d004600a401786ab1baa51ac9da461586560cc46e48dc721e60acc91f4595af8209ea24dd13d00ea00c400e822901160384228909d0a6215ca115c22b09363732115c22b1aa6034c13d861300ee0d9c03a8dbd006200bc1b58dc50c7a5a1c15297bb26ea417c6ea449b8456354c269827b0062008c014803b093603d497883392f76376c82f965a893744f408c82291baa13646eb422b80ea126c981822a893709ec03b80751b7a376431886291b8a376c1b582b309b637346e492491ba908ae24d80cb01a6134c13d861300ea36f413081230062020422d84510a9e05ac84b93e50455126e269807700ea36f424d8dd509aa136c26c8dd31bb6375c2ca8dc50b2f0dac107449b8062134c09180d300ea36f4398875702d6153cbbd8450870737349788dc6858701d46de8023005200ec1c1427b806209ec22982c32e110e0e90f811f1b9a466c1b58dc4858700c413d845308b601d46de8023005213fc07483831bae126c6a993030586034c109821f043237046e68dbf265237246ec84731b9e595c39d87ff2ede141c25a93b91ce915ae01f80e923d2141c6e984b527710b0e018827b08b201d424d8d53260603a42a78dbd024605ac161909709b61cdc6ed96571b9e5c146ec449b806209ec2cb438381d200c413d845300ea36f411084d9058644f46a942c3806209ec229845b08b2153c03a8dbd04c2048c161816b222a425c000890a858701d4981427b80ea36f4130812309a613dc27884eb1bae374c6ea8221013203a413d9115008b01146de427b80ea36f427b97e080ef01d46de8261024601dc26984f709e213ac6eb8dd31baa088404c80e90aaa44fa03bc01d00ee09ec6ea82c3292e354a161c2c31b9243cc018807708a6184c228807504c24c0c2b590972d4608aa161c27b1baa00c403b845308a2008c014803b0586047c8a4919f2f7509ee018807708a6184c228807504c203a413d8dd70452354c24d856b260611bc6e4875f212e0e0c87487371b8a01f4002829c893700c403b845100ea09842b5875f212e4c0c874846f0e6e172c1e28dc484f703a4018807708a6184c22885310a9e01d46de82610246088426c913f27ea54bc6e2407780ea09ec84b87370936354c03b8dc507063724bbd8dd52606172e87996571b9e171e7c38dd88b2b01d426d84d91bb6375c2e397252d8604da1c1c02f00760b0c194838280ef126c6a9827b212e1cdc3af90e908b609841e280771b92032c161449b84f61d843ff845b035211e423a8dc11baa373cb2a91251b920b0ca03975080ef01d46ec847708e64c0c03b8dd4875b0eb403f43c5856624541d6c005052d09ee03a8dbd093637341e280d3042608641618dc11b7e37240d481351aa60eb46e282b30ad609ecb84456b80ea36f4091854f260605b213dc2c31b92098401884590c26495414d8ddb0f121aac13d43ad866a0eb21e2c0751b7a048c1e2449b80ea36f4091821f078b05a4022c0452606354a161c0751b7a0184130812300620f14194832b064e37146e68dc7043e025c161912f01d23754bbd845108a6153c30993b3086b1d749c343c580ea36f413081230062008c014803b01ea5e3c07b811b1aa637040cb821302d2444484b809500021cdc6df807d026a12521d6c0751b7a00bc11082130432375c6e08dbf24ee54bc15343838f8a376c31e82a686d30ca401797c28587445c3c1817123d64e1a0c5d13f01af0d9c15440898ed61f243ce87670f0609741b582c3052e0d048ef407584c2048c0188131026636fc04a8089070601d46ed832d06720ccc19b8dc91b9a371c6e290f30732018c1b480d71ba235e46eb923b1ba64f1426f90fe81af007404480df00ea376c1968dc9066e37142ca81311b7e0ce46e683331b8e0e64879838304c2372c2e58d5301ae063c7a781ab0102370439883d90f860f1206bc08900ea376c19b8dc509360ccc6e3801d01be0cb46e4859521c60d9c01d818b011201d46ed83371b8a0ccc6e3825d04c2007406f832d1b9216546ec8063026236fc19c8dcd073243cc1d68383012a04cc091802f1d3210d40e6876b220e1e7406b82c309c60b946eb828b0ad6482a21ac01d0112037c03a8ddb066e37141968dc90b2a0ccc6e3849b1b96097413082990b96) (q (ReplayFast.packedGroup 6 0x1864082455f886a062c6e280751b7a09840918339066637346e3821f06d646ca280c4350316371409e8dd700f236fc03a8dbd04c2048c2d18dd3013214042af8ddb0672373410f91928abf140403c8dbf027a375c2d18dd30b2610d40c58dc500ee374403a8dbd04c21864ba693411b9a19741988dc68a0303cc21a813d1bae01d46de8123018e03a48798dd51b920b0c196832702e2376c6e387590fda140221ac0771ba201d4bdf418b80ee374403a8dbd0aae062c03a8dbd086a0ca46e490f3066a373410f97268a0301e46df80771ba2164c2d190751ba5062e03a8dbd00ee37442ab84350652372487980751b7a0cd46e6821f065e371c04b8261024600bc0c54495843e083a21ac0791b7e04d401782a5054e4be4971439589e655ba1b4c023005200ec07b80e901ea13b46ea413d805e04f46e28369066a5f0c09e8dc506d20cd403a8dbd044201dc6e8855d00f236fc09a8261024600bc49687610fd20e5489f80970132003c6e38dd308820e8c309944f055a19b41c086ce872b00bc21a4369827a37140178dcd06d20e548798dc9065210d630d8613054d0e566e6839500ee374409180751b7a0da449687610fd2445c09e8dc5044215740308261005e44fcbbb800f1b8e11041978613055a1ba41c4439580ee374409180751b7a0da449687610fd2445c09e8dc5044215740308261072a44fcbbb97cc872b01e46df813521e6372419496a10c26186a1b4c13d1b8a0da46e490f306ce01d46de822100ee37442ae802f05525c9c152413d80ea36f409e836b092a373209ec13d1b9201dc6e883951bb6186421a80751b7a08842ae82610246186c9fa913e892b12546e0813d1b9201dc6e883951bb6186421a80791b7e01d46de826102460d9c6e592db1b8e025c2808101235a354a280c2210aba205c88a4495827a372403b8dd1072a376c30c843500ea36f4110855d00f236fc130803b092a025c06293f51b8e5d341b38dcd07460f5a24ac13d1b9201dc6e883951bb6186424a843580ee374403a8dbd02460c9c1958dc71b9a0dac21a892c892b01d46de849501d2186c6ea836b2492373224ac0771ba204f46e480751b7a08842ae8261024600ec88a818f1b5d0e5609e8dc900ea36f411080771ba2157403c8dbf04c2048c01d832d101a097c88a913f072a063c1b3836b1b82373408d83d703aa093212fc0791b7e00c401780970132371c12f8dd2872b04f46e4832d101a01d46de822100ee37442ae82610246445489f819706d6354c9eb8dcc827b01d46de822100ee37442ae8261024643cc09e8d530352370424a8ddb072a126e0cc9114872b00bc04b80991b8e374c1ca866b2d5d125687980751b7a088403b8dd10aba098430c972f01110e5603c8dbf00ee374403a8dbd02460e4c1d18dcd06d624b487c83c2827b43cc03a8dbd044201dc6e8855d00f236fc1308031005e0acc04486191bb604f404b80991b8e374c199825f89ea19ac17181df096504f603a8dbd04c2088403b8dd10aba048c981911481134a0cb3a844080f3022403c8ddb072a371403a8dbd0432025403b8dd104c2048c011802900760cb4406813d01ea5e3c08d811f1aa637046ea819709ae579c88885971bad04f603c8ddb00ea36f410c809500ee3744030826109a613d427d84ef0e9e374c6eb8dd50fd20fac2ae84630871022603a8dbd072a3714044836b1b9a01e43878dda8113372404483951b8a01dc6e880751b7a008c014803b027a373412f84d309ae41f407a92ff1aa621b46e0425f9b9204f46e690f300f2376c03a8dbd0432025403b8dd104c2048cbd7913e827b022487983951b8a126c03b8dd100ea36f401180290076134c26b80f51baa046497f8d53285a3702044d0f300f2376c1ca8dc500ea36f410c80771ba20984091803101e60ce41998dcd1b8e0dac1cc80890936073426e85931ba61a8c2594079872a371403a8dbd0432025403b8dd104c218642728079027a3724879850104be354c1b586151b9904f603c80771ba20e546e2861900ea36f41938dc70aae4f0a03cc0771ba20e546e2861900ea36f40918023005200ec03c813d01ee03a430d80f51baa0dac27684e91b9a375c6e99191128104f603b8dd109ca0e546e2861900ea36f410c809500c209843a6874f21d21fa412f84951b925cbc280813d1aa60054002844102ca442a24ac0751b7a0e546e2825f06d6373403b8dd109ca0864130809500c21d3c3f4874d103a1d1c3b280790c32048c018803b07ae0e4c34e81cd0cb2164c8d68d5306ae48f40708dd50966462c6e9425f80ee12546e8407980ee374427283951b8a186403a81c11b7a086404a806104c2048c6938d2906ce04dc28e861b0e9a1d3c888913f222643a43f4855f2e5e0a7400a825904be10ec3c580788c3701dc6e880751b7a048c0118029007603dc07480f51baa13b42748dd724e6374a1cac02f072a186c8798d991b91186e1ca861b005e035c24d461b80ee374403a8dbd004600a4017803b09a6139427184d71bb6375c6ea83372c9a46e415680f502320f1c6a94395805e0e5419a8595a0ce0a921cac39501d243cc6ea91291b910e563098dcd1bb21894315839500ee37446ed849589ca125224dc0771ba2125603a8dbd012a086409182610aae44fa1cac0771ba2376c27280751b7a086404a806104c2) (ReplayFast.packedGroup 6 0x43a439d8081075a063c24a4559867a5d64bb24397867a376c27a8dd309f6375c23183eb0132095c03280e909a6008c01d8d271a520a3413182691b86371c18982e70c921d3489787250f3a44ac97084390876197cbce855b0ab215744298dbd072e5ec2324d1cf0c73088411197b28c37186c27c8dd90c5b43843a4461b8b2a00ec9d545cb807613dc2e583290b2a4eaa2e5c4f71b92186c22c854f0ad25bfc6de93030b961cc43ab82a9054e0d9c19a816f043e373230dc46f01d200cc1f283ed07ea373c6e984d526a2576c6e38ddb0d565b9a30ac393078516562ca94188b2f49646eb45958236370408f8dd5055b372c1b3837906ea36f48d38dcc84c3037c9a18dc30e721ebc3988795004616546e682ad1b7a0de44228261042a3702156c7310f2a16546e680df2686370c39c87af0eae038410f826106ce0dec0b7854f0aae5d12130c0f701be0984156902f2f4e371c97f91731b81165606f93431b8600ec1ba82ad205e095cbcf8dc68abf00f407b8f7d00fe370415a811b1b911406011818f2606451c6e5449b85660c54879802300761cd43c18081078a063c981849586ce061223fc3ed21e6142c6ec86ab2e0a376a21acdcf007e11bc159976f23d2374c1e3c73b05660c5487992cf2cf2153c8a18dd70ad20dfc3888dcc86ff36f410f919680c7139418c90f308ce018c6e3809706d23714b97943686d3119c88493fb1b9a0de46de93030aae087cb534063863243cc03193512e5e37121a7c46708da37446e784eb2471033e0678dc48587179430740c7807a0c64879943700fe3714398806b0f2a031a123cdc7042a5dda063c03b06324b84a1b8dc712723712031c467286e11fa00cc3691bb218a46e8861300c604646a982c31b9213bc6e58019069e371415983151b8243cc0d1837f27ca47c43bd80d3018e091c6eb83d9041d0da603181191aa60b0c6e48dd909de372c00c834f1b8a0acc6e090f306fe068c04087370ef6195423b847d1ba2373c24d8dcd0e32375c06382172fad0d3e06f862b05560de41e38dbc80c713bc6ec803b06d237646e582c31b920d3c21a8d53062a018c00c8dc121e613bc01d81a306fe020439b877b092a11f46e7803f0a02126c6e6875501ea157c04e82111b7d157e277803b01ea5ccc03c910a8937068c24d4501a1e60ce46e6849b842a0f64123449589de146221ad079090641bc04780212486373c0c78f6f1b7a08d46e8857108be155c549434f89de00ec1a78dc505664bac6a9401989de00ec0d4811d1aa6006415983699b8a0d3e19b862b2755006608e90f309de006421a8dc70e621e541b48dc5066e0d3a21ac1a91aa60474277837f00fe00fc6e7847d0a310dfe23684671b9e3744314923886d3008c01d91032262438c309836723ae36f41b58dcd06721aa432c9194803306a46a9811d09de00ec04f83331be2471403680191b7a37449818557010246bc49a8dd3275219ac309953d2fb10d3e01d806b0c5624e49a186a91b8e370c32c92e085870cb491e426180be40bc6d28dc71b86025c18e803d221507261948594831707240c58dc683931d8c3ab84e10d1a124404f968726a20d9c1ba837f24da09846de80f70391098619a806b0fbe026401d86130c6218943178dd100ca0fac22088210876153cbd48dbd10fa084c6eb8dc108c649d46ea418b866a1fac3ca84e10cba062c9708dc304c24d0a0c5c4e10cba1fac6e4818b04c3184c34e418b866a1e549a1941918ae370c1bf82e51b7a44341a7410587d613843ef843b0c32371430989350a9e01943eb87950132008c01d81051b8e41d432e85930316372419482a704ae0b1c1c9839904bf435c6df418b8f2a00ec87992e11042370c11193431bae04f607985d8820b0fac27087df11aa10ea065c2172665031e2718dd108ee3cba03bc11f229101d66e08d5300ea01dc6da8dc880eb01e401d8075065a46e203cc0230056006c01680a11ba6376426e8dd10c5211dc9e9407780d601dc6e240759b82354c6e4807509a600ec07a80771b8a1c641e38dcd07b2354c03a819701960354a158dd91b8618ac3d6902f2ecd01dea16820e80eb0cdc19c8dc5285a3732011c03100ee374403c8dbf026a008c26984e509c613746ed8dd71ba6168c81b84b2804701e46df80751b7a09840918023005200ec09e8dd7086a031c0828ddb04be13ec07a818b1baa4bfc8e481191b8237246a981970e81062e0c582c31b81062e03b8dd108c604146ed813d1bae062c0d48d5300ea36f41308061086a031c1b4825f092a47d20c5c1051bb6062c6e2813d1bae008c01482c31b8206a49938d5305663722161c0c7020a376c12f813d1bae0da421a80751b7a098409182130935041609e8dd7018e0da421a80791b7e01dc6e880751b7a0984091801d004600a401d81051b9247246ea82c31b82084c9828d532f1e045c27991011ba6063c04c91148587031c082906d1b91041603b8dd10316371430c813d1bae031c1b4843500ea36f4130802300525cbc04482131b8206a493a8d532e563752063c4350316371403b8dd100ea36f41308501018e157c6ed86192e9a373419583311b92371cb9790a3226237543c487e926764db46e990611b9d031e07984350316371409e8dd700ee374403a8dbd0246031c07490f31baa3724161832d064e05c46ed8dc70ebe)))) (q (q (ReplayFast.packedGroup 6 0x3a66e480e92b16376a074cdc904f615646e3831b048e375407480511aa6017c32f8097225e1e0c9c383670e9e207c311810100da008c01d86671ba6028407a832b1b9a0dac6de818d0a9e15a434bd4431bad199e6e4827b0ab2371c18d82471baa03a40288d5300be197c04b874f0f9640e232fcdcb1b9248848d546238ab2371c12e831b00a2354c6e582471baa03a46e4810100be03cc26984f709e213e46eb8dd31bb6188c328d2ef044236f2311c0970e9a1e748b889588ab301446a98623056215646e14623848e37540748dc9020201b413d803b1b96188c8cf855909a613dc27884f91b86375c6e98ddb04b202649ec832321d2197c87346239b96091c6ea80e91b920404036827b1bb201446a9805f0076371c04b831b22621e0c87486510c4603d426984f70e9a375c32fd2ef278236f2311cdc7014222d43118dd28ca3371c04b80e900a2354c02f832d0656376c6e691ab27b5188e31186290cee376c32e88b68ab318546e442479b92376408084eb08ee1462080c9191bb219442ac8dd100a2354c32f8dd30a26373c2308dd11bb21564328865f1ba6144c6e783e70032376c272827b00a2354c02f843b2256492433383571b9a37041938101048d144e23e85128ccf374432880191bb613946ec855904f601446a9803b2492372c6e6851904a611f40d58dcf1b7a155c1f3836b043e110484c932c8cbf374432880191bb6139413d83eb0cb610ec3f0913306ae0d4419382e51b8e09744ac465b80a23a5a328c5590cb619446e3465b8cb6374c6e88dd5123209ec0288d5323161f84899825d063645acac58dcb1bb646ac4ac832b22e1196e6e88dd509ae01446a9846501d2156413d805f004600ec050919b1b8a19446e383572b16372c1958ddb1b9a46acbbb912b0f0610fc814854f06ce0dacbaf4651807636d48cf4649aeee1e0c9c34615864e5cea2adc2ad1b8115660798356892b1194baa43c389fe11ac73a91e907d25d5434787310fae125a13dc27b1b8a184c6ec958b1bb618646e883c3259e12546ea932308e2133a24ad45109291426bd28dc0892b562c6ed827b1b8a18646e8861307864b3c6e980511aa6371c32e867327a9043632e84ff09c200fc2358e75021a17dc32843c388b609ec6e28dd92b16376c191803b00da11dc2398dd51b9e0f0c8cf84951b8e375c04b83ac892b00ec036919f1b8e01446a9803f1baa03a413d8dc50c26136c24a80a12cf203d42b4832b2606480403e4495aac637521e1c4f709e2375c6e98099075b11cc6e7845b00a2354c72891fa84f70ca413d923d1ba909ee30993511b8e00ecac58ddb06524eac13d8dd100a2354c6c688ed1bad09ee19480511aa6186c13d4245831e061211ad0d5054d01460288dd884675e5c6de422985ce0d2a0d4c08b25be5baa06bc319225d033e30a81e080a301446ea82451b7a035c6ed80cf1ba211ec3148f6f259e00cc1198dd32cba375c99b8dc4819f033c6e4969b00a2375407481a91b8209146de822789ae084c0cc84630aae089c00796a681af033c6e4969b00a2375407481a91b8209146de821300c2136c35580d71ba20664b7685572c01089e0cc84630759035e0288dd509b61a340678dc92d3603a40d48dc1048a36f4109847b01ae37141138097013202546e38dd31b7e4224967854f0c264fd4ba6827d1b99089e23d822700a2375407484db048a36f403080cf1b925a6c0d48dc104261d3c40f868d01ae371423d86ab0a1212d41148dd3211257ec2bb4229819e37240288dd5048a36f40d487451b81035e23d80511baa18c4bc992df21c20fe422b959f0551033e0d48dc12f22035c0678dda81af01446ea81a91b8200eca0385591ba25dac6e940cfa4ba373c08b81a91b825e440288dd50452022c89380d7004211a40678dd12f261922067c0511baa11a42a784db01d206a46e082451b7a084c219976b07ce1c9c0678570845349746e780511baa06a46e0847b1ba245f4bb58dd7119a374a06bd25d1b9e09146de80d70aae15546e882278452375a06bc0511baa11a462f40cf9ba613cc113405180a239246e4405180a200646ed824509060464893808b0042481cbc980ce80a35a6c87980191bb6120c1228dbd0352370408c9127046a375c27382131ba241e42ae801f00a250546e7936d07ce3714220861301ae5f3a122c2451baa120c08c970a848b12540d48dc1048a085c6eb85691ba25dac4418dd2848b06a46e0803b048a372408b9791078615642ad8ddb1bae13ccbad43c3835237046e9976b078637422adc2451b9249746e7855b08f650f41fa979308d2192654a91591b89156e26c82451b9249746e784950a9e374422e83e7249610e22acc4f5065a5e3a24ac02300765c1c0c343c39ba606a46e082451b92045c8354245848a37446e5847b035a490c6ba808d01c215940109094848b09146e780510902372c0d6808c848b0f9c22e84d72d3603a46e5806503523704011803b035a061c0c291470a9e0d9c6e6843907b21f94895877b0f8e44bc12283c3012a07acbbc43ad8426155c393408f89ae11748f240179ba203846e283ad1b8615646ed972b1aa6376400b905d011d0eb618a806501d2134cb8b8ddb09ea13ec6e98dd701320fac23183ad225e44ac2a98438875b008c01d8217044237046de81a90aa6354c49a87e70fd2) (q (ReplayFast.packedGroup 6 0x446c074833d02060cec6e684eb00f2371418a80511aa60acc87980230c26043422d844b08ee49341bf818d07361bb4b9196a52149043603180171ba203a40818dcd07ea13ac03c8dc5062a43cc844909d0a9e5d346de85690e35040e00b8dd109d601b40288d5301d2018c6e282b300764bc46e38dd908ee4b3c30985132262373c881803f0e6211b448a4079802e37440818dd500f204346ed84e11ba60416bbd92ce820704146eb80e900c6371418a90f300a2354c159810306fe373400b8dd100da136c26a8ddb1ba60284842410d8076005c6e8806d00f2376c2708dd309a603a40318dc5062a43cc0288d530566040c1bf8dcd25e25eecbbd908880f304146eb80e900c6371418a90f300a2354c159810306fe373400b8dd100da01e4842410581d2018c6e2831521e601446a982b302060dfc6e680171ba201b401d84d909ce137c6ea8ddb1ba60ce488d4103802e3744011803b020a040c0c34105802e3744011803b02f20634081c5691bae136427380c71ba904061b380230076063c0b197a280d318640634017802e375403480c78032376a034c0511aa603a40318dc5062a0acc8798102802f10cc07480631b8a0c540288d53056643cc01d972b002e119426b8ddb018e371c04f833301ea01a46de810110fe017c410912f211647d43988783000a02040b282968203087c0828dcc818f018c6e280511aa603a4159972b1bb610cc00b80c71b9a0ce408081051b7a48dc04e8dbf043a5eb2082c2212f5904060318dc504ba025c26b80511aa611940748315056643cc02f80230076208489791f50e621e0c2a78081052e063c0b28100818f018c6e2825d012e135c0288d5308ca03a418a82b321e6017c011803b018e208489791f50e621e0c2a78081052e063c1b58101830e36f2063c4d700a2354c23280e900c6371418a82b321e6008c01d821f1b7a031c14b878922061cc448a8081000e063c0c3854f249d031e10f8dbd01d243cc1b3971880c703a40288d5302020c4419b8ddb00c6375426d86ab018e3744ba581050c261a6a082c0511aa603a4879810106220cdc6ed832f1b8e0cd46e680631baa031c6e884650316370c26d809706d2372a063c0c700c63754080832f1b8e0cdc6ed80f300a2354c6ec8f870c62373c967810d1ba5031e08083371bb603a40318dd5065e371c04b83351b9a0c4487980511aa6116c0c58dc3018e09ec6e881051bb109ee13d861300a20cb46a9427b9bb21aac13d832a818f01446a980e921e6040418883371bb60cbc6e383351b9a116c0c58dc304c6018c6ea809701ca01ac0118dd9020a374406385590c5e4b9a082c0511aa618c41d685cb1bad031e02880630866121a031c101066a37341978dc7066e376c18880e921e601446a980c708b6062c6e181051bb2372c23b847d1ba2373c9118062820b116c1978dc7012e0cd46e683371bb60c4487980511aa6376423b847d1ba2373c27283e7007e01fc84587310446086c10a87df020a375c6df8dc10872374c2a7839484535dec6e8418b812e017c01e82b505ce096c03f87310e721e543d792e122ca08a41a483bf0d222082063cdd902020cbc6e383371bb603a40638dd10c6246a492292cf07f2374c33b865d0316567c9fd418b9b8e0cf40288d531b860c1c15a8396818f04041978dc7012e0cd46e683371bb60c4407490f300a2354c02f84e5053e031c6e9953d07de13048308659124e10b4b91805d0e9a370c3ce92e0818f04041978dc7066e376c32e829f031603cc07280e900a2354c2ac861b1b86196c063461b8c0e194a2acc06b00a2354c01182b51b86372c13193fb06f64b9a14fc0511aa6373c230818b02020cbc6e380e9067a0a7c9fd97b71b850a7e0288d531b9e118401f818b02020cdc6ed84e5065e371c04b83351b9a0c44074829f056a370c196c0631b950a7e87980511aa65dc4845418b82020cdc6ed84e5065e03cc072806b01d243cc0288d530c2618bc312829f065a374c2898dcf007e0f9c230818b24f10cb66ed8dc7067a01446a984910cba19dc0c58a9908c2373c1968dc3060e0e5e1738a70865b008c973418b80a2354c01182b51b86372c97392231b9d040603580e921e601446a9805f007604046ea911b1ba602641968dd1031613741f582b50032370c6e58ddb26864424a1583790632184c6e68dbd043e44bc895846708750cb60808dd500d600ec27580f5005a376431884772489062e0808dd500d603a40288d530076062c6eb84ed127203d46e380191bb61974196845b018e370c9a193cf116d0cb60288d5308ce22c20c5c0511aa6119c26e80990202375407490f300a2354c6ec80191bb60c640c587232116184c01e93431b85062e0288d53004600ec31c8223044237346de818b030a1cc40c78080848f19446e541019bb203a40288d530202374426b82470c2618ac6ed83190d565d2c34d432ba1e601446a98495006e001c01f803d10d6373c6e187e70c0e098c3d7828b05ca0d2a13dc6ab09ae01446a9846521e65c5439d424782023744074833d00a2354c01d93431b8600f415a84950e721ebcbb482a7072e4eaa114c31304510406318862d0c6200ec27c93aa81d301446a98dc91bb204041238dd501d2371419486310c3503a61238dd51b920404036803b0c4603a426d84d51bb6374c19680a101e9) (ReplayFast.packedGroup 6 0x546e885691bae01446a98dc9004a3714159801701ee126c3fc80631baa1364282850b08fe4c343558dcf1bb2374c6ed81030c520f1a031c819003200546e885691bae37240128dc5062a01446a9854f002e03dc02f811d1b82085c0658dd30b921714273977b0b26376c967869f214900566e480251b8a0c540288d53056600642a780630e621f7c881865b00da01a414c8015087901b600c854f00c61cc43ef865b1b9200946e2831500a2354c00b82b32206008c6ea812109ae10e400a829706ce475c6e5406380a2354c6e480251b8a0acc00b80f7004600ec0318185031e48c4040406380a2354c6e480251b8a0acc00c854f002e03dc06d80d900460d9c37780631bae158c233855f00fe370c01f826725ce373a031c31500a2354c159801709c6018c10b8dc125fe118c24a83c5000e493c3c44063802e03dc0288d5300be02240348dd508ca018a012c02300760094ba4818480c747d40008494804b006400b80df02fa00946e885650ada4f1a012c01902fa063c6e4801701ee037c0288d53004a1cc4b489746804b00640be818f1b92153c00b80f701be01446a987df1b963d3ca158dc3056a5a441308613087e1394bcc8dda8033008c01d818d2ee600946e480191ba2008c01d818d030e063c00b80f700a2354c14682b300c618640348ddb1baa048423281ab01021cc499887190dd20e1a031c0251b920c540288d53056600646e88023007606340c38179002e03dc918871c804b008c01d818d004a072c6e64025802e046c6e0811f1baa00646e88023007606340c38179031e0d9c07b80511aa6017c10a80251b8a0c844888dc300c6184c30c8ddb1bb201b46e797832cae374c39a93a9242101b6303968a80c7005c07b80511aa60c844888dc30236370410a805f24ce373c6ec90b10c92371a012c02300765d240c64019804600ec0c6818702f2063c1b3801701ee03840288d530032375497f811f1b8206fc6e4837906ee0df46e28dcd12120acc18a82150c264a0200cc023007606340c3801701c201440128ddb0032372408d81bf06fa5c7c4844025804a00646e4402580a2354c23780230076061c0c7818d002e03dc07080db01b2046c0df837d2f1a24249288731004a00d401b807c8033014427f80230076061c00b833d2346048200bc0e921e6005c6e88105003213dc1238dd6803301446a980792606005c6e880511aa603a40318dc50566041403c8dbd043e373401d82191b7e027403682211bae42146ed80191baa1aac9788dc70426043418a90f302c61cc439c91030f5e438c898834d0696059c30983b52cf247b48ab8dd309964c346474079821a00646ea8079002e374403680e900c6371418a80511aa60acc011803b031a061c1b3818f02c61cc488190e3052e0a6c6e380050c26027cb3c91ed01ea374c6e783330786376a0b1c10d0032375400b8dd100a2354c07480631b8a0acc87981030102373c22d83ed08a1043600c8dd5002e374403680511aa603a40318dc5056643cc01d810d1b9a4bc46e381630c2644c488187310a0247da0b1c10d1b9a041400c8dd5002e37440288d5301d2018c6e282b321e6058c6de82211bae4c0c23780811bb248e421a4163821a37342a780191baa01e400b8dd100c6371407490f300a2354c2b48dd70a0211bc2e0849b1ba61fe4282847f2619043608280171ba2087c1118232820b00646ea8079002e374403680e900c6371418a80511aa60acc8798023007604346e381051b9e00fc2358103211649343988099001a184c88188191ba659e414b84f106ce4bc46e6836b1b9636f40c291d72f4104160868dc7013e00646ea8079002e374403680e900c6371418a80511aa60acc879805f00760fb4082912f0132374c27892f101ea373419981630c26210c926845b2111058e00b8dd10132374c2789166820b04346e3809f0032375400b8dd100da03a401d810502c6114c97880f508a23734199884282c7041400c8dd500f2005c6e880511aa603a40318dc5056643cc27c84f11bb6374c35580990316115430981630f5637320c5c54f01d2018c6e2831521e601446a9805f00f2005c6e884f11ba602643a7881f0032375427b8696821b00646ea8079002e374407480631b8a0c540288d53056643cc02f8097247e4d148978613103a1cd40818dcf07da041496793d11ba6376c32e86ab0d3104160288d5301d2018c6e2845b0935040e01f846b2ea9006600c80171ba213ac03680511aa603a40318dc5056643cc01d8105031604349788dc7038e184c2388dcf007e040c3f787350f0601ec08090e28207041400b8dd109d6071c309845307ca040c6e98ddb007601b40c5810d25e2371c32e8079241a125a0e3c1031ba6376c00b8dd109d600ec0368105031604349788dc70cba018c6e2825d00f203a418a80511aa60acc01191310f0244cc3f682c70726145425a84990b26071c12f418b8206374c04c80171ba213ac03c806d01d2018c6e2831500a2354c15990f30076062c91f81630705062e07480631b8a0c5487981031ba602640288d5300f2005c6e884eb05660e6c6ec8613069d058e03c80e900c6371418a80511aa60acc879805f004600ec8739113000a0d9c1b5910b048a36f2086cdcd044608546eb91db1b81041600b82288207005c6e8810500c600ec00b8dd100da))) (q (ReplayFast.packedGroup 6 0x36c06c80511aa6008c93b804500e2373cbb7856a80e301741f6803504ae099c14c85670c2647b2022c017002a36f41098dc125fe01442378d52806f005c00a8dbd0426370497f80f700a247dc6a940058032372400380151b7a005c07b80e100a2354c02f8821225e442ca1387310f0600142a780810532116c21b861308ae3742012c0151b7a005c07b80511aa6025c04a80cd1b8e36fc13e87868033001c00080151b7a005c07b80511aa6046c6e082130f0e0d9c00c8097012a5cda00cc0151b7a005c08d8dc10426047c6ea80f700a2354c02f88210e620092003c001002a36f400b80f701c201446a9805f05660ac46e48dd91b86047c08d8dd51b82065c1098037104244bc398912b2cae00646e780070006444488a82930a9e21ac6e883ed240900de00a8dbd002e046c6e0821300a2354c0cb8097012a5ce401b4019802e03dc02892f31aa5000600a8dbd002e03dc07080511aa6017c6e6821f0002372408f811b1baa37040cb80191b8a0dac4888dd9008a370a00cc0011b9200646e6806980a2354c8a78dc3007a005c00a8dbd023637040cb811f1baa087c07b805f2d0e371cbbb87352cd5000600c80511aa6000415a82b300fa370c1318dc48003005c07b80511aa6017c00a8dbd1b9a087c000912f0f06445c41087750e620064070803f1b9e01a46e2836b27f2444c1e2807f00f2184c0398011092a4ecc6e8854f23d901a600c80511aa601a401e8dc304c6005c036c0df054901a600c80151b7a373410f80511aa6017c00b80f700022084398803f1b9e037c011803b22165e946e0942b00da370a01fc0511aa600fc03840018032373400a8dbd002e037c06d8023012e0264000800d1b8e374c0348dc304ca4da46e7807d00e21cc4881807f2856371203fc36b052d01f600b80df00a2354c15982a51b8901c600b80f700a2354c011803b020601ec97f850880d3006400a8dbd1b9a01446a982b500d237141b588ae80d35f1400cc0151b7a373410f801701ee036c0288d5300460d9c00c8dc500e2025c04c800b1b8e374c134807d1b9e4da46e180691baa4bfc08f8dc11b92065c03f40698046025c6e382690132374c00b80db26d2370c0058367002a36f410f80f700a2354c0348dc9260601fa036c01701c201b203fc16921e25a4203ec071001600041b380151b7a087c00b80f700a2354c03f8dc9023e046c6ea8dc108d6065c9a7807c80ff01c404a8dbf0132374c04b8dc700160d9c00a8dbd043e005c0288d53004600ec03f92ff1b82065c1ec816904821d7c0f587c9019d01fe04487df1bb209a400b80df26a21d2403f408980a2354c235801701c21fd46ec93510c5618943768ddb0d9e1e7c2d284b52bf101c61b380151b7a087c00b80f701be01446a9805f104244bc39887752256445c03c806900e237246e78103056a37646e193cd268601fe6e88613011d01e600a8dbd043e005c07b80511aa6017c011803b1baa4bfc08f8dc11b9245ec1ec926b1b7e5e148a04071802a36f410f80511aa6017c00b80f710421cc407080db01b2008c27f80691b9204846e5837b00c6370c036d7610b8e3742034c01700a2354c08d855a80330d9c00a8dbd1b9a087c00b80f701c201446a9805f00324fe448882b31b8637646e4811f1baa011601b8821225e4444398878300060044b2b807d053a373c23286132472374201bc017023e375400a8dbd01ee01446a980970016371c0b490b1212e373c39b96568033011400ac01700a2354c00a811b1b82068c0368dc500d2006401b8017002a046c6e080f700a2354c02f8dcb06ee373410a83211042025c0388dc68033005c00a811f1baa006426b84d92f2e3742038c06d1b8a01446a980710562370cbc3801480e301b46e2806906ce00dc3e18017002a046c6e080710726072c6e6821506420f22038c06d1b8a00dc881806906ce438c6e38819002e005400c854f01ee01446a993211b860964488913921de03441918dcd1bb61c642e48dd680db5d24034c0150032005c0288d5300da37142ca86eb00d101b600b80150236370400c806d1ba215a46eb8217023e375426c80511aa611bc01b80f700be01c403f844b152a2df4478807880ff2b045cf892f00f30a3c4104071802e005408d8dc1023e375400c806d1ba215a46eb80370a9e03dc0288d5300be184c2e08dd301960a4414a8a7680db00dc3ef8017002a046c6e0811f1baa00642a780f700a2354c011846509ae4ce449a843f1bb6374c30993a91b8e0c6c3f1821700e2165a034c0370fbe005c00a811f1baa00642a780df00a2354c2ca914f0c26370c9e391530aca095c6e890ef25f500de00c801700a2354c00a80371b8a165437587310236370408f8dd501ee036c06c802308de068c2af96571b86373c031c26325cd00de4048731002e005408d8dc1023e375400c854f01ee01446a98063056237646e18dcb08de068c7be96570b1e00dc6e785392162181c6e391bd0636374426b87e306da46aa031c017002a046c6e0811f1baa03dc0288d53004b11bc0d18080802b00640288d531b9200946e282b3002a37442b2856d0ad2375c03187310fea37640348dd509b211bc081847f1b9d01a600b80f701b603640288d53004604746e081a301025a4403d834f1b8600dc22690ca80c701446a9806908de018c6ea40698032) (q (ReplayFast.packedGroup 6 0x8a60ab836284470ef411e9156843b1bc41a39162842f1bc48b082b8840b101c6b941bf884a152a0d1c6c1209d065e2f1864d2b21058e36b86dd0db21b6c0b1802719aa2e5c6758921032e1c6c0df81a319d106fe2f1957b2b5a5754ad2856106c6183ca8693ba83471b64675819702c61b745cb86d70e36248436d8cd5004e068c0df85310a5e1584a868034837f546c972803503024e84a97857483471aec102899f156a30dc0d18b3b00a206fa107c35f25760a140c08034840b1b745cb81970db633540e5c38f255d065e55a81630dba2e5c61b83cd17d60ebc1dd86d919d61afc0cb8cef068e19e41ed8ced0f9e4a2c3dd82bf0739065e0e586dd172e30dc1e68beb075e0eec36c8ceb0d721b440cb9059068e33ba0e5c6dd172e30dc1e68beb075e0f541dd89210db233ac36d8cd5004e1afc29293a525ca546c2f58ced03962cecab582c111661f3a0e5c52500a200d40c0814b026e574c0f241a384ea1a241a085fb105a1f543c9915f03460af20e4c38f06bd06ee02c804f0375071e1c790d282cf112c9f441638db61b740b18cd5172e059c630870d0b1a161c15d92a51975059e3868166837f162c65d4197997653c42c5943b0575062e2dd8c9082f30a141b141678db6058c66a844b0dba2e5c36b9491133e162c2b785251975058e36c8cea823f175cae241059b0604142c58cb4821b521c660400d801a389c70982e71c3904166c18ce282071bb41c440e981d226aa080c231292903a6ad7899881b71b2c1c440d7abb619c2069c0ef054d033e6958d2d28e103360358062819735c46c040c78a4a5aea044c3b90d1612fa040c3b90d1602942dd87f280ff19e4aae407d882e153203dc1d507560c0c102407985b24e3c9174075876a53d2039c01d028e5612038c2d30ce901a60ae94ff06c5017e252867480a30a140ae8362808b08f41a28f3f1e8a1974799403f817a037c089851b05b900f652885b9198d00ee01a903526bd00de06d955f023a4da42664023aada331a00cc4c9099e044c05e40178d0a1a3c2f08d90802b041c06b400d801a3e741788f7a801b0bd41758f74800f0fa497b40058222562a001c09b016e58c2000c00506ce001c6e280151b7a000400b8003229e370cba99240800701440018001001a005a002c0510006000400b8005001b37240908319018d00160038dc5000200546de8017003237340028dc72ea6370c13181c8800b00646e680071b8a001400a8dbd00a2354c0018dc1032e005c07b802304d200346df9181007a370c012d10906c1006600b811f1baa001c6e28005002a36f40288d53000637040cb800101aa034407b83252c56376c03d87312ce63a22006d32b2aee0d62003c0151b7a01446a980031b82065c00b80f7000e370c8bc87330efa000418a8dc906a20b9413c400780020c546e4831b2f11001600080511aa600146e2831506360ac4bc58dc8800b000c6e0800101aa005c06c80511aa600ec0028dcd062e50fc6e48dd5055a01a2002c00101aa0012001c001002e046c6e483171b9a0c4c6e383191bb60c54bcd8dc48003005400b80f700a2354c000800700064bfc26c84db006e375c6ed8dc506fe083a003c05f1b9201446a982b3001a3712001c00100a2017c00b81210032374c6e080251ba200546de8d53000e371400187310eae440cbbd9089259e153c30988e510e1006600a8dbd00a2138426f8018800737040038dc5002a36f40288d53032e017c00b81211b92011400080251ba203dc03d803f2ef6000c6e784711ef2184c2a796a3212e21c2003c045002e037cba380151b7a01446a9819700be3724022801701ee037c01d96910e621ce43ca87af00e2371c8b980071b9901c60228001004a3744be0902e801b017c6e4800100a2354c006971080bf011400080151b7a005c06f80511aa600ec08f811b0f8a37546e08ddb09b200dc0cb8dd71b8a1c646e6836b036e25b2022c001004a374406980151b7a005c07b80e100a2354c1b380451b8a017c26d84d51bb6374c1fa8071023637040cb8dd90c525c1422c8dcf0a9e5eacb2b407180020d9c0228dc501a600546de801701ee01446a98dc905664c0c3c3405f802a36f400b80511aa6375497f811f1b8221b46e4404586ce00946e880d3002a36f400b80f700a2354c0068dc3006e375497f811f1b8237240cb96910e621d5c0b7854f2352376201bc0251ba201446a984d909b6375c6ed863d0b95009600a8dbd002e014426b84e509c6375497f80199bb601d46eb400d84c6005c06f82a71bb24f3431583531ba1001683380151b7a005c07b80df00a2354c15590dd1b860ad46e48dd9023e046c3188dd51b823744bdf9304800300146e280011b9644241b1400784b65e7a002c0511aa600ec0028dc304b2005c07b80df0002001c01b873122060a5c1b3800d0f2a00646e4979f1b8e0a6400a8dbd004a4b6c9fe82191b7d00360028dc304b2001c01b873122060a5c000801701ee01446a9805f020200344104037800a370c0288d53007a001c00a801701ee4c0c03d4005802a01446a993030009003604b8095001a371c6df827d052d001600c8dc9000e000400a8dbd002e01446a98025000a08841098dd71b824bfc01b87310e76440c3ff80451ba25cac38f4045802e00546de82131b824bfc1108dd7043236fc003800101c2) (ReplayFast.packedGroup 6 0x61a2e3c56708ea419422d826304e20a3403780672d0e453c152968321ba4fec2e3903d06220cdc0d990530fe63b8476c8ecd1d763ac475084db02121aac0328215012e45b23f9cfdd0fe61ffc2ab87e28fff089c7e647f3844e3fd23f1c3d9151630d45b782168acf06bc2b381b31e8d159e23a81af1eb241947b284d7009e098c03390a72d0644048ee8f4306ce036406f80f71c1e4d0c04986ed25ce048c095812d025e3a3c77985c30aae08647b58319227d045e3f18475022e1bb432085ed0bd61b348328263009e470c172845b05460d9c03387e7273a0d84853910123ba44243ef80d901c20c2c9ee8f81289e077c09183930966159c7a58f591d1e3d7c10f85570ed9159e3f98ed91d9a3aec7588ded09b6019404985668fe71fac9378e371c62388411347eb9cca39dc7388e61062e089a08bc04f23860b941b381171cf21f9c9ce83611ed647743ef8e3b24de3b823f3d39d23cd1f8e8f9847527011f7e0d683792d05045e1ae8fe88207045c9a6808702051f6e2a190828faf1b6465747d3a07e1b3a162c25d06360b122f9c5f305a219c23e8c7d10432084c10f8ee88fa31f44108821b1d0d1f4673e8e7a8f971f2c74882111d011f2e10c82131de91f26169830a8d7f1afc64f406b80d600d415382a50a6a55ea27ac4f52bb64f2429a85c28f8f2a8405289c48f8b19348f947c383be18c629a8136835311ecbc98631006606a406f82a68b23164493d92568f732df45cf8437171d1ebe8028fa30cba3ff2392c72521011eb65a68b2f0f57161c588406d80da022a3cfc067009a58b23cdc52d0ae51e5e26d946482773eb471b82eb1f99049e09381f302751d4620595e2827f025c10a977f075a1d44008813e8f2b0d84367854324291e2eaa98c6c8f1318648d089348f0f13346c984c88f0b02eca514427884e2d5433f8d188f071a0c437478185a209ba3bec2b50c951ddeb5d86cd25611dc69f3876f883219523b5c68126f51da60e287568ecf07141cf47638da61a04156475f873e4d74b55475d8da653da3abc3bd0f720e7a3aacb730d0e2db20fdc77103f5045608a85988e9300d42f993a68e8f1934a074745999e19f464244e989a213a4a3a473b877a455a39cc9c7068e297a39bc40718091cd63668181026d1cce5ec868718051cc6340868317ad1bbe08c91008a131bbc2844725abd63682284c57501b7036c19a85088e4707bc10880fb11011c7e08c975c8e3b04dc7bf47138db2539235fc5bb149d0e7e1de839e8d6f39544478e8e8d3b308c2dc8a128d33320c33c8c848d2f162c6404695953e1a04550466b997e19ec6614667a8c6311232fc7bb073d196e29685cf25d21b9c93085728cb3264c340899482a73114526823d134d05160a281530069156e108855a8ca31a14ac9464989c65f4a113c109044d18e60cc96ee8c5b1284b6846238cfe58a230dc4db0f3d106e017841a8c331374a01459189ae1642308c15d2b2d174618190c88b97013c8e145c98bd63b722e3c1a52d09171627492d08b83154c71e459780d624e20f4c22d03d1131e08984c68b2b00b498e458fa89a195a2b6c0672ca515ae37a86b68acf041c935441b803a3362174c6f305d102be057841a8ac7043c46f41018b4604022afc0592195156e07d930e8ab30864b4f451b85520a9c1b383112221145602b83ef098a10b2289c3a301ba037cb059373025a55da285c3330cd64a3a284c6cb0715140620c84c889f34554300433f867e1a5435744eb8b9e4cf4a5b9298892f0ef424b44df8dc610dc2ee82930c3d130689d839e897f1b841b7449b8896121a24cc2a104dd125e1ad90b8892b10342a2447f8dd2549c1e6947a88fb4c2437844718bc64ac2235c3b90d0a2162233c3b72c9d11661db885888af0ebc721445185263e52221c52729fe47e221ec6852ae110e63758574886b0e3cb34815106c10ff625286750ce61b3438685a687f317447bb42fd877202942dd904705f90f2634f926c878f1ba4afa43c58da61b5462e43c38bd617bc17143bf894a3e3c29a815f00b6014c9cc43ad812e451215cc2b91bbe37821cec5e30fa50e6e2ba812b24690e5e16c826e846b0e241c5833504690e560e283b3047a0ef40fd876f073d0e0e1a38fb286ff14a429590570586150c1b1437d838a0e7a1bdc27129c50db6980835e86d3173ca6e4359885200d21a9c6f706b621521a7c5cf0a5a4aa21a6c05f0d9a59ba1a5c4ed09990d260cf9688807f179402f82c32732099402a8303007d0cee315966c865b1064308432badee4e5c0c0844286470c8c4e683af13950c8e1da83b113e50bd61dc83b716090bc61dc83b315f1001e270800685cf36ac25c8da8858f379476042b98146377c74982f51d390ad69288450803f007c017815e855f055c0a38f7e855b1bdc9f6429f89d212b214ec05900aa082a14dc2c100fd0a662038804852f04bca49429586de20dc30e42918c1248bc2f394a2851f4b943e8427da53a55e213dc3b3254e07ea13cc12d03c509a602994c484c33d7425d8e0c817f014c05f425f8a6a14cc82b425b8cea0c3427a93ca84b300cc16d82e1066636c212bc25704b235fc1588f2c84b30ad41578d7c84af3cac6bd82b31e51091e017801d05150236027808c848b0b4c186424187fa12c2119c67b24e108c67cb8f83056236ea0bcc15702f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3640338389070a3dfc0968360870b013c880968301be4d0c37680dd01b2479c13180670d9e0d8409a90350f3e057c29985132a4a435a0f9c04f2202037c9a18119001207cc315831d8c7a12120f9c19f2d06013c88080df268647748f3800900ce1f148e182e506c207cc1048594843712f47684211820a26420f9d683009e440406f93430dda046407b80e101b2477485391e704c61e7c31285eb1d8a3b647588ded1d1e39fc7708ecd03e6010c10884db0632443a0f9c4b51bca12bc76084bd1bd1067eb41804f2202037c9a186ed01b2098c31b84450f3e0d82004c481001106560b082130fba08847784191842606640b4416d944e28cc2be8a28827706440b441279e7a3c1c2ad8e22822f15f455740a78dda098c32085ed086902468e081af06c101ae26b84db09aa4032031c2271f9101262ac955b1e2100965698a75068a2a42004d065004a002476c90650fbe3f8a004c0250012013c13180670276045caed83370c7650ac02491c3273a0b941c2830323ce440404f836125ce170c07b87df026a38fc73f8ded1d1e01040cf81268093045c19b942b04c6576c31a86130c7604ec0ca845b08ea0024012816d09ae013c033840f0832024404f938f2baa01ac03180491c7e3b4c7588e7f0eb6042c3f0873f014e37b4181804a814f01040f992fc812310742078263022e576c309813b032a116c23a8009004a05b426b83ef013a026c0488e3f1da63ac47508e7f1bda1d6c085804105d607cc05387e08123013c06c910100520cdca1582632bb6184c8a592ed0fbe05f42e185370b263e7c10d8f431f963ee4084831d0121086e08583131fc2024604d8091013a135c032875b0fc244ac3f6912f0c3212e4715821b1bf90fbe08b83372856098caed86350276065423a802502da019c9c7971d2bb618d430984d700ca116c7698eb11d42018c04c875b02160c4c73f912b225e3a3410d87191d75045e004804f04c6045c09d819508b611d4004802502da0fbc1b044398d5651621f7d3fb0c26098c152831121ba135c03291c10fbe3a3c7698ebb0132365c3ad41958012098c02783ef032a13d4b4382a527f603cc21c91c3251612bc262830a88730fbc21c44f58012098c0278117822e040a21cc419124e12ba0cac04f00ce098cb0484752bb60cdc31d863528564b8c29a84f528e610649f18385238504ee8a78009027505b676687df1fb902b626d9762804b002423a906508b6098c01280ad2d0e453c152968321ba4fec19b818f02da3d648e08fdc82db184c030843909ae06542ab843f2256159c72c8e6102da39922b3d55b1e9647047e944399cee3fd481185572ab60d2627297da815b00940049065015a1f9c7b240ad8012098c02780ad0207040c153416d821645fa056c45b0c2602b40b681958ec21fa421c416d86ce009400487e71caa04940ca855702d902b6012800908ea1f9c7ac4063813a4e3c09a92e2804b002423a906508b6084c03180ad06ce00949a886130ace21e43b091170fd21de42e3834903d607d471883030efd171e30984388acf39c426b88048323155cbed4025a0ca11d403180ad0012009409dd39d214d009609d934308b6419423a8063015a045c376861306ce08ec0b08009009e098c03385c70b9610643ff910101b24b9c09184f5004a042410987eb032221e484c85668fff0e3c0dc45c7a0ca11d403180ad00120e122b3c4391f4e3fbc80584d52dad10e626b80c8870b4e748ee830a822f002408b413ba0ca11d403180ad0012013c081c0df273a4402056c2632d0e453c15290dd06220cdc3ff8109042601841138fa71fde405c04b83d909b643d4a0f40638426002423a906504c639dc8088191024a155c0319687229e0a947d68fcd06220cdc04b8107222a13948114063a0ca116c23a90110aae002473b96b30ec21fa449a901b009e0d9c9ce90a72202477406f8e37268649bc37682e502764f8c74d400988ea41942b3806302c200240cc80ad2022155c08181b31fc5040e0968f25025e013c88091dd01be38dc9a181ef0872051c4a840ad801204b409180310052159c03182130b8e0d9c23a845b00ce05a488b8779015a3c74b44855b03d638c43bf906923b902b6091821306ce05a43b087e9021204b413184d7015a184c06440ada6a23c0c28d400980ce098c9b480630b8e0d9c2b3847520ca116c1c2800925ce03949a18613020602b4808901b09ba2012056c0ad23de018c2b38475044e3f72056c0e52686184c071809b013e02740279101031e018c2e383670ace11d4832845b01aa201480880ad05ca585a402c0c90fca425c31c40c98aae10fa056c0c91f4e38c48058f1d063a12e40f78fef233202b23b6c1ef1145040e033804f04c6171c1c2800925ce03949a1809f013a44048f793690ace018c109816106ce11d4832845b029a361c1c483bb2dbe172ca3e8103100a089c7cf83131f963c2c2ab81290ed9201604d95731c62402c25c88ba8207026c04f809d027638dc8758f248013171c027910123de019c13193690ace018c109847520ca1bb41c0810326a20a9caed80e501de0c449c791c305ca0e940a692d51fc61ffc11390171f4e402c0048f1c8fff1ffc7e3438584c6019c06c80df100a4b9a031c5c700ce2024043812b070a0364031480986ba3ada402c6ed26851fce0d2812b223a) (q (ReplayFast.packedGroup 6 0x25c04a8f00839b098c0488161033e07bc9fd95ed008e06ccb1f81af1b3206a4153850901b603cc07780e506ce4d443468483031e002422d86e90e361e7c2ec83ff0b26168c24081610fa23ec47868095025244143ac8761222e1d943f481cd002a3e941cc8fec802b01842728557243200547a84481abda05843e8935100c2136c24085c1012a04a4882851b0ec204243f48f3d1b0a3cea2e0cf07044e3b9a240c797012e025477d43379f8a089c7a041ef833e02440b08263090207bc19b45918fd217020f7c19f01220584131800908720a8c376804f008e05340a181b3010a06bc03383cd07aa159c0f0859101363f847878fd91e8e38a426781ef0976228a2e1c5bb11f116467bf803501ea11148214337809e067c02382630286019c15280e5066e3dfcad380348ab73d0c71381ef1e15067e023835d2d06013c88080df26861bb406c809102c2098c033819f03521894024855a833f013c88081190012067c2424103815a1ff40814559879a513a163c0611f8638bc8038f570632138410992688207136c18c86ab0d3501266d08104808f098c02393fb009e040a023c36104c600242ac804709fe44240488161009e019c02480090ab20b1c02384ff0909144e01284ef86820d1c5af44798da61b5466542c7809e02440b083612212098c21c910101c2037406c86ed00ce597422585c282e3025c04980991c3504fe27a82c682470d1c1a289b680df40d42a54049854a436c07280f3066e13542e38484808f098c1b080090ab205c41c78067009211e402782a501ca144c048816109aa0cdc18880f322125a1c86d914f010a063c8e0845b04e20a340378517096a51f48e182e525160c2c2e286e50e3619042ec8f7f0b26048c023813f0b2202643c484ef09c21d047ac45919ebe1f8c7f9413f827e1e247e5413f9f923eec72e8f9b1f8214fc32e8cb6808f011c2ab8fc6808f01842ab8e711ff23e9c7f78f59202e402c29f8047020e138432e813e84570f9c032404980ce013c131800902e215641b0838f054a0394048816109aa03cc86d914f031e44248e08271051a01bc242863f0c6e08ac27a85d90092155480f41718b22013c880811901b25a0c1b3836104c600242ac91c10c26024422d80670a9e112c08285e31efe470c7b28123042605c43b087e90c3239ac9db8e6e8c330b94027910102325a0c1b391dd24de38da2c8c04f2202046406c826300121564b4186ed00ce121431b855b8d9e40d4074455986c24424027826300ce18bc312862b0ab24e7488080d901ba038427a8385020b567cb5c40e9820a03a22acc36104c6013c31586250c5e4424048816100ce0a9486d80e501e613542ad44ef9eb61f8c7f8406380c63d12024c0490eb21d4c277812528023ef47a887e31fd513be72f8e630fc6394a024c0490ab2391a163c2c721ad0d662ab94590aaa3f1480786ab202907ce2ab8590812307cc1ac81f304c60244240d3fb2bda085e37491748123024413181f30012085c27784390c32453c15283112d0e1204309845b1d1e18ec7588ee1020e3b147668ea107ce025c032463b842a3aea032c06509ca44b230cc1f304c613bc21c8067009e0a9407284d501e603bc24085c78c7e170e31b855b89ea0e12277c48104c6002410b81f3009e019c88490dd06c250ec0d784ef08f21114b34809d01360284265821b1bda3a3c3b68e7e89df1f1405391c3013a027c04d80a1279e0b947708ded1d1e3b4c75087231cfd1206004821703e602140278067066e50ac1c78361035e4e0431d91750c7a121419b91c3247a1214277848107aa03d2240c2e5013a027c04d80a11cfe3b147588ded1d9a3b4c75087190fba019426e831324d110e63769174842f085c9fd86e90872098c10b95ed27f645d40f94439842e4fec0f983ef834a4e7210bc48107de098c027864d03e60e3c9ce8155238618ac2418271051a01bc033855b01360c14181843509aa4a2c18e843919be343c10b8ac28873170c74f8eb90cba10e476845c39d3a3acc32e8eaa8ab7098c0f9848100ce156c2b3c0a1063a10d22adc48107de013c32681f3071e18bc1c482a3238618ac93683cd235a14d6a27830a81ff14d407f81091bb914d63a185050ff21fec895877b0876049c75f8de701fa3b22240c62b21ba18bc24085bd0e351206033804f04c600240f982a501ca1204289d0352ccd1206033804f04c60fbc15280e509aa03cc077914f0c5618943178483090213d636784758a6a11d226ad0530a5e520a240c5d91dae3abc21c8ede88eb14cc01a43ef83e60d660d287df06c108465d98c55077a302a0f9c1f32d061f7c027910101be4d0c06c826300ce0d8409583590fe507ce108804f2202037c9a1811901b20024131806703e608ac242431d87f64b92115c445045600d20f9c211009e440406f93430232002418e81f2842f1b6c10b41f380ce013c88080d901be4d0cb4181f306ba084488486ed0232038406e800904c60fba214c6cd0e390fbe2428445089600d431883858bb21c6a108d68303e64424027910101be4d0c08c80e101b24774853800904c6019c32686250c56470c1ae82110dda1b3c18593dd24da0fec01a863109a257e2108c6ed04220b1e09a86ce842300d421492e50a520fec265821104373794163821b1bd107ce0f99683009e440406f93430dda) (ReplayFast.packedGroup 6 0x4d0c312826300da1bb4309808d031e046407080d920e2019c0048015008e3a8c1898eb2808f013c003826300da0fbc0464015800e41c4192831f06323a749768f988013035406883670aae05bc3b087e9088210fc1f283eb08c613d4259901d063e3eaa003c04f00ce116c0488047033e063c0f781a9000e0c4406880d5268650ac309864d0c560d9c8e1800901360c14181906907ca004c2ab97dd0875004e0098fc9063e3e6a009c31306323ea2004c067009e098c023819f036607bc0d4800706224d0ca15862f0c4a18ac326814d0122018c22d818f010a120c00991c305ca0d9c30980d501a206bc004801500ca04a4882813b0eb23fec719873f24ad019678f8f1703e637fa00ac0d501a20c7c18c806500d6155c00a406b9e0e185477e40658252441409d8759222e1cfc3bc81270c2a386492b8fa080c7164c3674015869205ba009c3670c26035406882630d9e164c031831f0632005430a8fc300263c22031cf270026404a00aceff1f4a004e094813a800f5a04003400f84421574bee8648800f00540cf804704c6013c0f7800f2bda19340a6814302aa470c31586250366184c86e83670702120c0d780130b7a06a404881610ae208840c7800908b6019c36782370b26018c83483e500ca44dc25a835902de1d643b087ed0fd2192404b9007020e3fdc0038fa480cb098c0aa862b0c4a184c1b385bd02c215c4110818f08b605c4062806b012e0324032850328b10316804864d23860b943098221031e018422d810709020b1c094855d02d5018e01685ab0a6d00560238263009e07bc00795ed0c9a470c315862521ba0e0419a80130b7a06a4241819f010a019c2e88615046e05a427e9550801f067c0488161001e4d4421c9686801f07bc00985bd001e18bc315871a801f067c0f781a90122004c1108483008e06cc0c781af0012116c1318d9927f60a9caed836701de018c00a84d9012e1574007816f021604243b085911e75025e04b810b0a35025e26c822100c2025478f85c11dfa1aac04b9794802b063c7f28fb11fb6139c110855d001e05bc0628761222e1fa400a4013833e0244131801327f657b407d4063829a018a007d6a7001e1c9a07dc161042d018e1d292d4802707bc023819f0366013c13180670c5e18940a1814d0d9e004c04e859309ea5a1c86e83a503cd004e09f84b500c61a34027845b0012024402381af033e063c0f784830352184c317862504c619340a6913701f6136c115821304c204248e1801306ce5a1c8a783ab02d1004e0308095054a1d3c88887e9002610ec78c84b91bed0a9604980991bf1025604a912284c3011c13181ef0c4a18bc11b422b8456382c11bc0a10d9e0fec3cf422b897212dc70340fb896a03ec7a88f630d9e0a9413040fb842603ec717968d1c6a155c0b586cf0252497c6fd40fb8426024c07d822b1fee139411b422b812612d425d822b201e401c19bc6cf054b167c27995f880c704fc25a81ef0352120c0cf818f008e06bc048800908b6018c31786250c56053489b82a52042404c7b390031c721b3c2ab821307ce03ec25d8727203a134c2cf95f8854b065411381cd9ff612f471941959eaa12f4708406383de06a42418047033e06cc0d7809102c200241318d9927f64d4415395ed2bb6039407780db00c63f9209fc1ef0352120c023819f036606bc048800904c6019c09f9681039a065408395db1fc9041e0c7845b04c618ac8098f671f9e400c2b385570426041c1f3901d09ba1c9a0e6c1ef008e067c0d9809102c2013c131806706760a949fd80e501de03cc317862509aa13d42ec8fe6832b04fcb4081ef0352011c0cf81b3035e02440b08009009e098c033806b26a20a9caf695db01ca03bc06d806380c60d9c0d9818f032a073409683370b463da41139014866f0e9486b41cd821605843e881cd066e135c7ef433780c244448978129222e3c7c31c8ef4839b025c04a8f04832b06cc0b0963f07fe1ba43cf406b86ce063c0b0845b04c6184c31786250c56053436785670b2601ac3e580630216065480682271ec1065604c80610e9e44443f481292d1e3c7a0b4c66f0a6904fe0f781a9008e067c0d981af012200240278067039a18bc31281690a125a040b0845b04c6032415290dd01ca03bc07983a509aa13d42ec813f0732065419b40c989b60534309818f06ce1b3c2b385930796032410c8f191e260fa42ac4593813a411427a82788ab3136c2e08efd1e323c4c355810b2dcd086626d8061012a086409487972222146e0848f3c8a13098c0f7819f0c4a1a34048816100ce5a1c21c85670cde15621e5c7e52256425c3fc91050c3617020b4c04704c6013c0f781cd0c9a067c0a6814323860b94312862f0c261a340d48483010a063c0d7809102c2002422d806702d2027c30a96870ba21e7c1b384390ace19bc1f2932b289e0f2c2cb84d3058e10ec3f29097220a18e477742c7858e3fda240cf151e1237ec9348f2082d3184c3468263251605a404e84f51d2a078a0b4c4810a1208640b445099dfe3c6c78a855709ca1b3c21f97430fc21424790416980c20254094851b1f4a3fdc7ab86cf2e86401c27080070fde1fc488b874f02d2041c1b3914f1f85146e272855702d514263f6800682d75f6c0b54481a01e3ffc79181950aae4edc09488ee866f01843cb83368733))) (q (ReplayFast.packedGroup 6 0x40c415f8e4b133631da121c5b10a4205ac2ee8b7d06b61b8482a8237875e572a115d41b04ea0d04008c0111059005624980148443545c42c421f8d3e17ac437880f250e12443374219805e247a10bc5770791084e1d98e4283eb0ec41d78afa83e72bac5da83b502d601945e541ef8db2390a0e6c2d9074906e6061938b00aa0b0a0b7c1770f85017e95494330d9a129402f91d50b5505ae0b586f302de520463d41a98caa182a0cfc655258d05be0b5816f0b1215ec29686e70b9e4ba41b4933d0b4e0fd427884530d3e266c96d871a8337009c23a93f7006905ae0b792c302aa05ac3c54195804e40620b5c15502de05ac034802725d207742e794bf25321b9c9b7852722b64efc9cd8035239a4d24a924191804e173ca5f92990dce4dbc2938545267a016c7c092ce82e31a7c47d416f8dea31820b5c6f7178d05a62e7857282c30b3c05d816107e20fec2674161804e58c401a83a32c6904feb19820c82770f8c11e8a1e825710442a24129804e055c6ce41278236514208ac12b030d042eaee8186820f0b9c6ad41038faa57c207fcd5503360ae207ec68f0ca103ee34494e281ef193c6c740d58cf24152068c6d90cf21a3c23e40c98dea5942062c40125a502b605d830e815334d48e340a78d0e177444a4097875e0e7a04ac6871c85024e0ad8360812313fc983408fa19a0e92045c5b5055901b60aa92c280d7016caca40678e1e4a4a032c6d328d9018e1d883b313c101260248db9117e4042030c66f0cea0cccb4e40499122380c6d940478bd2098c3054043877a0dbc9ad94d880832cdc2be8b2e802b4e7c009d2cd0cc100463d48622801f1eac5a640099a2251fc6624007809e098c003808b00da023406f934300121bb406c806724a210d2005d22f21990026003804f0116002406f93430c6a098c03686ed01b2019c08286cf206a15ea004c263009e001c036808b01be4d0c3768613011a046407b80d920e204549d88067014e18940048041008e002c00784630022005400981031d4d004e231808f002644ac6f187f9015900566f780131d8d004626b8463044e155c21f912b0ff214140ca80ad0a0a3cec25e8e04801f03640248613031e0d9c07080dd002a3a2c7a8845f001e00447b1401581b201240c7836701ee038406e8011002a154c2718c5f122e117c88c8ec2802b3b5c8108e350aae1394049911880231764969857a8017013c003808b0232002c80981151eae41c47e1806701be4d0c04680d904c601b405380471d960124312818f06ce03dc07080dd0022139c270900f200e00547f685d907b2168c8ae81291e350046033804f000e022c06f9343011a0364131806d014e011c08c800b1d9604547ab8213276238bc049806100121894376818f06ce03dc4109111012a1dd40928f1b048639bc0f581b300c5002e033804f000e022c06f9343011a0364131806d014e011c9d890710dda1894020800906ce046407b81150022379c7048e331c4638b403082132d1a11a405687f90fea445c410800b03210046008804f000e098c036808d273a001c04681a503663ad2008c093009e001c131806d011a41c404580df26861bb403380d9014e18940208009031e0d9c07b811500c205840088f5b1e7a3d3426d86ab08d212f40218507231208643fb821f1dda1cfc7a480a922121b3c0f585930371004602780072762098c036808d0116037c9a186ed00ce03640538625008200240c7836701ee01ac0088e7303663f7a008c0072762013c04580f704c601b41b3808d031e002483880df26861bb403380d9014e1894020806b04260584030809309b6444404a88210e9a004439e87750fea1e74b4481eb00ca399c72e846901590196027800704c601b4046808b01be4d0c376806701b2029c31280410366024403282e524ae3f5a048c007011a06cc027808b01be4d0c03380d904c601b405386250dda063c8388115276210e403180151dfa049c78c82eb12b101ae1098093024a095488884db03990106303939d06ba1e52009c08f00261f842fb873f23860b9492b4013897a010c22e83e7011e1f642044009800e41c40048013009e022c06f934300ce023406c826300da029c3128065276201ac1318161014e18942b38041087101ae004804f000e0234131806d20e24e740d28ecf06323aa200ac263009e001c036808b01be4d0c3768115011a4bb488482370371002602780070116037c9a18067011a0364131806d014e189400a85cb00ca249c0044065809e001c045808d04c601b41c785cb01be4d0c37683611d3608dc955401580ce013c003808b01be4d0c04680d904c601b4309801501aa03440c783670aae05bc3b087e908820f9421a4041879a05a200ac06506320c94033804f000e022c06f9343011a0364131806d014e005417280d50c4a1bb4309818f023241c408a93b100823a9475691090d9e118c0dc879f046e0f941f8816904360e8c07f404186320c940688007011a063c838811527624bb40d28e211e72396c02081f5242d0196003907100ca3acc3ef8fb480cb0b9406a831700ca4bb43ef8fd480cb013c003808b01be4d0c033808d01b2098c03680a70c4a1bb408c80f7022a4ec476d8def1d7a118c88486cf03721e7c11b83f11daa086c3a180fd1d8d005602780070116037c9a1928b0013013c003808b01be) (q (ReplayFast.packedGroup 6 0x4b40f3459399c216144d44591a4a2122a17ec68b05f9159e0a580348abf1a0c06445598ab20e9a2aed527079a1566b08838c8aaf0f34a0e453583ae18c228dc475051d145692896388a27519c2604509abbe57d2283c5b9149114169ce838f0a070e241af44fb876e393a27bc52f0975139e096815e897b0da409543498946006218fc179255a07541a4413f895619ba02bc057017604fa18bc207276207a40db428d863e49b20b5c2c102d506469a482e0819f02940674149838a148c0a4416b8926148c0e287bf0b39058e1c790ba829320549b8413b904620e4a7c400f981a31ac09d800f2176195c0aa836304e20e3c9618149032231940b585b50a9a318c0b18401262d05ae1db827102d648248474191944a28844f389bd0d021b741a394e3209e087423e8a230bb60a3434686e50c8504ee6358149001e04ec50f83170b6a318496181910f150c5e0a4800f18ca1a0450f86d302d611643c588270a4a52a42ed878b0a4a4fac2008544827704ec60642e78a4a12ea09dcc6d18ca052418b813b001e287c25e82e718d61b4c0b5868108b2390c41386bb27d61004b6e44bd862e31ac25e85b500da318225ec68102d6390c36d8c5e827731ac0a483170f16319450f813b05cf16d432d8c6082771a04369816b10821f3c4c582e7027512de37284c10d9d10b62a583630a5614a4142827f00690c5e4fa831717690ce606f907283e71b9434f871a82b3175407a413fa586151c295806a820f041c6b084b7097a357a035c13f0415015e96185470a9a14ac294842d00d6015c09f414998d605246328c6d001e053c1b18271287642fc5bd9209262d00ee05d820b03aa4d640bc836304fe00ea0a4c00f03e60ce413b937902b21e2c373852525664a7c0a481950d9d056613b800f0f161b9c29292b309ce15140a4815907e6135a273c78b0a4a4acc2a28159231a0e6a19cc1f3001e4de40ad8179252e24a413f86e9079a10ec1f9802684ab1b4c12a41f3801e4de40f9406b80d610b20f9c00f02b607cc28186cb0d9a149c29285a1252e56cc103820b053a09c4a1d823b20fe17441b4854d09f613dc13f8263080219c43258b5109ce180441687d50672305463e88bd1635139e5e484e718e1140e862800e89fb1d2c872871a89eb1a7c3a544f181765742273cc73181e2dfc4688b1289cb0b0439741f58d521c6a0f9c00f02b607cc0fa86e928760d8c2a385250a561534066838d066b5844b3e41f5801e056c0fa86cb0a8d07d600781f312525b6c0ad871b0d1a195c0fa86cd0a4e14ac29492972ba209c42e88055006a09fc13195310a9a100428a867516a20cd4300882d0f520ce45e88c150a262c6c3118c7a8673538c633433598ea31cc6078b1318de1b641a2847c83eb003c85e892883e7003c0f9815b09ca50ec27841f3801e056c27283bb07ae03cc19c8335066213d4b6d870b218a1b3429585292c6e139c3389297040e0a74138823b006a153413f840116a207cc0fa8601105a1f541ee8c13182a2dbc98b41f598ea303c8ab8b7e83e71c0c0fa8bc903e62f3a27ac00f02b61394278d1d12c6e151a274c10b0719139e366877c89cb08bcaac44e3803e0d8a270c1e304f2091c1b1406fa4a24cf2013c02700dd137601384f488eb009c23a4429804e10a2082c02702091366013856689ab009c26a44d7804e1d22269c0270abd0516013814486ff009c1bf4079804e01e212fc02704bd09f6013827c841f009c1074297804e0a5a260c0271efd12ee013915a855f009c157432b804e0caa147c027051d000e01380028973009c97344b3804e4da203bc02700ed00ee013803a8903009cb65445d804e4a72220c02728d510fe01396688877009cb184439804e58ba21ac027291d1026013960887f7009cad643f5804e3db21f7c0272be50fae01395d287d3009c81943e7804e4a821ecc0271f010f2e013938e878b009c2ca439f804e4bc21ccc02726210e2601390688703009c82b436f804e416a07ac02701e900d6013803486d3009c81a4359804e40f2182c8310c39087e41d8830801f003c62d41cb8be25692033d5272c220e22007d5cb18da51fc632800f060a15ec10f816b0d02019c00783b7143d019e72585892ace0f340e5400f8af6087c951800f0b623182007d5cb18da319410f835926aa15ec0b5858928fe1a040078e4b2876559a007d2a30dce0ed400781790176019c90a84e9099d0d666328c6d28fe56dc2c4943b029a2df41b186dd04e24c5a1a4c1952525019e05d817905a658741d2819500cd0c7e844864a863352dc99e4317875e0ecc50443138c6615e2188c1c125d10c162dc8a1e85d70b0421e42c78bba1b7c8dd421f98da087c5e395cb0af60b1c1d792e906b61b741de81c10f790b9e1a38a94858f15ec2c483692acd0ae60599620854b02ecace820b092254aa130c5eb2c8d09561de930a80230044a084243838a130210fcc5b18c2087c636423781760c3210fc21f2b9503ae395868101d61aba10fd47f178e087c6328237075e16c4634858911f20e3c1794237875e16c40b586811c962df2110c2c1108d087e6308c65043e1a0463e868128fd087e1e28c65178e08dc1218221078a16c40b5858918ce50ec10f81c5143d08865e3824318da16c40b5822084870ebc60642378b6205ac12182370e0a1f04ab395cb02d6) (ReplayFast.packedGroup 6 0x1647db49cbabe22d6c1ed49c98bc6243a4dec23d149d0f061e090f693770d0c7d949b78dd6113491a49a9850656e2093c0ad024e08da24ac64d092926961d783b514c1264e86e968707491026a0284092b99201e40380d0931742dca5446498c92057a4bfc67f0cf22c3243fc87f1c8525664218959108905662eb815892ef19fc33e8ada92e309c4200891492b31a3c0754949876e0ed44e84941876e0ebc4f14939876e0ed44e44743a72a014413e4281a6c6105414087428ebf2924a538c408cc3178c330431f9b0e0c7a01dc15b0075167e364859e8b831bac2e046b9875e1d7a021c6d90085068e35c81a28faf19e43eb43e78f3e0f9a49ac64d2af9059e32681668fd74de43f547db87e21f6a20dc03108351e7e2f3879e88f31b4423c492f8a524d7a481c6f31205096e12d867084f71bdc13d42958dc20a5201bc0b3006d0a66343829884470ebc11140898b7602221fdc6cd07f501e604f807884671bcc11941a38df2068a1d4c3a923f90dfeb64837e84fb4d8c13e4481875212021fac3f506bd245611b95552b39199e0a9867b1492529c333461da4ca187448a491992320edc1d789489223244448f8585125b252c1dc8960924327941dc8ad685eb0bd4509491f96020ee4507491d96c20ecc4f2491992960ecc4b8491794260ecc5de4915a4ca2ee245fc58d117d24461da83b7128e16144e9490b95fe0ee450648fb91f6282c1dc8afc91f70ed41db89ce91e323c458583b9143123c61da83b713b923be1db83af140502461b18d870dfe210ca7887c30dba02440af80312d6a1c4424048ed8172016ca5140918172016c18784d1067a0242472c3ff0d96191a31dd4ad273e543a257c635095e03c496a863a91bf0fcc218c05b086118c6372863091ab014448e48cd8dd6112c292923488571b3c1f98543085522fe2c0897e8c63130431848b7a2d214b425d48b584e20d749c28600916753cc66148b19c962e72457d4eb17150e661e883cf07312256aa18e42882f100420b88950ff6540436e904d114729342dd8c9c912b1b4442c8e43104e1aec36d86dd0bf22e42443d2d311ee1514443854c8737112c375852507364ae2448c4170f6e01f4b2288878a52159a377c48b0dde1212152c4010549220e1b490bc90ef21dc50083b7177d22061a9886090ff09dc31f487d949e0edc623487994920edc6204877875e0ecc50a48738dca13723a0c5b70e8118be3178aa690e3052c436c52907011fb6290937e8a97152c14487ec86b300cc1fb835890d716d45cc485d87760be6ad482f8832f0a240cb4855a4be1b3a410c8211715214e686867d193d05b6515816d0b7616d463f4845998216e452546238c4628e42db8a2e8c4716e42dd8c8282db28ac311816c908733142dc8a4e892b112c14085e32972059a20fc41f00b215320a2c547092a05120e8c3a7074a07448da80f4906f1b7436c8ba6904315f45c741dd83ba16b240fc28502a20d8a281c50306c105ee225817b1ee215c22e2c5c5076a0ebc57a41ed9c8207b46ab8ee28f7f1bdc3798a828c7f1efc31f47618ec2330240ed4d5197d1fc636c87f08fbf25b42c58b8a8c8319043ef8a149037206c4ed83b5142d206e1db83b916112066b7e89a2902f0ec45de48158dd6112c292839b2565203620d838090132e0c2db8b8a900b00c429792348fff04a41b047fd8ffa0ed41d78ad48ffb2d841d88ad68ff727b42dd8b828f871f0c5c547f9aa062a723fbc35f06c2091cb8047f597ce16144ba41678dd6059a283c507197d1fc636d86dd17251fbe2d98cea8d571aac18447ed85060da23f5c15b2c4e4a5c2a3852b07011fa62da8cf48fcf1f9c51885b314891f9e2dd85b519291f9660f85bb14351f8e1b1835f02aa0e423f0c5bb0b6a2e020b9c1db02e51f7e1dc8b068fbb1f741d783b515ed1f7658683b117851f6629883808fa31f4463c867f16311f4633c8685162d1f2e2dc89c28f8b0ee41db8a6282d70d6c0b547c38b7227b23dfc3af076a2bca3ded67b009608323d5cb2f0b622cea3cfc4130c111e761ea97408f2f0c341848111017d1e56493920f0f131a84256474ba6a21d2a2acc6e9079a54949a885588e8b570c0af46998d321a0c3a2477f80aa0164106477d886a08323bdc9bb14fa07145464779810a06da3bac4230c111db61b485448ecb1a143418b248ec315f466e4141828214d23adcc1f0d162c323acd58719891d4e555857d15611d3e09690ac8e9b060434d474b854e0ca4184474981be03cc28b4117822e2a9a3a1c56725811d062be8c8881af4d4406b473f883a54da39ec18107191c9e247927d036d1c8e618857d18451c76a598a368ddb292c11e89a48d575334185469b8702179c1f746618bce1c92328c3292d41094607080f104a1192685b95c28c830ed41db89d88c7f2c1c1d88bbe8b8b2c241d88bc086470c8c2e283b307722ba231ec03300420a2a31dcf9309e618d21fcc52d07f118e649886728c6b149c7c7463186d21b3a11cc183047118be2db8a9c8c4716cc51a461d876e27ea30dc5270d9d18661b492e28c2b0edcb6a4613888a14dca9745cb876a2bc21e2c0210789159e0ae8566884b14a41b48145084a15322e3c5ef0d9a17b40a285468b8b0edc19145c18d9a158432045bd8b622faa2d1c1290419167e36686370af1165e8e185088b2b)))) (q (q (ReplayFast.packedGroup 6 0x3262389ccbf17be50442a5c3bd2992185a275c9e70cd60ebc38086dd0de2218441d8811104a01d40a681dd0e26152c2758c988a97053485f95ff12562fdc40f92a306c633a42a5827f0926070421c83ab006213dc15f94391a011c4e03a90bf12da32fa335c075029a4b0462085df0cf61b744ee44338de61bc461188612bb210ca2dbc6f30cfa16dc72544338da221042db8c1a881b10cc225866b184d077603a871303ba103217cc6f30cf6413429e8e4283bb1b7437888690faa219c41a88610f761e8c37981dd0ec2108c02083b50cfe50a408b8e4b2be20d048af83bb117e1c74b6981f705f122fe13b86150ea315f45f3442382aa108a0eec8bf103a263436e88bf103a177c33d904f04e2413420088d90af61bc443487d510c220ec3dd86f3122a202c38e83b709f6392c5ef94f1103e0d8c4158143057e0b2c167928908ea00d424881dd07d21d4245fc6dd02aa01f42a69509117d1d061db83b5129215f44e9440d930a1b7438986f110c21eec379840d00822c9c1da94291c961d0430a94ce881b1034389807502aa1fac4a58946931b010498c8116930b01d420686dd0de2219c41a876192f60a1c2bd87472076045ca9d876092f70554960440d8dba1c4c378886100ea2614206897b299e41340aa9208930b1b7438986f110c21bcc206897b0cf6177c8278e4304e20edc3f1871c92f71b4452483b72daa3262206c6dd00ea10344b6c67b13c5103636e88bf081a20724b1c4a1070125860e2809684df0a1c9b1881f06c6050c13e845d082600d41678309061a09bc088967e92b709c4405495381fa54ec53648738bc621ca4a8c269091d253e21486e508921a94325454b997e3264ac18ce888471ddc48384230a9525361b4854691ef4dbc47b494b82aa4b0443fc3b70c770ed44eb405782aa01f401d8056881b4de40aa86f110c22094379806d2a6e42f494b8401081a0174295904d0c7600d440a887e928f4b0c4a592b7128d252e36e86f110c62184368867d2daa0324521494798b21604644492d81be4f721e0c10907811fa63f48a54917f336c2c0800e90ff243443f48b19856309ca9d8a8890e320941799410902f59e4243481584fe0d8a3efc6f30bbe43b2389d02d0e461c4c03a8155256d1c4e36e80750b161c8a335c2930e25162e3788861104a055462084eba2aa50421f3c2cf07370eac9a58278825f1e7c1c083e68123205c582407580ea2e8403a89a700ea162c661812f0122163403a839b149a31a41db921b193a13ac2dd957f1c962c9c34387431a050e6e03a8c44825f162c03a8929198502462c28cdf00eb01d44b680750fbe04bc2c6807501222dc433580c70de627b45be87fb17060edc20e867d0736390c34bc6d9173d02462c6858500ea0242335c585171d04be49480750fbd02465ce8b8f16fa19ec40a9533285e2e7a03ac6f30dba024403a812f10e21a5c33595ef0cfe390c4cc85b912a921c6097807501221a5c36e86f110c21eecb7d8277285225d234bc983025f01d40488697025e1b7437888690faa162c5978a37047a457c5534697825e024403a858b13a2185613b8bde825f162c611807581221b7437986d100ea185445888bf0cd61bc44308863025e031c4388e4b09d61a5a438c67f0cfa258a097c6dd0de2218433586d1025e2534b6a8951120e1ddcb5d842310e21532097c6dd0de22184431866b0de61b4420e92d312ca19fc7258545256e04bc2948697120e230e1c08776917f22c430a807501221b743798961129624b433f88bf018e45444be48bf917e25ec20e92d311862602458c7eb0c2b01d436e86f110c2209430a85250a8a10049cf89a28cd70edc1da89468c2b01d430a89290dba19aa34bc6972daa16d44c7469792a603244a7461580ea02444b089852632256a03ac0910b0a163403a869713a21b7437888610da2185406388ff16222f1c62c83b504ee5b5450f46158de62cdcaa98be7076a19fc20e82771c864b4c20bca3d0b6a335203ac9290dba1a5c37888610b1a16140488075001e1bcc90d890d0c2a1904a8088b080eb1bcc59b955305de28f4488867f00ea16d420b92d319a91a5e2c6858501221b7436886f110c23034618921b218e306c17a96d5142502461118090802b101c00a40918d2e02444f286f312aa206433d8983076e392c2dc89988d2f1a5c448c2870fc51a5e04889e50dba260c33585252a16268a335c6f305de19ec826840125a625541db8e430b6a267a30ac6dd13e902462c589e50c2a308c0488223850e56ea048c58b146e0edc36e86f110c21b44b6a869704462f7c37988190cd6177c8278e4b04e2024230ac58d0b0a279436e86d113e62744378886111220a1c3bb874318b2185450f4891801e1b74379898d1122486c9138e4b2a0227d6a84953291231bc443487d510c21b445f38a3d19b65b5433d85df209e32241388891059e20aa4c6c701131a21e24f9c58d0b0a1b746188c0d0e8627cc6204743850e10743a149f3a436306c33e898d8bbe413c4c4c2710fc525464c68581131125364a88581129927964f286dd0de2218441d892913ce206433d85df209a413c2008271122a2644203899893cb1b744f289e7850e56e24f2c9290b16206433589e38bbe277682789db84e256e24ecc58b1845274636e86f110be1ec41d7835b077a0dc40cc9156939b) (q (ReplayFast.packedGroup 6 0x10640e186f110c221a43dd87d5101610345f041c392f60f0461440ab873a0a9417281dd00ea063c17584f911de14e452686dd0de2217c3d888610f76330c5fd835b077a025c818861706e2430c0e182c50f3215f4055453982aa5b6c03e949d001d13e617581dd054a01d427c8a4d0a7216e46614539876e1b74378886310c2340c66185390d02343229cc6d110b24d5cabf827106c60d7c2de94b089f301d440f8d8702aa1f8c13f894c881b161c5e6439d80ea077417582a5081a0e7452686dd0de221843dd88690faa0a1c4058bfb076e0a1c9b186f110d21f5440f83631056050c167827d079652021ced22b05d6077415286dd0de2218403a840d073a0edc3118e4b0dea13e46528c8319264d5c138836306be16f42be8c8a89f30bac0ee82a50dba1bc44308075081a0e741db86231c961b0436882ad104a13e45f08205180113e60ee8075054a0bac20686dd0de221841ce83b70c46392c29c882509f20d8c13881a31a0513e603a8d8709f21b9c2de806f0a0516f60d381688a731bd467641698a5a1b9c0b444f98d82330c102881c873b188c4128a2f14a628e434384070c020e74138813906c51036526897b245632741db81550dba1bc443088630da216ec06492c319e60d8c13893568783161c608439d904a20042fc86c50a810be62009666854b077436e807505d61bc443087bb029a0e7405d820b0382025c15292c11a1a1a0468142a5a582015c66182a5257e2fea152d2c110c2204441288b319da148415282f8873b279c0ee8c9d00ea0e7485f81dd0dba1bc4430814d104a340c6618687080e0be21cec39d03ba52c21cec1dd00ea0e744bd8cc2873b07746618075029e4de4216840124561b743788861104a077417cc4f91a050bae62281dd8b7a01d40ee840d05f214e417580c70dba1bc443487d510c21bcc0c7839d0b9619e427d812308fa4c1c34886930c760f8c1ed88a5114e0f022e5c6dd0de654d4389439d8dba1bc4433872b106a1bcc4a492030e26392c4a994f1108a14b41ce45bd881a077417c80c70a721b7417586f110c21eec37982771ab256e42e5866b0cf2024472585bd24c64ba40eb89628cd709dc33542f980ea0774175853905f25b6c5a886dd0de22184379876109f621c4725850713ae4c643e5487185d614e45a8807503ba0be4b6d876110fa1902389c8431092390a17cc07503ba0bac36e86f110c214e413b90bf16a21eec37985cb0122392c2de92e90382025c17c8bf68b971b7437888610f76172a335c6dd0de221843dd8bfd28522d2a29cc6dd05d61bc443487d510c21eec20681dd00ea14e406392c104de0a1c0a88143101609f420c96068a730774175807510e214e4b6d86dd0de221a43ea88610f762094379871310f219aca248e4a8cd71c0433548798de627e46648e4a8a7321c40ee82eb00ea21fc40f86dd10f2512429c86f110ce218437984fb1c862204524487990f221f61db87010dba1bc4433883510c2209482694110b0e1004138800f06be0d8c0d989c310fa0d1ca9d9307149613fc24d487f90e2077417580752db6332440f86dd0de2219c379887f1c96141c440d4f112b222dc0ef92e890ff0edc51b4871881a077436e82eb0de221843dd8075097602ec438814d0416070404b8bf690e302ec0a68d872c3a207c1b1827f0dce00d425c93bf2b39214e5788b472d5629b22dec7ab285216f23b0c6dd0de2218441286f31292392c28394f1282209c41b18151028622dca7d88448e27141cb69895b282119ae36e86f110c21bcc27d8e4b0c5f0ebc4ff44bb8cf6185217ac52111010bae17584bb00ea0774b6d869d12fe1bcc36e82f485d712ecadc827704e21b7454786f110c21e8c3178b05177a0bac623462f897609dc04842f585ea390a25dc07503ba1034b6d84bb258205440a1827d0832572225dc07503ba103431796db0d3a19ac620862f0b0e003c36e86f110c22094a0882710bbe19ec43388352db61a7436884bb10e20d4c5de88e7188e2a3c1b1881f2a76069c62184d528c20f9a25dc867106a218428e85210976196c38944bb9b0e207c1b1835f2952050c0d390810976173c61d8c3d2a762a32335cc250bbe332447086f30dba1bc4721904f10ce27e41388835103e0d8c45881430afe19aa389ca11055a2eea335c4bb006a14b41f3462f93ce1b746238679188218563788861107620942ef904d12e25042275d5f70ae110ce2dd85b3142110360ee86f300ea103421984eb2db62c9ca678e4a8b6f0a4c70b44eb90fe0bd2219c40d03ba1b7403a8277217e024421986f110c21eec2e585b709d62c822e5cb2f28521852275d42917a910ce206827700ea077485f80910dba10ca048c091075e172a206c1dd0de601d4275840d2db6533c725867910a5103627581dd0dba01d420683b70de221844338825106a18bc51b8a2d0b0e57fc50f88791386125443e953b149518beb6d8074881b1b74b6d95cb0de221844338825106a103460d95ff151e310424a887d2a76310a206c6dd0de2219c41a96db2b9627e42068c41092a22c2206ca89103e238436e86f110ce20d44308825209a5044206840104e20d8c1af81b3034e121c3a4923d04d222c418382cf09a913ae0ee8075217e19ac27589e70dba1bc443487d510be1ec443088250de6489c72594e70c5e4a8c38982f90b6e) (ReplayFast.packedGroup 6 0x4b642038caa928312ac31a493d8dea1bdc5fa4939a636341a490c6850d022d1248ec6f50dee2fb248ac6f50dee2fca487cd2111f2346a46cc8d9127923c6251867491df209498d48e7821a538c40c429f853e15dc24244a989521732470c40719a5233e3ac89b49197167c27b48bf88160fa424448b5916a1a143418681164522d645a8b530d16329a45ac6870d122ca2458c8a512d122be34286891a35229e2c28c88914b1a1434489ac91471a143448d048aeb49442ba47ff86be09fc3ff488f806226da37dc6fb08d922069c4880c90ff14940a582670e26241c14542f1a6aa0652031c06305e2281a2e5c7450c2e172a37dc6fb085d21f60a3815708ba1b3a43cc577006248d2438c46d001d2176362800e908b2c541498ad88cd719ac56842e782ba0b9a415c4c5061619b4a4d46b7a7e61ada3ecd4a92b4a1f6240ac85123fe11b2406c5eb09ed202614185e309ef51a427b8034900f39d4b7a8e6888df17ac487446d88de11b42348db888df36b423790008ff7132496780488b1b25742c68ac6839b073413b47ef911e35da33ec95f0cfa29ea3f0d089264a4aaa19dd6870676249a3c5c0e52685160e2c1878a8faf10449aa85668b07554c2c147cba04a34423e1cfb701411ed636a82fc8f5f422431492aa8f4b0ccc16d40a18ce219cc050819483db0a4c0f647618d3e249a39fc05b0e891c4e02c82670d9e134c2f3828a817b02f426846fb87da2142375c0310042057a35dc68f0d5d19766c384dc88c319743d784610d750ad692890910569004e009941086cb016c02e83648cbb36dc6cd865d1b751b16a1294208d77405c805865d1f4d160e4d5858319c51a4e9d1808d06c91a462b383608cfb0594559466b9546124c55e463b85822cd2311c5b90b62291a14ac5e10d1e0a5230bc35f06c2016483d461588961bac2ba835f06c214c4b8045cb8c6e0e2a2c5d3ef1a2d161e13a8ad08a7b1e443da45398fde326a25dcc170b0a25f224ac9810b0a30ba219c4330b7616cc4ea4433939e16d458f440d881a16ec2d989fc881b2f4c2da89f6878310cc60c85b514150bb64e085b1137d0a9652a81c519e908fe0568237064e5ca2110d26325d212840eb8034829f306c2038c22815727644c14075815601d45d040eb8fc227a42d989ea8113147c14c4075847e03ac04480ab00ea108c3e1814d258256e413b8271174608843d28863029e1bc2110cb7115c208845b3423f81d61bfc04480ab00ea0a942068b9d115e2084ab382ed0a7a35a411f42ed81d602ac03a8089081a1f0c13b8b7115ba2d8c53b827506820042152c40d0f862e7445788212ace12ec36c823fa8c22e7a075c08901561bcc03a80eb084608fc1e0956728fa2e7c36c8e430cfe2b8211fc4232582050c0a8827d0832559a075c0ab054a0bb424a82a5011212d405586f30da22e74ab3867b0bbe23e43ae845b1082216c13884010f9e20fc48a928d14ee2dc446589ed174603ac1a384670d261a441f192cb047e5e04b584495811202ac03a840dadb6055403e902a854b022405580750e020f041528b9d1042559c5b888cf076e0ebc4f68b67017605345db8615103e56e4b0e836123ae1b6413f84d5173d0f06206858a854b01d404496db00ae14e20a7d5670db251f45cf4089815601d4152808910121feca9688f7029e0f02044c2a50de602ac0448495170619f405586d110b61cacab388211c861b645cf893514ee2e8c34686af068e2dc224ac089054a02ac03a88212ace161c2c58287092a2e8c5cf88070fad161e20684fb829a4b02044c4fb054a02ac37980750b0e05544bd89772586225495c840117061bcc36889ed15c22e5c24980888b0f1cfc85f902a89f70a94055807509f625ec2c544fb815601d40a792c108190a960558075054a20243fd814f258654b21b8c94112390bb65ce84fb11f10a9637980ab054a0dc472186bb0da2216c41482ed173a2e2c1028b8285db02ac1b886f3054a1b4442d882900ea055444a92b908020bb21b8c3710156161a2c5c9391241161e2c38b708a7302ac29c8587876e27b229cc07516de162a1b8c37101562e744ed88f889f729dc13a8ae086e302ac1b8840d84ee1ff21b8c07501562dc41d782a506e22d9c6c3881f2b7209c413f8821087200c427b8b9d29c62e7a1b8c075029a4de421690bd0d9614ac94b881509710bb69cf8b9c854b19ec33e8b8483bb0ef44e541c3852634ea055c2a503ba01d40e180ab1146108c175ccc30b722932055c0ab03ba070c47882a50dba01d420682eb0de2218443487bb0faa13ec1b88e4b17f62d241de82ed206113ee36e86f110d21f5443087a316922b0caf883bb074a0afc27d8271108e343227dcd8708460d8c0a1815129021174a2b44f984e20ada206c0ab03ba070c478840d06e22c9c725440d881a02ac593440d8dba077417586f110d21f5443087a30156070c4788b49149a2b0c64e95f10682029442e43c1a52e589c406439d877a025ca9483dc86e31bdc5fd42ed85da0f6a152c2eb0156077403a81c31a0623c436e86f110c220945a882a50df65af41b88cc309f629321b8c1552176149c45a8362854b4d5c5a482751585070e05581dd05d609dc03a814d0dba1bc443487d510c21eec5a48bfb077a025ca9493148157077436e8075073a02ac143897b258209bc0a1815104fa))) (q (ReplayFast.packedGroup 6 0x268468c466f8dea1bdc5dd46358cea19bc351931e895f12bc9de86349157250c45588db119224146f98922923b2894700886e8d871bd437b86c3123a2f4c4e78bdc8f1302843c48674819f283c06789aa92d322d48468d068ed324f451287690da6210451689ab0f9e25a41f14a11849e295c5aa875f1a360d146c44453801e114c362445f801e1444229845e931714c44c549399a1624e468843558762460c5088210845f14b42e792e91f1e4b5411793af2509011606c80e506aa0112000cdf51c8a000251ccb6b17562b9c5cd9371176117fe2ff93130bba347233bc3a30e2a19da067c95b2a0e093c52889e7019d28de1dc8b0f143a2de46108c35178a0f0461f816b18a5125e11e8496941f093ca8383b9141d125e4f88a41092e281a3f3cd2119662ecc6738b5f14be1f9c67f816b18151da6626875f0ed128d612786d30ebe34da518d24704f927569b1845c92fb01944be496f92de261e37b86f3181125be1d8962308f254e4382885b0f8220a44bf8d071a1e57fc663494598aa31344ea8c508153279c054489d9a421d7468d476999ee295c602876917551dce4bc89b512d625bc4c388d11365011607280e71156227447588c912862514354804483fb28943828773145a07f4517c9e7135528b650389d113e128ae36487070cdd28a650e8bc5187e276413d4a2797fe0ef45d24a25876e0ebc5034a0f941e2c3a50aca15135f4c2c4d79182941b2834511c6f519e128361dc8c492a0e1c143ea8a0d169928864e08b4c8b43582c2d0871a943f0b6c85980ef01e61a8c1c24a15942a284250cc2db216642d40778a1781e60e1250ac9e714151ea638287a90f824a5457c903115cd284638291830faa22f457c83bd15cd283e50e8c2113b2033a1cacb0f15f225ac57389e1072a2d0a506c9ab13ce22f2505c979077a25ba4d7c9af12d5257e34586851965250641087230e5e1d422e9c5d31eed129e25386a10cdd09166cf80530489008646086750ce200843c4419d821a2064a508758832706747268d7f03263a0a3c3c5190f0d06861f981a09257014c0af44bd82ba12f42b3491f97e22434a738091021a257c40c48d38916217209fc0a1013e065409f80348bf31b4446988f3243622d447b8859104e17e4495476d8296057401a83f30ed9242e4a0856688d3242c234857d123d1e960ca8035277a1e924edd36f13b51f76b0994c324c508868b482208c7f1f7431f931b0b89282623f952703be5c0a42bc6f717f90a96152868510ad21ae43589ee90af215c59e4a03916a533c4204a01a0a2266a40dc32300ea206c1a784171146280a344ca010d021a2457b4a0393f653c4721481b86461fc439188212076010440d8750869b025c1a6903094032bcc3428c0293fb1bdc3a8c75117bd27ee36c86dd173d1036206950493f30ef45ce46979c86392c34b49f79c86392c36c8b6893eb149c0ad8f8e93e71bd437b89730b0a2f924f5c525029605744f5440d88661f9c206881b01d5022e17787f10b260c8c34086f110c2217c3d8808b2d9a125437a889493d70654a54408b8116225420bc6f50dee2faa045c6d12d9e27ac0458417133e125c5cb49eb882e27b424b895491f70d6c2ee941690370ef459846418e02206c47d86412976242a0e8c03703a122c6101800c8823361c0ae84110acd229645288b093d327a43428689189527a65868681160d017e388805e93cf08f4528434d857e07041a649e592d229424b6c5250256159c959446392da57ba1dcc3b908c62c3a4f1c6d31dc92776a8989d704f1276e0ca861a93b3261c4b48a1c93af03bc16e934a93ab314c1748b0e93a7071467c42138d02084a4e8c3af10821c143e787c11015273e20392b50409272ea71853891df1bc4721886110921904477881a815322f41a280a893830ed4acd49bf97c60ebc61649b798a60ebc60449af847a27824d6c0a52845201e2c9931705dd190e4888894843717ac33890510c85041e40381070326086a4d1cd1b261631324c0c3450e5d05960b289b4915f314c1db8a5c8fdf22bc5af868116a91ade35b87ef1ad50ec61d8898092431a243408b4a9147228c4908b4a8edb05743b64967a77a00d2452c8a50d02259a4d0cc0505822d524bfc97f17b526769289091121116a66f584750b5126664cc806a83333d1c0cc8eb6933303044c7c0dd21ad0ec61d883b5178926364c383af12f1261666985b119fd260e1da904893032be41d78b0e92ff30845c48b2b285232c24bec75d1a3918ee668863b17c50ffe36586c907fd240686b806b2c360822478cc55075e302a472c9631202346a471c8e32a9509662f8825911e117b62f688e492db25b4086474198ca532c68344698e82118e1da83b713c1117e22f900108c63fe222fc46908be404230ec9f90afa1872480c6810d0e32ca460d6c70611188e3118cbd0b6a28ea45dc901118222ea3d2c6750f4a19ba4bbce4b104125c62018405190d25268128c6c92172524485496d90321a248df43b987720ed450e4969847a31224b1c6830d0232a24afc5dd12b105965d9816519cd196632c86830d0e26b24adca3317b62e2464b83951841256636994aa8c73114c9e892cf01e618e2208c4110691255e01884ab1add254eb0691e1074d252ea08931b1a39251e4d98957133a26844bc89af132e05244b546018c02) (q (ReplayFast.packedGroup 6 0x2e9468586b917fd07c603a87bf15a22a4453a803d0cfe10320dcc1f103721ee43278351064611ac56392c3007a20d46268c2d16f2314461a8bc518aa147c1ad86e10dee1daa41ac479007a271446889bd04ea2d32235c83525861c743f886f110d21f5443088630c9e1c8c3dd86d106a20c8c4e29459104201043a88aab08d5271637b8d49068e24861a08af6906b4b0c08b47b9864622d43dc9507158e4b0c23c95bf17fe1bdc501885911a21ecc4138d0b2d56506c57347b98c9e1fc437888610f7220d4961871c906b1b4445a835106464b0ca678a03055a215c6a4834706862ba23dcc7f10de2218436888b513864b0ca6782ad150106e6ade81f1064606e403a8d17130e20d42118a41007a1ee241ac075130e345c191950700da29043dccac70daa210441887e909ca1ee23f4c07516f2314462a953b18a5139603a89871a2e34445138466837307c42f281b9007f129401f86350ee106e6ade81f1037201b4a6784e512be2b1c17e8a1d0f731ce456f42fd86a21ee413893fb0c7230b45878bc51842315436a83430dee0bf23dcc35127ce0cecadf8639a8b20d1c5a68ba51a162a3465044e5ab7a07c4036871d2b7a07c43f8806d0de2218c228c6d1299e1c8ca2c8751153e1bdc22c422b9a1608ac6834437980e2dac5f4843708a105ae55e89c70b6a05aa26fca0713e2139452e416b957a2b444e38ab314f62a140b58aa2881b2b445568a7b150a0b0436a891c83e30c8c53e81f10fde546452a42c7927a30fc6268a91161e2de46288c35178a315429186d304ea0b1a0f8ca7d06461fc420b840d03e201f4a788e43054b248440e41f186461fc420b87b900ea103412c86f110ce20d443087bb0c9e0d440078639054a228c72196cf10d61fa41de809722ae07c451f8a5909be27123dcc9e92d9a390a152c7f10de221a43ea88610f760a9472196cf15562b841a287b91f8d2aae1de809722ae0f6c0f88122881b0c8c45a840d1c850a963448681054a1a1404b8ae294fb56f41b18aab08462ae46888c4929e22b1c1a38a7d0d0a2ac456fca3b140e27c436a878e95631a145584a7d95ce2d6457c89e114fa2d0a55cd4f106461fc455c84171c862c143428c4695731fc437888690faa2ae456ecac515b32d2c47095f095872e645a0883d19f12ae63f894f10646105c54f8e42955709c41a8832315562b0c4558a370fce2b5c55c828905060da454a8ad9083a599a56cc51112922b5256bcad1159e29d45428025002d2b561a38fcc95872aac54c8abb98922ae6528895f15632a0c36a89a0955701d43f88a99154f533c19184171c86516454fc68500812a662f2863506fe2a5491784152792580c3ca4a958c0e599a549c343151b0a4c0528e14950732f45c68ccd155a2f8c53ec1c50d7129c636a904893df30ac2be8c3293bf27bc52c89df107a27123e1c2470f85299e1a1847c94c7298c5a649a794ae2b345aa8ca9014a358a4cfcadf05262cfa008c3430021257e4af8b2b0d062d7a4cac68b0d0a26520a4c149169926464d39411104620e4533897512ca26449b8899e94cf229c2c28b3717ce4dc466a49a799be16144d3414999c62ffc6788d0f14a205246504a63958e342c5ff8343002d29860ca878894ab24f46718cf10a4629524e5d5071396540252acba51a162ffc68386e106b64dea529c6f50dee29fa527c6850d06299a4d1d6270c79265e6638407194126161e896e0930330b41db8a3a9193346c5aa88c9189a30144c08baa919b4e5446648778d3e04fa1fbc5eb0d3e484ca4483f70a6d090e43b82428fbf1b4c5bc8c35187e314c37185230fbd256e4ad899691a32d5451289a28b6329044c285b117362fd44688c3e949b149c961936f2a36159a524ca010b9129160a9868f0dd927e64fc8bf692e71bd437b89728453361c1b18229028e04a40e682d90e1e0282521d4450cf6514a481cccd19a217846668a3b19a633441db86790d1e240a4a5c42710b2243c413894b148524161d887ef1209290e6028d1516aa34641a2801691a32d0c4688cfc94832f8c5c68c2d166a334c31d8980945b252c487479d8dd21e72514d3bd099d289646e8c4c93432684505ca251891268649e803d13421c123b3c93d10b61c1441487c10ecd273e0d0860e937b11e43f7832310b620a44de8c4d18a24c6c62a49bd88f21fbc191885b105226f438287c1139e282c96c8d1e94174c6c68549cf97560d3446d49bd980e301498d8c0a935f11e43f7832310b61c1439587c12b7e2ffc6888d0b169a2e9407e834d1a1d26863e08bff14a2312467881c5012e2e923b3c37d0ece2cb4626437d94be302c1088bb306fa33fa3b3c76713424b6452b49a18ece4b646028bab12c233da11cc0f502b20f5411c4967803259144b3494388f21fbc191893d0c4624123b4c68f138107f6a8c8a292a3224f43b481fd067a52f224bc32306aa26bc4378a0b0f62125a49cc32313560d5450a89bc92474d642e7819a920b216c414893891c32ff462383bd17451b0e2038b888d831b043614767980e296c67d8767175d1e0e4708cb2858f0d6c1634243927a32a46268c051a36295c5d58cf711ba090c3c148dd980a0ef45d5407f88f2261c486886f10b620e4414807f0bfe5bc498d8d211966496c669407f9a32346c68a88c900fd236e6268d19180a2eac46e8b549193) (ReplayFast.packedGroup 6 0x282c01e80d5050e088c28f8ba500ea592c01e898714162ffc2a985558daa331a2a9c84110de1f3c418913b10161fa228fd363258205440a1827d0ede04ba06ac58b130e2b445678a7b150a2acc5568ad30bc20d6c28f86d501a90c160678305007e22442c58ac7174a0a54505898717fe152ca83951926de18b4305454b8da6290c42088590f661f3c41888270fd2152c5164295852a30122a8d3fb06bd0dce149836b14b6119c62842959a32346c68a8bab144a0a52182c0cf00e903b62ef80ed06090d362c08954855b2e345d78213814e2e22067c03f042615542a98479055a162c1a68d07174a516434084df0dee00f41ad80cf07fa16ac50582bf03824a42067c35b28b21a0437b803d06e6033c1d98a5086e70d6ca2c86810dee00f46668a3b1972177414983b30ec641543d9855106e5081656686011a29033e42d88291a1617743b58205019d0d365ff82ad8aaa00fc109855308f2207441087510e3a40ec37b83b326ee1a0443082ad1c9e1eeca67834d184516ae252966f0b561b3438694088aa74d8c14386c105864f9c32a842111820d8c16883cb028603a2109c555007e1b7c1098479127a2ffc68384df14a22e941ad858b07be53c41d986c710621cb46858ce30bba0a4c40985530c3d1cb667d876b19fd1b1e2c58d0b0bba0d4c5d24213807e155436f94f10fe21b1c37b881d0e3a084c81d46df8d820082363c5550ea11b061438771058500869b182870bca0b0c9f380210caa0b441e593ef0722050c1b146b998422a8c5198687877a119a053c407014d19fe3438681170d197e34386810b0a307c0218caa8c870f2c32a4635849e395c7794555807e1554293936f12ae182e305806d0721182e1af827f0d2115562aa840d97fe31246788ac714a2071420646018d7231322aac03f1122155430045858d0e1a522c0c585147915563f8855506e22e5c4f686f50b6a390c3408ba28aab1fc430587f10da2160437b835b0c6a190c6218a131862177414985230d8e204c396855506e5190e1d783bd00861bc45258861038a197a31acc37008633aa2c0d6cf17d62ef45f389ff0dea16042c283b71c86003c4ba868702aa01f45ea460b8da22ad45408aaf1582536437a852311f5180601f8891157e2e746208d0100862fda2c5c58b172a1b7c5d7458b8dc21b8c6724451abae137a154cae716b21b8422842a58c1607de3b7860e8373125c0fb408999c6022465040cf8a3e323a045c479189a2a445e28c2d0dee19fa01fc03f019e0c8c152860106bd00fe067808b054a00fc0dc41f780ea56fa01fc1f7055200fc68b81f1092e31445878c5509cb0a6c6294497807a290423586d509c900fe2f2803e855307dcadf81f712be5b0401e8351158e51645018347144e011e154833b008d07de03a85e5007e1fc419194cf03ee1c8c1a884df1c861bdc6a087b9124107de0b5876528b106663458c1e82d7293c539868b1541033e04582a5019e06e2091c24f1cae19f474240cf86a2033c32781231a222d344dd8ac6824705541a8824f13ea0c8c03a84a52d8222d409195051a9a190a091cd4d112a3ecc7148f470d7e07dc09140cf86a24dbc0a58155019e01d44c38d171a222d340b5862d118505ae09c96c1141e541c49c83451a7d033e9b7890b05064f9c161841d0ca9022e0dc81390116033c23c816b10361fbc4d0416b88f253c419188b50d8225dc4d040cf81160a940dc80cf028605ac24b80750b16066224bd6c904b20e041af416b811605ac55d41999342312436a87b482d7022c3f88aa6819f03a4045c2a5037205540c4824f019e193c51a819912e6229404582c72a3224e2067c1b9019e1ddc48382830979033e0dc82a5109a10740aa814b064604e4b60816b0bca5b24161863507020a0c9de88870dae125c5a6895f019d125e1a883230ece125c45389f31129229e4ca868b114d21360aa85828f6b2a0c51d45b9955a2a8c0128a750f6a271a24bc6f110be1ec41ca87651c861ee43374395961a2bdc5ab96ab15c90bf6534857d14d505ae1a88075130e54e4191895b146e1f9c0b58395068e387c69f85b90b66125a152c1b905fa0a9241ac2ef04ea20ce4b28585166d1d9e557858512b90a961ae839103660554419847906a2193c15287ef007a2b1c4d08835135e1bdc5e242a58c9e0d4403a82a507fa5a1c6c784de854b0c8ca7882a50ecd20cea67847906460d4432788b50ece56fc5ff8ac71a221bdc1a38b4d11a209d47bd47678fe227f472145b9948e029464b445195ce2d6457c8353106254ea176c2ed0b6a16e4552429b86861a3c357884b109a20ec419829b2a762daa17ec1b906ba0e440aa832305fa01d40f8803d1482261c68b86d510de20bc52884e50fd10bf616193e70caa0cec20c96c108a22b1c68882fd14062872228c2c327ce195420c87f10de2218c228871c82d7018c0b5467f8cfe2c3a300c47904e2193c300881b0fde00f43b38d4d13791806327847927f609c445a94d7299e28fcadf8bff0dee216c4148ac71406334c3008d1a947f533c45a87f11a9a23ba513cadf140f34fc2724a0392be533c1a38adf06a218e23dcc3471a811d963b286850d062b6c576804315f905ae0b58a748e432b5c569467f96f2314461a8bc506b61b842ee8721283508ae5a6822b1a1d137e08b8ac688d727841a084de881b))))) (q (q (q (ReplayFast.packedGroup 6 0x2962010c117018a281403a803f004202546278b771786312c3f286d90dee197c7214095940a1afc23583a1175a2e1c5d486d901290e8636e8e4b0de24d6c1d0446b8cb624521d0c7332d56197c689437b8cfe2ea208bcac5018b01d40e2803f018a045c1a786c10cde5b341bd8b710dba245c721437b8d0231021b8c6c10c9e1b9cb6d852524360e447e8869326aa368c13f81cb0d21045e0628075007e0084a82865b0cde245c20686d110b2218c9bb94d916e9031608b8075038a00fc3738347018a0d3c360864f08d60deca7883a106e21a5a1d0c6f50dee35245b2941907410deeb6d852524360e441278fd10d263d1c6d1875f06f61bb2235c3470e021a0441b86f110d21f544fc83da818b045c03a803f018a533c01081f106e21a5c32d841686e30ebc075c3b713fd00860e2803f0cb60082062c11700ea071401f86e70a4a196c7e8802101d6193c0f8846b06e2031437b8696818b03145b2446b8da24ddc43183a11c96116431743a18dea1bdc69e829317dd07c634186810e62328c0218b84822f2a3c03a81c5007e0e84235834f0d82193c24b96db29e22afc34081170dee07c224bc391049e395c7a3446b953a1a0c3fc83a10da200fc32d81170dee392c42c951714f11036341868118390e861d783b713710e0e3418694838b071403a8d11038a01d468b8ac7070631442728b0e870700fc0e28075158e0d441a3849708d65b6c32d83912a32281a0e2c1c503fb00fc32d840c838b0c8c01f86d103fa2b141c1834f122a07142da885910d61c74b6641c5807e0e0c1a781fd158a0c8c329872d189e27a46158b77187a286c5e194d9038a0d6c43087bb10220e8494382bf0922483a396cba30e3b1b7437888690faa2b62329c03f0332228a1c1c1fd0da20c8c35f83830b6a215c42c45b590c65364684438383fa2b141c1853995ca1a2c5c343838dba238403141fd807e196c0fe8351064600fc20b85390b6a1a5ca7896cd2db6486c0cc83910ca60e0a2dac1fd0d0a2b84191937710d21f54582834707b60ef4578453983fa105c19180eb07831d9434b439593f61bc2075c53901d65b3c02183c083fb00fc32d81fd05da1fe401f96db243606641c8824f1cae194c7a341fd864629b434281170dee1a140f8ce4b14ed066629285e52951045eb678a7f018b1bd44fb40638de2217c43487b10faa0e54af88198807f045c5058117018a00f40fe803f00c616d4521860117fe34444c38479007a1c743968c2d189a2de40f88c348e5b00f435dc3470bc22b7a2dac479007a17ac34f867128120afc4728bff2b7e1bdc48e8ba480c7031403185b5007d17865638ba51892331c36a8686818b045c50581171a2200fc08b81fd018a1784a8340c5807e018c08b81fd0d7222444c38a4317fe1aec369871d018a1d7235dc8911a0d07f601f8063022e07f45ff893d2a3234442da84791a0e1a046248ac7068e2b7c3438ba48b6b1b1c2bd41fd822e282c0fe437d94f61aec4e341fd822e00fc03186b90b6a224468386d3148624f4a8c87050f820df438e88f90eba09c420096d9085a04e40aa81fc8e3b314c38bca5d15a21a1c5d845b5822e00fc03186b9112254646048c05131223e22d9c5b5148e16cc51945b58b7616d464b46df8da6314c61f85df20aa148c61a46bb9522258455e411780ea00fc2f5869f0ce20afc35d811720761c8c1a389408c5b1a7c316833b28691b1e32696be8d77018c01f80750d731b942f593890d3e0f2433885f32d0e1724146864b08e61114969856700fa15da300c479130e2b4453d8a8515662ab456681f18bbe0d6c38b41b9924e4aac32696872d49018e031803f0c021ae40dc81f08d73018c01f86010dca17ac34f8a011492192c316864d088a11cc30f940909be34441a88b4d06861ae437b8d4317c61cdc5ed46b988f21fbc5a6803d0646216c4688829198e4df42038bdb0d722e2230fc5eb0dca225c50f82d52d3a00bc29b460186461b9403a85eb0d3e280452486012812533c30f89fd12ed18b63d786568c3f17ac45a864d0519180681d84df153e53c4368882100821d4439183430f1d1606342868114dd0b065af8c0b14be348462a8cff058207141a08ef88aa728745e28c530c0230fa0a4c5df00db09d44ac40638b02154c031806d0291186e2f1861a82930d441c8824f1a222d343b98ac70686279479b40638b02154c68b898700c6546430f8155158e18b468386d310de44ec1be86bb001e01f40a446bb930e018c369885b0f2220a45a6834304ea4df4af292ca8c5b345c30f8ac702aa0d444c38063084628dc3f38347256e546428889491a89187ea8c83511a2e261c0318391049e34445a68ac7068634fc79b8a1513b1182e1a88a7515a22a144e38025157a180616081c51df1160601f8553158e0c16372869f060a17ac5008a4906a2192c32b847308f64b4c44b8a1f04ca0d8c0aa85808aa7154c03a45e18c5a29322a9c03f0d3e1b942f58a010c96292418283510cae11cc23d92d3112e287c132836302aa154c2c0c3911b15154e0aa8766860b4aac130965f211100565518abd159a2b4400a8aac843f177c2f08ac8819f4e4c10f953a807f033c03a858b130e282c182803f007a03542a9847914860a54420883110961fa42c08baf17622ecc1a386ba8b0301d401e89871416152c5ff455380ea) (q (ReplayFast.packedGroup 6 0x288411d880f22761a34955867109220afc3d48f8501461484ac4859c857329ec5428aad14ea085e1de86d52615011e3f5800880870024109814d00ea011c9ac836300861b942f5869f03fa1724325867104ca085c14086570b1e287c2399404842f17aca3e81c38fb218b2021c0090426070c021814d042e31041b1827129c6310a10bcc410d02311a021c043042e00241098047038605341988bb704760d8c13882b9072a0d1c4308869104a1f541f183e1075e517c4fc4331842e00241098075008e070c0a6836304e2091c03580b70f861a3415c966107290ae655f94e31581085e0048213008e070c0a6821700872b146848ba300862ff210bc7010d0220dc378885f10d21ec43ea8217176e08ec4fc83dc842f1a1434086890b022b8cb558b4e83e305349ac94d300ae003c1b18247057201ac2cc80b70ba2065433a84c3098a1fea0e1c00904260534023935900ea147c2f2842306c609c43ec87f10de2218443387a30f22070c5828c470d0a2a3c1a18a67056e1a3433882bf05ee171414987fc83871fc437888690faa21843d181c30e061bfc3d58add117a0d14a8a41c38fe21bc443086d10386024420b884083871fc437888690faa217c3d881c30d0a2b720e1c85315c1011e03a8047029f1b942f580638d3e07f410b864a808f084c00480470386018c0f88c411886053c6b4406380c6105ca738697075e2d9c36e86f110c220941988bdf17aa101c1bd4331875e2fda0e1c14d217e4de43f881c30cde54440f886f110c220947218331085a10046208d6918850cc68aa863e83e30cc40f887551786197c62541c38c9e018c85f87f1029a1bc443088690f761f540e187032c4a0e74a9641c3a6f205340e1842d06fa1bdc22b437d88021bc4430882506f72fe4a058bf683871bc443086d106a2024442086f50dee271453f40638e021be437f833103e20e841bd40478012084c0a6807525820df4a7380470cde018c048869680c705ac3b2875a808f0024109814d00ea4b041a8837d29ce011c03183c101221a5c37a86f7122a2bbcad18bef03862d921e0c9a514a61a5a031c7010df205ac1e085390dba018c1de8bd90d162bda1bed29712f62a621b8cbb12d563472121d4c7236d084e1218bf1001201d41c8821312520df41b884792a96008c07484030afe1ffa201ca430762100c46d440d98a62a440a48b0e8807343c5a68149158d0dc60048929072251f49aa837086fb002410989290dca090c03a839106fa552c2c480e908061ffc4b74403889620121ebcbe30f1e2e321bec009042624a41c8954b06e30fd4074836f111d084e004824300ea2fc41c8855106e2193c5218d4b0426552c494802301d21b9c1be83d70ffe4efc1f9959c87af0e443278d4b06a23bac482437d959e29ec5428a91155a2af4568835b075e1fb2109c39106e2002412180750c9e352c5218bf12a3e024c6248d07070634441a38bff075e1af44be83bd195a084c66343718012090c03a8bf10722024c9f785b11482345c1d886d510820d7c41882710e42344468582f39a1e54ec5d2424386221b9c1c88009048617ac34f81fd0502192c9e7844d07e9090e004831112520e441be893d2a96008c121847906e20bcc4824383959e2a145518aad075e029a0f8c1f108190df61c88009062224a412188e306e20d7c13889fb08c50dc60e587fe866316141c18aca8487002418886e707221794b64836f27de0fd4121887900c10c46004892901d1090e360825907e9045e042848681d71d6468840c788625ba41b1403f880e43b2010c493019d002601f8021018e045c01f802101d62724a3e80c7001103ae0638021007e03ac08bc281022d03ae0638021007e03ac08bc0751a2103ae2f186e70d3e07f495581170c95031e0638c490486031c075803f00420a04521898714162ffc1988479007a1c143e086bb14f60df4188809686635b6c90d8391049e195c5178f46848700fc01080eb0502031c5058243143a314c6268c210b761d7447c8401080e100c1388c2d182a5b74466424381d6031c4b1803f00420a044c38a0b2a0e2ffc121847910b21c5c4138331068e2b7c3438b89175657fc5c64331aa0e282c38287c10cb60df2121c03f0042031c07582810cb6090c17ac6d31a0d090e505898712c62ffc56383470a4a541c42088590e2e090c42588270bbe1acc9cf85fb12921004138966711990a062f5869f03fa4af2075c0c701d631220e2c343161d03ae06380eb130e008401f81c5068e272401e8d0f0cf22b7c2f08bfe8447261c82c86d5148107160638ac681d700842f180c7007e1b9c34f81fd126a249c955864b057e045c111833107ae03741ab80eb158e5a5c29295cb2ace2ffc1a3872e818f008401f86e700ea17ac34f81fd0c964af40b3892725560afc08b81c504460eec19883d701ba0d5c06380eb2d2e1494ae540eb850e183c26295ce818f03ac063956681d70d1c9bb872f10d21f5407583da844717ac0f985612951071603a81c5151d07f634f96872515071634f8927057e29dc36e86f110c21eec8188a80822f113c2f58d952951031628f8222804300840fe40958e8619541404021838a00fc3688075018a045c010834f0d820dc404a8c4f16ee2f0c6258c3d18561b64a6c85dd05e902565d186dd0de2218442f87bb0f622ff4b55809713a6) (ReplayFast.packedGroup 6 0x11e42c595bf052a0ebc2a582ac832f002401f80930096065c0cfc14d26b200c40eb87ff29d205020cbc0090126012c01f814d26b256e406ac27f050a0422051c009012613ec025c04b012e028c06a414f88f2588c8c195be81ab01d4b11847911b60ec44c395390c0256fc38287d5029e3442051c04b012e00fc0048093029a4d644d480a3032e15ea051c0752c460ec406a80752c4654e45a680750762261c52086d51a2221bc42d87b1105e1cac3f480a306e1065e0cb8872814703f410b404b807e0024049814d049201cc0c69359012e028c45a84792a9a061402585eb149207f4a44865708f606dc11d819f2c462ffc37b83552b7d067e04887510e461cec410419b853a561209fc5a50791012e0a6864f0af656e431e96e923c6012c1b081b50419028e04b8009007e01cc05189a9027d01ce0eb8072827f1794004803f012605349ac8249031a55340c295e1255604fc1c0819f08420b0a0c2c6a30d4203d20a4c27f050a1372084c19b0e1a04fa051c6e50d3e0f240dc908904c1025e0049663007d024e0048391012600fc07486e70b9e0fe4ac781850f3501862f283f5095614cc515806080af345c542805715f100865c68cd3199a008466840639076210436a86b519a218ec33140579816301c14d8c08808f1f641b14043808632143458b3280871a143418b1c807f0024109814d008600fc372804700c6025c05d8bb700ae13c4105823b004600c409a81c103d20d8c36785eb14861e14a7790530386028cadf802308f224f41a3839d2a45028e1548a90812f018c0048213007e1b940238043127a1fbc1d8809708f2028c01188db108221bc3e7913b021234440a78b0f0292314a0a7c3b1068e053c0ee814915ce0ef411141dd83ba2ec20a7caf902923022084ca7b150a2a4453a942915a1025e0a693592db6534c497865706c6091c03580b723861304a984063807e011c0218063158e053c624951f012e23c468d87831139025e472839d068e11e4a8f893d012e547c5ff847907ae1af446e83bd0d85018e03180430012084c01f80472a3e23940a690bf26f21ae42168401158e070c0848bc516f231341ad87de838724f46058bb319fe23c468d8d2119ce0d6c36985df12350426a8f893d073a0bd404bc347012e289482c40978eba343a031c043008e547c472893d0762018c23c80a311b610340218047127a00fca8f83b111ca018c23c885b107e028c437913b12fe28e442087cf012e2ffc1de87cd1a21028e023803f0dca17ac34f81fd0b920a043258657088a187a04bca7b150a137c53a942905022b42031c04307620024109803f008e547c472893d217e018c5e28b791522313461a835b060a1b8c36f40638012084c85f8043076200fc023951f11ca24f40a68063060a2324369885b10de0d543d3883f227608ec4bf820d040e28e405181c1271a025c57c406384aa2b4a023c043189200241098043007e1fac023947d029a4b040318d17004624f452086d506aa08ec18b820c80c70024109814d008e4d6401f947d0bc60d8c0fe81c30b91011e0218c490086002401f85e32a3e1fac49e80470d8e0a1c031964b2c0a0424688964b0a2225241a386b30e5607ac36a8d51197a321c2498cd083d7547c49e839d10b5042653d8a85155a1b544e840638dca018a023c0430762257c004951f0fd624f40238ad30422334c5af86d529f9011e02180090426547c3f5893d029a063c15c83470762257ca8f893d03d6331c19886d5044628849658355042a0c9408484db127624dc87b403f80860024109803f008e31240f88023040a11e46058bb315a633fc68f8cd31a365aac37085210bba0d4c3d9420583e211e40a6893d04e602ec5db820b047607041b1827105520d1c1028681058e301c3c78bae858f1a041a385dd2636256441683af0f26409c5b54205980a08145d542a994f62a141d7875684e711e432783510fde0ec446882b9042e0d5442d83470bba019411d88290e5639841eb905925962564106941b0d5e0cfc29d8215021209cc05188c70552136c1d687a883e3193c0a696db29a624bc02b81f1001e11541b1827127f61c841158436808f0024109814d007e010c49e851f08460ec4011804718aa31445bc8a91161e30b4149868506861b5442d83630f2213e2023c4230a3e05341a8837b0572085c1a38047058e1b546a38b8d14820ceca6842c7868e0ec41aa886f10b608ec3d8872b041a1abc051868d0d1e1ea415f892706e1011e1a3868506c62be457382712d5614f4813403f808624f41098009008e23941c18c51187e2f145bc8c21189a1774370835b0da60b1c6168521007d0b1e62686d316f22f141ad8c510dc2177461f88eb127a053485f8c35058e148c216840121d90e0e023804311ca24f410980092a3e0e541c183c111ca32cc6698d1b080e0e821e0c347073a11e41eb905911ba0ab41de8bdb014e301a1c1c47907062b321cac8e5217e0e521d0c8f11a3e278c68d4395872a0e761d78bfe872b547c52a425594f62a14566825514e90df64af85551441011e0218c490012084c0a692c10086011ca8f893d12be0ec41bd82b9042e0cc466386d510de28843d8868f06e30dc46044217980e2ebc666821716b10dee6058bb315a6084468f8b5f2be2430425f43318bca0ec44af951f127a331c36a835510de))) (q (ReplayFast.packedGroup 6 0xafc005803907be0ee44af85b32d0e0d44021806100421b54aa3839b057e04e403c84010c1d008665e8021190d01e643a946f1205010e0a881431b0e0b64045803480730ee44af85b314ea2ab44e38abd1546009436a86f51359002e1cd9687057e5b040a8814302aa0d446c3807505b200d41f2808101160d747db80391f1a3ecc00595d700f20c541f6909b20ca1fcc7ee8f471fc6089c75b403982da17dc13887f106a2063c32a860708b602643f886d10de2218443388630f461e4401c884915861bd442080430a7215f40ee8b3880731b441a387b9108e3ebc70f82bd007203e49ff868308b1022e6c3814302a206541af81b31b1e193c32a840f0c1d02066c3807505b200d43f882bf03860bb4040808b04e20592045c16b06a24f9c320875305fa022c72140818fe201d43278655081e0b0c138929b02d61e8c17e83b5108e1f1c17d401186a200241b1827127f6535c04080cf050600444eb90ad164e01d4a3c81e30b66551c01884b103d6018427783b9024a0afc0f8c3a5077607b66a3905880c301d4628806118a907ae1a8866b14ea271c551802511d1033e040800906c6535c9fd827106a2091c06785b3014a050415f812525ba5d3c1d3414187564d2c27040a586a229d44e38aa3004a029471340cf916a09c41a887f1139623bc37a8d4903462cf4a9f8c38812734f46a482b31a4901260248489001d022e1a28d48802300241b18271028202040b6808b0022179430482832b2e535c9fd83511b0e024c36783f3019e1e5415f812481270d4400487070e16249c1d382bf28f20492045c36304e21fc404983bb0e1e249c15f808a828302042f2860900120d8c141959706fe107420a86cf0fc21e5436b82bf0e160d8ca6b93fb04e20d441d481410b6607060928ac6828314441a886d10de2218443387a30f22050481681c10d7e1bc4433879110c21e8c28883510382212456186f51c8614e45a581dd8d1620f465541c1868e08744238ad51f8e0af4232884482831fe40a0412592be049450e8c2118a22de458780a50b6d04960928b5f1766347c1a082931f1104961dc83471d6235247c48d4720920dcc573409386c6535c1388393074e0e940e09479057e0594049809993de1b44378886110c61e8c234843d1606157c57e409382ca0d4437888670f22024c4248ac30dea390c021857d191a1a2c59c40938de2219c3c8886110221e8c1a3821d0126211c7588e611c4e3ee415e899f01322494092832106d603e42df859a82cb05940e1ca8b0afa2a220b2c6f10ea621843d1884705f9020600483630c9e180c14180810d9e05944eb903f215905960048d870c9e565c1b182830c060204367836929ae4fec138816507760f44387903f124e4aac15f95f904a2022c008819f143a31440f68b78833f0ee46888189868e0f6c3e787a3108e2d32045c7f10de2022c39187f10de221a43ea95f1008105960048d870c9e0d8cacb82830c060204367836902da09c41d383a524be0afc38d868d02ca0ee40088c490312334c5af8cb3209633fa0c4ca2306f90596391903b0fe21bc443087a3108e01020a0c16b13861f1442086f51569033e96e95f7074d0206327800906c6535c9fd8271007e1b2c54a816d0e160e9c1d281c1057e020459380750772551c0088d0f169a33c42b5804b09260d045388c8681030afc0e0816d0dae0d4451584910102004468883b918920f7c0b68639019e10f44f040cf8f42203c2ce8cf081031bc443088670f4620443c8808b0102024c3914081993e311c36889df15861bd42ce80811249024e10e8847133e24942ce408b90c21e8c5628a8f108e29b2030cc5316f2033c025cc2118a6124c61f403f80120e441b08189073615441af803f050e0b4c17f864f245601d42d995471a963ecc75b8f8d0cfa05941b99544807f00241c8835f06c20e6c13280591f6e27742f2803f0e8a0dfc367403f849e00241c8836107360d7c02c86d706a2030c15f8189027209c401f895f0246283c68889ab141a0d1c4f38d32807f1d9c37888610f4620cc2c989110879004655e86f50b7100260048093029a00fc00885cf2b1e012c931849d0a5a1b9c03095b904ce088425995b1016e092c26894610a31018601f804b00220d3c00485cf2b1e498c25091690a5a1b9c0ee8381032d015e1a895d70e410046004804b007e015c3728311029a4d64008819f176e07ac093401180c200fc02b86e503ba09c4045844309be01d44648d11169a343c0088bfe8117002401f81410621015e004804b007e015c05d961511c60c440a690cf176e049c13f8285081211d401a84a12b3a169c205907680af002401f831100c2077413881c32cc601d402b87210456022a0e1c009007e05060a69359009626a40a0812f0f3e075c29a94e907e90506004804b007e180c8a6814125ba53a20a0c289029a4d6412f814109ba0e0438484a10b4d065e13392528147056c07440618096002401f84a504b20ff42d58a2b11c6075c0308391029a0d8c13283810ba2025e25c939880c3238c1fe806106be3edc2e883652731012e025803f24c60c6401f80090096173cac780930a5a1b9c0a681dd04ce248c3bf914d035605a2025c009012600fc02580970146065c0e186e5029a067c9ac81dd03d70a14260814883bb56e400441c380ea137cb118bff130e) (q (ReplayFast.packedGroup 6 0xe440d9814302a200d426f8d8f0af648f4205848e80f303143278009007e0e6cb43800b06a203b403a954716a201e4132835f0fc6138c0d9862308f2363c5688acf14ea2b4c3b48a9081db0d44b43800905b2587c208839106ba010e02184de818b00fc06286e5028a03e2062c009007e002c062839b009609944ee841106ba01646c380e9087e104c1a4404b9b0e0d7c1c8814302a204bc22e81f6807f012c372800906c609c41b083910016361c01f817104de01d407683ab269640fc36785c72b7e137c23c83a5077605c452195192a8e05cc09d40ed86c60a1413f826f04e2361c15f8303129a03b2080c70f28e60e9c26784cd0972076c1f440edab7e11e40b88a432a32551c37284df02e603b40b583a70e3604047b8834b0bb105ae1dd813ba0b2045e1db8a50807f1b940048363132600fc0a082470c7a099403c85eb0d3e1b3c146807d0a6d03b634680cf9a1e04ec683408195a2087c4e38a91159a0edc33d8958809700241b1800b0096031404080cf01da0eac1d2934b03c640fc018870b032d03b623c80752a32193c13882bf05fe05b408b84df02d6314462a80ed18a505aea8c816b02e614fc7304173868e1ce41db890e82d73efc1a39458822f01d4a8c9547080205ac08b8ac681db2de40768c4c82db240c61641179a1651646838ba501db1a3c07640cf809600241b1828504fe361c4a640818012002c02580c50c9e0d8c14283610722063c6c382d3255a023c9a5817328f20eec1e7903f0bb617c406780810352137c08b84792a3209c425a840129de05b422d878d0f9e070c18581bf067a31448138b78838702d426281850ce506fe172830b067a0adc15e83db10ca1bf438083b71a2237b41b989f08353002402582d326964ab481f854682db20942fe8d068103033c32782710a8e020420081178af60fa424240cfacf2033a040c7f10de2218441285fd1039012e0048363009602040a0864f0c7a3edc02e804f017b478c2bd408180960d44004836306c20e44005828329e2045c03a95132a8e275c1dc8d17010215ec62480bd0c12137c27781f10d92516c1d190b5142d02f61dc83630506544c62495471a2e0204a3c94f12b2e05b456380bd05ba0e941dd84ef0aaa416205ec0df017905ce9a581a90fa505b62878483289606da08bc00b0bca05b4304865500120d841c885e52b2e0d8c0b986cf022e40fc92f83d126961c6c2858018822f361c1d583a705ae0f441f481bf006207ac955849f2cf2045c1cc41bf850626741c081dd1b6105ce2f283631b0e1b2c0d482d7037e070c018817307d207ac955849f2cf2045c07a41ebaf6a077608b8184838751e42f286090702078c251822507fe11ec0db41bf8bca06a416b83611b0e0e9c0df83d10e2a06b41f48817255506fe36583631b0e0e9c09b87151b620e020d4c3a50e2a19c20b6c00b0096020620c857a809700241b183610722002c6c38423028209947db8425037d002e02581a900b209c4004800b01021b940a2839b2d0e05c403a8d870386050c1c484c124a205b432541c38012012c040800b07ce059407441a98012002c04086e5009605141f3816511be0e6c16596871b0e0d7c1c881b30286054401a84c124a2191c32b848704d248f418741659b0e01440a58630828b0a1c2f188912b86273a025c009001602040b8807525820d8c142899304e20d841c886e502ca05140d48d0f1a0e070c85285b319e223e402589971ff9070e03a82710c8a05b63468012828b0d8c142827f1b0e0da42a4836304fe0a146c3836925821b940a288d482cb0024005808102e201d4960824306c609c41b083910b6605b41ef8d0f1a0e33c447c94110bbe208c4078839009653b433240139a1e16cc6838cf111f2004c025c04b0926059209dc13b282106a66c391cb018e0fc41ec416da582195c1b1828504fe361c1b4814482d722bc690908f1a310206005800901020e6c07c8033939a00241cd96870dca361c1af87e30722050c0a884c10d9e420c01992512862277207cc6e50012178c01f86cf0fc61f6c35882c313b9020600583630012264c01f82470c7a05041328fb700f21724040865680f301e4a8940818dca17ac367841f0a6d00fe00489930dca178c14186cf007e1a7c2e481b90c5900fea8989d7207d002e01f808102aa002c004839b05a601d41ef85b307ce207c6c38143006a04e404c80150042341c687829919410266143827d13aa103c0d4408180120d8c138800b258200fc40f808102da03e403a964b2a8e0264adf8ac72de2008468385dd080e25640b2c3b7146503e6960836305a64ab4047934b079e078c38780310ce612b407083570d550056568801515a61a3c56740cfaf6a19ca040c00900164b041b1827f04e200fc40f8d8706d2020417c809980ea16ccaa3964b158e018468385ff211a208c45783b7105e297c4f8953b14b502061b1881f25820b4c956808f28f20f3c040887b235a06da040c30b226e158c0db407993ae1382008d5f11699002e01f800906a200441cd81552d820afcb43800b0072022c03c827106ba020203cc03f00220554004839b057e002c01c968706a20d7c03c81b31b1d022e50e8c2118a231545bc8a93161d02061dc895f0b6613bc69f8d410e0a41243c98b59204e2b9a03cc0091b0e00fc008814302a2193c22e81550736) (ReplayFast.packedGroup 6 0x343c3478d0a8113002402f83cf0776005401f80750fc60d8c005835f0722137c01e814302a206cc02180a12b7e045c04440a19b0e1b94260865d059e2302044c075048611e4155864f1a1e56fc6c786f329b5017e00a80090fc60d8c005835f0722050c0a881b3008626146c383a509020b2c1678533096e017c25085a70c9e1c242bd899d117d017e0048d8706be0e441b181510286002c02184810a6612dc1d28015007e1f8c15f8075027200f423c816d1a1e02246834043807e01d400a8043014209c402f83bb002300f42138d0700222b1a02fc009001600fc00a804300be02844c28247031a0e949478fb70672016403d40a1802a010c23c803f00ea109c01e84df01420eec68380b704ea004205bcb5d13c22c3c5af86f308cd028600480150086017c1af8363007e01d41dc803d09be050c0a881b31b0e0e9c1d282bf2d0e023c37284c11a1e341c367823324be244a047c35101ed010e00a80090016010c3f1408b91f2343a008c3b911f24d5c62987cf002101ee02781b680bf0e443fb404380d2110c7db80b6807f00540058009007e0b4c95683a503be017c03d8285008501ee1228362807f005400580091b0e00fc02f84a50b560e941e481df05b203b4084836300ba01549cc403f801200fc0058015048e010c027808b299e264c04783b909be028415f83a5077603142f5807a818b22d41a884790c9e56fc04984ef20b102860058009002a00fc0458247008601641b0808f09be0ee445a83510722013c31e80c7130a0634a6b899304e202840b5813f074e06dc1dd823b029e516403881891a5e350c29f8c2c81430d44a67864f0381023e00a88b5001600fc04594cf04e211a440e81a312ed010e0048d87219a0654021408b80d2110c38387c280f71b94a6f921c807f00246c3836306be0e440a88143032a1f8c005804306a200fa021c3a50cea028438a94de807f00241b1815102865a1c16c88770085005600580091b0e00541438289007e42b40ef838100f61284209801880f70054143803f00ea09c40058009215a4b746c381df070254e403d807906a20a2414188730186264c045825f08ba1b3c04780b78e160e92047c27100ea01e45a69507057e04043798d0e80f70a1c1a882890186589c09c835d02aa26ac507824f024613bc4f38f3680f32b4437985b8807f002400a800b1b0e097c2f286cf05120a0c0848709297d00560048d8706be0d8c3f183910286054400a826f04fa230416783cb0af5005600483630fc6005402587470af500ee277807118a900560048d8706c60d7c1c8814302a2117400a807507720d440d987e30186533c59384df00765a1c1d283bb079e0aac2bd864d007d01c627781c4807f00345ae8b0f0de613bc0f6403b86a2363c2bd864d00ea0d44563808b0c72294200ad3e705860cec1cb80c50c85002e00580092b7202dc13f8179002a02ecb0e840900760e949c883cf247900ee05d827f02f25874204803b2082361c8da83e90af5005600580f900160024adc803f016e01c413f8179132609c48208d8706c20e44047857b002a1b9403d83ab074a075496e83cf006a1304222864b0d4a01e203dd1b50ba203d403d81d5086a06ac4a740f58dca00d426084450c961a943be401580ea290c00a802100c2341c07a96f1080e1e0c658868f231d03d62ff8823105e342c1799458811f09fc0bc8d87110501c613f800902f2361c956831f011e075438a8035032a4ef403840b7807e002400595b9016e055c0c740b780120d841c8800b04ee00fcadc89931b0e0d440b980f5031e56c405b805d295e10d20c7c27705161f0c38781cc81eb0024005803f2b72091c13b863d132603d429b80c702d6193c2bd81a9031e00241d283ab0c7a091c6c3828b032a099c14f8676835318f47db818f809e02f20b5c5eb0d3e17248499488817b193c05e40f58c7a091c6c380f51f6e298207ac05d2aad00fe004800b2b720a1c4d489932082361c1a8803f04ee1794062817301ea19543ba816a82e70f3c16b91d282d71794acc8d870caa04bc3cf86092c3a10ec964870f255503d620c83e90992434424f80f4807f002c01f80f982b60534074403f8012002cadc8287132609dc062803f074a249c3ca920f0e2a4ef2062c5e50dca1a7c0dc828c807f00246c3800b2b7226a4acc8287007e03e406295be828b0ed417b87292be10316004800b2b720a1c6c389a92b320d841c8803f01f2137c8da82bf04ee1794138857b28b203141dd8189076a2d32080c4ef12be15544c140f980160024adc82871b0e26a4acc803f01f2002400595b9050e361c4d49599007e1c8a07cc7f10de221843d182bf050e09c40208847207503168208d87074e10ec96e84a700f310d43bc80f4807f268c1f540338286054401a400b801200fc1cd96870016361c06280790dca00cc0b883e70596059407c80590ba203a40a18389098212e492893bd0bda192c0808656827705cc4ec40f9818a002403c8033007e0f9c0b2817100ea290c1cd86e52d0e0afc6c3835f072206cc0a18151098200d436781a124a20d6432586570d1a121c27f8d0f1a0e3444067c6ad29f100ce03c80c5001200fc019839a80f30314004803f07360afc0058d8700f20f9c169807501f209c425e8d0b28b2343c34780ce81f30e6c16583e70c9e5a1c6c3835f0fc6)))) (q (q (ReplayFast.packedGroup 6 0x641d2800104ee0084366870f0ce100860048d8700160004008814d229a09dc01c81cb00320e941e783ab03aa56e437386cf04ce15b40ca84b9004201540174019801600040088009229a56e40a686e71b0e099400c8179060610e4018852f005e15d200cc0010012002c008914d236a56e4132814d0dce361c00c82770d9a14bc2988039088212e42e8804f004200be8eb820c804306dc125843502b253049f88026803345340a686e71b0e1b3c8da82770bca1744106824b02b2527a008c00b001200043738d872b7a055c4a995b90722004413f87ff052e15d2008c00900020044adc95bd0756080c1c8815b028e002c3738d870e261b341b7827706a2225c32793832df5004605080010012361c00586e72b7a055c1678297025249440a392348003002c37380091b0e0004008852d0b9e00641d581df005e00842de856f24a2140a010c81f06c609fc010402f9b0e0e44b06835f06c215e492884d28033002400586e70022173c29680011b0e0b3c00c881f004215bc928803280431b9c6c3816f00de00d200cc6cf07220d844a990808023002400586e7000200449a583ab207e1b3c2ed839b06c609c41b0839103c600c400e802f074a0f3c9e392c128f20b942a78d870726006403a898b2a32551c52184d50cae003cb6d842f1a0e25644c084051f223e8c7628e6d04ba0c6c8b28799222e59647a981b504a2008200cc00900220e6c1b08391075600049a5800b0dce40fc36783a5079e51e46c38171008615cc0db815910f6043c3e440118002002c37380091b0e0b3c0088019103e00cc14b92510ade3dc413c8711074d0066004801112a6000416782d300160e4403a835f2a3209c414382ff0032059430a85888033093c3278fb3007e04ec7a340118012000416995bd00ea5464aa3800100120b4c03a836306060a1496082cb059e002c3738d87002215fc27b80350d9a05dc82981370cae003c1d196db242a00642ea8159008e04643a084d10f9625c48004047836e0086a3b86fa80331b3437383130e350046004800125820b4c03a8a4306c60bfc181828504e20d84167968700161b9c6c3898b006a00fc29795a50bb600440d685748023193c7128d631a0e17ec4ac882d03f21e4c50e8a5b13e21ce4813400180161b9c0048d87016e00041d580210a5a077c00885bd0e260d7a008c00900161b9c010852d0d9e00041d581df003201d41d283bb06c64b0c13880111b0e565c22e4021801202dc00083a5079e4d2c1d5800b0dce361c1cd814128f240fc1b19597008e202430186050042010e0f1803128f21b9c02f8725010a0562010c6610e4e15ca00cc00900020e941e783ab016e002c3738d870396006429681df069e4f1c367816b032a176c2f2806902a2031c1b182710ada535c1a794cf06a2193c45a8021077202944d3809312b10086a67864113f61a5c82780931a62353c29f8aa88033361c1cd80390281000600586e7001200641d180010a5a173c2d786cf0cda4d1a000c00900320f3c1dd80b700161b9c044968700021c64021807521560b74a8c83b92a8e345c1b187e304da461c56381b3294a023c688804b00e2018497a80208087006400087192d0e02dc00580091b0e0b640e580330072010c2f592bc8087002400581cb05b2361c00c83cf0002056405b86e706c600e4123828b0972020c013864f091e122c93e90a1036d009e32a802680731794023400180320eec00480b706a2002c37380892d0e0afc0008075215654641dc95471a2e0d8c3f18ac7036245bc0d985711a2201c401c844b0f5a572c82c81451a720ac4691403980120d446c783630016023c32a804b088e11dcb60812107310006b4380b7001600246c382d9000217ac34f880d257a0544acb40018012002c0e582d9003202dc3738d8700021b34298844102a2565c1b1864f0972013c013848f0916111c9978399023a06da013c00f004e1b12000c0091b0e002c05b86e701120064b6d83a307760d44b4382bf0d9e15cc2ed85e50cda05dc0d391d7035a193c0ca836300ba015413884cf116a010c01c819f0001010ea78864113f61a5c82786f501262ada013d24510e1006600586e70012006429685cf2a821c6a00cc009074e0d4400586e72d0e0afc6c3947900863dc42ea925f04f2078c27086cf26920d8c00e88090bca180c302948d04e201d400c802700f25464a6b8124808700241d39479016e0d4400586e701125a1c15f871b066642d4aa096db207e0374078822500f601d4a39928f05ba1aa41b1817b03661e1cac08043007101ee00580092b4a1b9c6c382d90882054403d8362816f002c37380091b0e02841d5839106be0d8402c839b025a139c29387128143002c3738009072202266c3835f06c2016413282971f6e1b3c38985e50e9d0206275856e80bf40fca3c8572808750346c740158ece2b1a005c00900160054adc941d03b242bc14e87110b5100fe56886f30101005600a803f00be09c40218075007a56fc6838d0f022e23e2000ca1d184230b462684070001010e021805f04fe00fc03a8015001202241b090bb02ca093c3278f4713ca26aa044c00b00be0d74961405f808600fc03a8015001600246c3835f06c61f8c1c881b302a2050c26f805f079e0224385870f0142130432e82cf06120c3405a835681430aac327823128b2) (q (ReplayFast.packedGroup 6 0x49441f986ef011a2172065c65b06c609fc14280a5814200d40528104818b5bec40c80fb0219030e19180a900120d441b182710186193c32d88a3128653c4b7d88190eb2043405583450bba35244ac40c386c6000400480cb0186356406240cb82d245a43a640c586c6000419180a90012030c06c80e311ea5b2446b88bb1142093406288a90da2216c39596fb021a03f449940c5800222ac061c69b014a0fba05bc6d10eb2270405540a9a5660022052c6e90e6a06040f283d50719028606c80e506ae5b7a017c05d2571002e0048525000200bc9d3400980021ba400580091b0e15641e283cd2a4e58441c682a10ace03a2049c3e9091902162f583c9066e07ca040c38d07a60d5a013c4310c9e123c013407b8bca1cfc161401586120444186400981d2002c000814b001201ec1e2801506ba09fc1e3869105464d9a00ac009010a002c000815d029601ecb6c828f0a860f1452684c10c320a843c094a3016a126418091dd057e093c03a86e90126042ca4c84c9002a363c12b875f0cce054c050808081271ba41c6809307aa1c3c32b839f0892192a042c001001601ec1e2800900ea052c042827106ba09fc1e38691000e03640719389030e09340658919111a226444d85c311090216000800b00f6002403a815d029604e437496d9051e130430c8527054212643c082bf059248ac054833d06ae03740c3838d077602143af81530da602945ff95070d7a3122042c0850da20d343fa83b301861af40fd818a81530004005807b02ba052c00496d9051e149c260861905421e0403a8499057e02dc1dd80a923ba0c3a042ca0b2a0e021462440c3869a1b44b66827b092902de374838d0216037405f830e8153093c5f8922b002a095c3af81530da602040528a0b2a0e593c62440a5869a1fd41d980a52d9a1254a2384ba814b08f415d40a189fe163c34680ce8103164c688407b8016002403a815d02960004374808100f61b3c2a287b702561f5c178819704da1ba41af8309061a1944088835701de0f4c9d640818016002403a814b00021ba403d808100021ba4005800900ea01ec04ac15d01122302049cd8f0029022604f93490ed902061ae83c7046a4d0c077811480f34774919830680eb05740a580010dd202544ea82870e8609f4238842a8013002c0ae80010dd201d4004808101121b3403c835d0b2d01e600086e9001600241e28081149a01e405080890a861b340ae814b0932259a03cc00b00ea002404080890a861b3400083c5049e0d440ae814b0dd21a7c44b821b0f8609848288657276a11ec26890df030e005403c82570ebe09d46b682ba81131514a8d87b70fad0206000800b00120f1403a86e901121b34293809301420204150849906ba1422040c0810acd028616f84fd01de04f2049c6cd0d3e266c8288a1f29120b542bb89308113002403a8001001605740a586e90d9e12dc2f5936f010322ac04088350029002603a800106a2002c0ae86e90c9e01ec8fc80090f6e160a004c6e92d82002403c8191001901ee327815d00021ba4294854300424e8c01340218042478a004d6c1001201ea03ac001049e002c0a586e9012602241e2957b0bc6149c2a1807501420d741c0850901c6001c0c380cb111a222444d8885112637cc44540a18016052c0008093011255ec2a185e30c1a19342c14093ad761ddc483886c8113002c0ae814b00021ba404489db095d0226005814b00021ba404486cf0a52024c1ae83810f161422049c00b00021ba404486cf0fb6183a044c001001605740a586e90bca17a42f3845d133a424406c88ab2202145c479841d090d021649e91830da6295c67b81fb180901f60478f8a80eb5b241c082c2803300346c78f8a8017000400595250031011ea3e8588803303a400c807d0b0500a6014802d0a6d006607480752582002c00c8047133648ac1b1827f050a09c4293852b0c622fc447b854d08020214505908d127d02161778593100e1fd484786db24c901d6074835100160064023899b00ea243419185270a56079c127836304e2535c00a80790102541c4a382c1189202a43698a1080eb03a400c86110186149c29581e70a52093c005804713360d441b18381114222ac2c1801500f20d3432683410ab5011e00c807525820d8c074827f050a000437485290a560da44ce909101b20a1400086e90c9e011c28b94b511a901d603a80e88103264417740758032149c294807500021ba4327836304e2160c04184010101020e8f18031809e00c2040c8b513960c8c040893d12d1020619182ef082e423c2c9407b801a01e64198b4c80eb03a495b858280df1b3428480db054d01a68e581a080c30f540bf838c80bf1ba40c383e907a60e32025c61d1415011e00086e90c9e00c4245802680870374aa7403f8e9248f201cc24f1cae3cc479a90e3226a0b12018c08d004344040708119004100be2a4860506c5008648484848017002c1b18265050a027c00c836901d100662a380e880170004374800b0ab20f34a939611071a3a6c008c5eb10aa07ca005c00b2c1e0d8a005d05100021ba400486cd06c6099498f90b301de13a2004d0510dd25a5c3679349071a286433692610b5900060048d8700161b9c0008011029a4534adc801907560e940ea83cf004205e413f84390a5e49442ba808123ae55dc0ac40218012) (ReplayFast.packedGroup 6 0xd8c1bc82850072232c2e7802e8073006c000800900160a840168363050a2204a2782a326c900be15088cb020a10a42eb81e4805b00b4054801b00160024000802f2c26173c3fb83790b3d00be1b1801b005a470c02e8247000e414419180a908f2002400581e7114653c42c4844b13362fc442d872b2df6121c27f80510c16344403886b2805b02a4000801b00160024abd92c10a5a0c8c828876117e20d8c1fd80d901c64d8412688a929e2162449a947d0d1a22ac45086d1109e27041a388ac8037006c0058001005e00b41ae861729c100b600d802d050a002c00480010072112c03196130b9e45a428940638012002c000802d003609fc142857f014900e62c4802f8012002c00d802d04fe15fc05480a10acd00b600d8009001600b4022960f048e007c138865b008a2d4423c832303ce2fc4a78885b10521cac017868d257a176c2fd88191a0d00beb7d94f117e202dc30595a11a2100b6004800b0036007c0b38588803f000437489c90a4a47e40ae802e8037000400d835f06c600e4271802d001600240228589003e01e418480630012112c00086e9257a1cfc353923d090d018e225964302be0166029830c803f1ba4afe82e3071a037c07780f3030224aca2e401b8012000400d96130b9e420493092d68037006c2ed86cd0012002c016804517e20d8c2ca8039003e0b845a88001064611e4a78858908965bec829964321f6057c02d848709fe0144683806d0c1501463ac95650155006e1b180010dd200e43a28053009a006c0058009005a4af435286a70d1a01145f8859516a20d441918479049e53c411c812109fe4dac07540458bd61a7c95e40398002002c00493a70bde00e402893952db218c201cc0010012002c9d385ef0bb61494237802d0afe1ba40c88363029605742b3909101b245a4b0c91010032195c90d80388033026c00c403981b20c8c45585170bf223cc200849a805b0024000800b1392178c37483630e7e183a005c00900021ba4016800b007209c4131934321b2576c07280ef250a173c0f2804500b2018c1ae86eb041d018e01680392686039413180090002002c13890d92bb64a142e786e901de07940228059050a041436683610e6a0de42ba803480b303144a140458d360fbc0c091850e6900e6005802d0072138c3a540398072002c016935106a2193c1b1801f054e037ca90808e80730004005802d00121ba41b186eb003e01ec15395ed2bb6037c94295210b9e421c06584cd2946106483b400b805a4d440048001274e09ac15380e501be0ca401c800b12da1aaa005c00100124e9c135800b23860574959400b800200249d385e70ace002a01cc0010dd200249d3826b054e03943b68362805b030c00480010dd20d9c02282e500c601641ae827f050e0e1c1c5864f07a6060430b93a700ca57f42fa94c3005a49441f980752746003c428923d0e1e575c230803880eb1494195848b090a04640ac4065a6ce0652031c0450186002400086e900c60194375801f00ea19242fa961311da030c00086e900ca018c03a8649009a007c3758045004e1d2401f82e3061101d60618065003e018c02280012db20024374865b0b2a01d4152808900fa0c3405c80b508ba06040404089803e573c18480b92bfa1cf422e4075803e01d43cb807dabfa0c9c9ee4075803e573c18480bf2bfa24b2032c001008a0d7c06180090dd24e9c29280750c9e0224032921b0256151418493a3001e0c3439280b5098e45bcac588512bd64a12032c0010dd2030c0048525012a0112031c001008a5b64061800913d6018cb0983bf045d018e00080c3008a5b641af86e9001227ac03d864f049e007c2ca858900fa018c91980650802122c247923d07a61a8c1c6856925090196a78819d1416341c688893d00ca342a031c1cb061e0c24166806280fb237c03e830f246600fc247407da3ba2542031c0b9016a00d411c8159088e519a022c0c3001200043748351008a01641ae838707160f4c0c08617274e149443f91f90e260664301860501b2039c88085170d52575c236848f152e3fa2022c00106a2030c00486e900fa196c022864f00c6007c32482e100a6023e00696fa80c7002432d80450186018c90d93a3001e023c2c640638186000403e80090cb6011437485250112193c5a88bf106a20c8cb60800d08662d3472186d9168d011603e80c3008a018c2c4832d0195018e03e8bf10012000402294f10186165400f82e10dd6093c1a883230dd2195406582a508321b349f080cf2df6036c68b860b1a22342c03882570aa6054c522806301f9036e3ac8685010d033e8ee871f0995032e5f894f10b2a007c17086eb049e0d4419181392d8212c459380870c1626ac5078ca119e213bc68789e509263cfa043c1ef0219011603e80010186002437493a70cb614940a5815d0eee17a42f382410112093c01a804511fe23ca03ec00106a2030c00481cb019601f400f80cf077e021cb7d40cf8002002406181cb019601f400f864f06a21ba42ca96fb019e023c8ee90fb001a42cc1c640cfadf6093c1a88e570c6a2b1c7a1877b068a1d62043c64f0dd25b0400690b305b60e3406f8749010e009a03ec64f06a2052c0ae84d7013e026c06c800d220201f2031c0631095032e00480010dd2066403d40c3818600041b1828525820024374864f0196))) (q (q (ReplayFast.packedGroup 6 0x6c3ac80ab021a22cc1a280d0803f00040048363252e50ec374801f2a9621f429680e8803f0004004836302ae051ca1d801f2a96117200fc00d17e20004004929728760a9459394e700360ec46858d112df6539c5938ac70686331c36a884110961abc3478d0e80370244043401980020024a1d929706c6055c37480210af500360048001252e50ec0068363028e055caa581950023584c074400d80020d44004836302ae50ec00c864f001a00240009297003211e4a1d801107621fbc011893d1a0e216441396fb1a16506c563401180021ba40048363028e055c0ca86cf0032193c1a88011252e50ec2c496fb11460244055810d0eb2067436c834508022cc4983847d077613fc34692850ac2121200cc009252e179415280190762257c6508cf10aaa0324663880311f9006600080090bca0a9494b94e728765bec048841701b50046004800106c6055c0a3929728761ba4008864f00260654006c0e30019004e0008009252e0d8c0a3835f0dd21b3c0d085370af649442458485023247ba008c5e5139d003604f80d901ca039c9d591010031002600086e900120e3c0068d87079a549c1af836108fe54941c381df04c6054428d9350801b0004004838f002200340e3857f002614141af9353000e06f2009c0090022003400081c702fa0a841c78013003e06ec145401380020044004800d038e0e3cabd81c9000e0fec9a981bc801b00440008009003e0034009939d04fe0a140aa814311b2146a009c0010dd20024008801f001a004c138838f0052006c0a891c31f6e0e1c4cd83bb005e00f442182eb2da61a742839561008100be191802f0116341a017c47928b2010439189fd261500a600086e90022007c00680132af6236412f40138c36110a006c01f0022000400486e9001a4e7413f8287050a05540a184d9002600a4151800707920b8c01788d326ca0332017c613056900a6000939d02860a1413f838f0dd20e1c2e483d32bfa4d9426085150065004e0048001001a4e740aa801f050e004413f84d902860e3c3ce86e90cae004c151800707924f3431286cf034200a401783e9090d00bea788bf108f248ac26f94590096121c27f92cb068e369a009c009000200349ce8155003e0a1413f80110dd2004c46c802e80270024000800d273a0554a7886e9071e0e1c0a1801129c20fdc5f881a507a6007c143865704e21e7434686210c4e18a40d08029090e0fa4915801309be51640258723068e213a017c143098200cc9289488801b0004004801f00221ba4017804d003605540a18151001a470a026c01f005e0004008800902c64e740a891c30c9a15ea017c01f0022002400086e9003605540a88039005e420a01cd57b23f100be008800100120e3c3748387003e494431e870f286900362f1800d0c1100460008009071e0db4008402d8daa4b12008c00100121ba4008802d0c9e007c86c8263000e4d0c8ba80e501e605d425c890911a500b6008800100120e3c3ce86e9003e43641419343051245d4aed80e501e605d438d838108ba176429986ce80230004004838f0dd20e1cb20838b07a6006c0a881a50022193c016802f04fe26744699367097100be00086e9071e0e2c0d2815506a21142008c0010dd200241c7838b003606940a881552c824fbc1a88011003e0a0c4ce84510506000437486030caa181c26e848701b2039c6ac8516805b07240004011800200241c793ef06a21ba41c5801b034a05440aa879d2c8207841c383d3003e0a0c98f800d133a0044aeb922f09161b14176860b0f7e2a1c3e88a6515362a5c36889c08023002400d815100020e3c3749641003e0a0c4ce8155001a4fbc1c383d3263e09c41c581a50f3a07841dd86030caa1b3c243800b00520fa4008401f80020724004401b80024e74004401588ba1372008c351164e004426f8d0f14c60b02008d4f117e20c8c368870509be01040818722801b18140d0400bad921e92004c00b000254946c39527079a0024374800d025a005400882e71412057c1ae805300360cbc1bc8e9b003e078cb0985cf0b3d007e06e8357061d006e006800b0002549c09680091b0e0054173815f00b6014c0268a0906ba1ba41e6838d28f208b4b09852d0b9e522c2c495410c6618842448077061d0056a929527079a1ba49a8838d28f2584c2e7948b066619a49d485cd0d510036000800b1b0e0024a939525079a1ba41b18265001a0e349a8832f0afe004416e828508825adc01a400daa4a549c1e686e928f204c429685cf291655041429263116e4ea2005c01b0002002400582a1001a00541428881289e00b41ae86e9003e1d140af85cb2c85007e15082a30afe4d942b34015801a0004004800b003600b401796d906be0de400f805905420a8c465801502b1007e000835f06ea5b6415082a30dd20b8c1e1869f101a07cc04293a50b8205640578656801b0004004800b003600b401794550036002c0048001001a584c31b933c801b0004004800b003600b4017800d08f20d4482883230dd2266c5a88bf106be0de4a7885892df6414c22586cd0e8a1cfc0268053090e03fc27f805113550036000835100364144016800b054200242bf93a70ace007c312824f013a026c0068f8b1172227c46283470ab500be37485e313921d1439f82890c1d00b6000800b00360a84004802d06c2) (ReplayFast.packedGroup 6 0x1400b835d0012055c0a38015000250ec37491c323f20e1cafa83d50a5a435c00c91dd2cf6082200cc0010dd200540028009002e055c8fc835d028e50ec8e195f5071615941c383d307aa004caa5800b02b6193c1388057012655d200bc0090026002c00280012876005c13f80bb176e082c112825301be046c1719390802f0004004801500160014a1d86e90c7a091c0cb801701d214b401d80ef01e20f542eb81f4802f091c374844300d601548e1801701de03c40144017ac6e474200ac00900260014000943b1ab200540a38018802b004c0048001000a0a1c37487eb001609c4a1d80150046009c8e881350262075c36786030c0a0a4410080170d6e5bec46786850035008e077934300450056004800106c200140098d5905065664005943b0dd204bc34d838108ba005432a93bd0d9e1404286802f26860dd4aed80ef070900be28686e900be03bc014c3d50d520e342d0967c80471ba40304021a87603a2009c001001250ec002801300461ba4014827f06ba002caa58021025214cc3ee82350ba60452010c0090046056c002802904fe004c00086e911be0d740ab864f2876552c094802124a21b3411a81e9005e047c01e81471202082408e81af009100be3f988d28053004c004802302b6000437488df02ae193c005800504e250ec014891f29ce00ca011c005005e09fc14280010026193c00580092876552c018841b216e008c010403180120004a1d954b000a00bc13f82850026193c3748035097249449de803f24c600c4469403f80120004a1d954b005e001413f86e909720a1401a92510026193c035803da3ba234a01dd0d723a100ce1d8807e805f001400086e90026002c31e81970d9a091c004943b03360034b0981d30886009c06380bc8027001400080092876004c0a3954b00330d7414182870dd21a6c38983c701a6006200bc351004a064c4d8896b12f226d400b89b2802700240008005050e0a0c37495992876066c00981cf026a04c4367802b006600bc06040338dd20834129802f81be4d0c1c68711210100ae000800928761fac0744019822a01ba009c00d26b20052005c00500020024a1d86e90016361c1e69527208254942ac82d903aa072c25c869b087604a432785d1009e0834ae08253002602bc2294013ab82094c00c845e801700040048005001650ec3748013028e055c1ae802b2a9600bc13f80bb0ffe12e4514402f8dd2470c3e1802d8e1e0e1a015c0090026055c0ad814700020014005864f0dd2237c015802901420352014c00500021ba431e91f90a5a00a2015c02b01420014015827f0012004c0ab815b028e0004005864f032a0082015c00100120014005801302ae051c31e8fb7051600ac530401380020024002800b28761ba4009954b003e0ff42d582650ba2075c04b401fa8761ba400f8bb7017601ac10581cf026a094c367955f0236047441595cc803f552c374824700d602cc02a91c30f861c3c0c2838d045a59f2009c00100120014a1d80130142007c06a81d72cfa14d2014c00500020024a1d86e9010615ea00fc0010012001400580130046539c13f82850c9e09c4a1d954b00421b342ed85f1032a031caf491d1004e007c472893d00522564683402983d2263435b95c104a6080408e84ad020e2f6c1d78c20803f07a4327827111ce196435b801f0b11009e8ee967b041900860028001001250ec374810500d215ec01080310b21008e002827f050a00249bc894c8027002400080050016193ca1d86e90c7a091c00993590886066c06381d30f7a02f4b0984a9032a117c3bf801f84a6006608e848e80270004004800500160046123800d833601ac02a8998801750ec3749599050e0a0c2f2800b01ae1b3c0a38133071a04d41ea91d0800b0004374800906c60014a9381ff1b0e080ca92943b0ab2003413b82cf0b460fcc9288157028e0d7c18780992466193c469400d9b0e0b640e585a2800b0044006800100121ba40098005024e02b411f823701760c9c104923d0b4a5732002c009002600143278011001a00041b1929706be1ba446f80192b1a080c1879233007e234c92880268033000437486cf2c2614cc00c4013800a0044006800900020d8c09c929728762fc400f94e70026341c6508d0b004626dc4df95690531008e23c80a7198d004ea73922b17e2021c40c8759015604340ce83af15022f541a384070025007e0568237064e0d5c91e94852b99004e0688be080230024006800500020d8c0ab8147252e1ba4b6c864f032a1b3c00881092c2614cc16883fd11be0062008c00900020d8c0a38157001a5b640ca80050c9e004c0e5810505a208dc3c4400580020024006836302ae051c4ea93630dd209f41f98035000a00444c39297054a1b3c28e84010272007c5ff83af1891007eb11964b005a331a008c001001200341b18157028e27549b186e904fa0fcc01a92970d9e147409c943b0022007a002c5f305a20c340028308803f007c5f88401054a539c055810d0db21bc443088010a821a6472183af17bd007e168825a801b0034004800106c64a5ca1d86e906a2007c327802300521b340c880e92df6173c45892d68053008c0008009252e50ec008402580760092011c00d003e0024000929728762fc45a884792df6006c1d880231a0e25146888d0b12960ba42c3401b97e2)) (q (ReplayFast.packedGroup 5 0x5c00680070dd20f34a1d80672a4e0d8c101801c801b234c32b862b090e522c27685d88007549c0ea8557079a361c13b81cd079207cc18e84f32cca000c2d181d10451002e00080092876552c004800b000a0004374800d0176003c0a38157096e004c09380ad046e0044104832706ae22dc4c74013828e09fc09484b9063a5672008c0bb024e02b411b8209064e48f4a0295cd0b4a1f6a007c00b0012003405d800128761ba41b192c1176e082c13f822504a6037c01b811b2c2a04d49c8801f2e5100360048001000a1ba4008857f001a003c0ab82af025212dc15080130d360d7401692bc8027000400282a10012002c0ad943b27be13d402392bc801f00440068005000215fc004800b28761ba41b083630d36003c296961324c6173c1fc88b72a3615b425990812b620ddc129871b023a004a007c6e900d600ec02a83d50306003a008c001001250ec374801500120004a1d80a300020024a1d86e906c60cd4015824700d600ec02a83d5001f470c1c6400b80020024a1d954b001e002c0048011028e006400080090016003c008943b0145005e3638a308023000400280090dd20d8c0a48285098217ac20d400f80020024a1d954b00020024002800b002e00442bf943b0ffe431c063800f055e0d7409482a109324af416486a50b12112c00d848723ba0076919830e803748f428b80b1061d003e0008009000a002c00b90c7002215fca1d8363050a09fc01a84f70a620604b21905321260234007851110290046acc82870021005e004801726f2236200bc001001250ec074800b002e09fc142800902b6253200bc00100160014004943b0dd20d7c94b8363028e055c15784b70342086429b827d063a494400b85a129120a8c1ba83c927ba1c6c02183570611005e35286a70d3e5abc03c88d30cae121c91e851702260c1a005c009001601cc00b80198012001400088b72c26498c2e78157275e4a14840837706c1005600a80e8802f000437480090016008400ad2970fd6110a005c001001250ecaa5800a802355ec2f1860f267e503a005c01100160036000800500121ba400e81470a6200e41b1400b80020014008857f0012002ca73943b001a0abc09482a1002a22d423c8091008a4af45f8868d1082212cb7d80b7004a1abc6884015854215fc374838102ce571c307400d801200341b140138c4e4954024401180020024010800b82b64a5c3f58010800b0004004943b0dd2001400580131b0e0f34a9390412a4a15640ea935104ca1a6c1c384b904ee0d740bc803524a2193c01388d280270014000800928761ba40098017028e005413f954b025212e49de959c802b) (ReplayFast.packedGroup 1 0x21ba4004943b000a002c6c383cd2a4e41042ab952503aa000c0bc82cf0876130425b863109ee058492883f30aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44134 : (runProg 6 (evenMask 217) (s44134,get4 s44134 0) p44134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h48 h52 h64 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s44134 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7810 u52 52),(R u1 Z4 1)⟩,⟨Z680,Z4973,Z680,Z680⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R Z2586 u52 52),Z6933,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z166,Z3958,Z166,Z166⟩,⟨Z897,(R (R (R Z5108 u48 48) u84 84) u112 112),Z897,Z897⟩,⟨Z1860,(R (R Z5710 u48 48) u112 112),Z1860,Z1860⟩,⟨(R u62 Z2783 62),Z7187,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4532,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5238 u96 96),Z1105,Z1105⟩,⟨Z2042,(R (R Z5838 u48 48) u112 112),Z2042,Z2042⟩,⟨(R u62 Z3192 62),Z7340,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z535,(R Z4830 u96 96),Z535,Z535⟩,⟨Z1385,Z5456,Z1385,Z1385⟩,⟨(R u44 Z2250 44),(R Z6783 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3500,Z7547,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,Z7847,(R u65 Z23 65)⟩,⟨(R u7 Z723 7),Z4996,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R (R Z5606 u96 96) u124 124),Z1754,Z1754⟩,⟨Z2640,Z6983,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4072 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R (R Z5145 u84 84) u120 120),Z958,Z958⟩,⟨Z1902,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1902,Z1902⟩,⟨(R u127 Z2865 127),(R Z7236 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z386,(R (R Z4624 u48 48) u112 112),Z386,Z386⟩,⟨(R u7 Z1146 7),(R (R Z5261 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z5869 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7383,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z561 44),(R Z4881 u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1472,(R (R Z5490 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2334,(R Z6837 u52 52),Z2334,Z2334⟩,⟨Z3527,Z7660,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z779,(R Z5027 u124 124),Z779,Z779⟩,⟨Z1791,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1791,Z1791⟩,⟨Z2660,Z7055,Z2660,Z2660⟩⟩,⟨⟨Z296,Z4232,Z296,Z296⟩,⟨Z1032,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1032,Z1032⟩,⟨Z1951,(R (R Z5769 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u57 Z2942 57),Z7266,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z467,(R Z4712 u120 120),Z467,Z467⟩,⟨Z1193,(R Z5289 u120 120),Z1193,Z1193⟩,⟨Z2161,(R Z6495 u28 28),Z2161,Z2161⟩,⟨Z3375,Z7441,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4913 u84 84),Z599,Z599⟩,⟨Z1559,(R Z5516 u96 96),Z1559,Z1559⟩,⟨(R (R Z2422 u48 48) u63 63),Z6886,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3596,Z7712,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R Z5059 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R (R Z5680 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2740,(R Z7126 u52 52),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),(R Z4432 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R (R Z5215 u48 48) u112 112),Z1074,Z1074⟩,⟨(R u7 Z1993 7),(R (R (R Z5799 u48 48) u112 112) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7292 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4771 u96 96),Z493,Z493⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5418 u96 96),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2226,Z6726,Z2226,Z2226⟩,⟨Z3430,Z7478,Z3430,Z3430⟩⟩,⟨⟨Z646,(R Z4935 u124 124),Z646,Z646⟩,⟨(R (R Z1631 u28 28) u64 64),Z5547,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z6905,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R (R Z7757 u28 28) u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,Z7820,(R u1 Z10 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4979 u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1735,(R Z5582 u124 124),Z1735,Z1735⟩,⟨(R (R Z2607 u118 118) u122 122),Z6939,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z189,Z3984,Z189,Z189⟩,⟨(R u90 Z910 90),(R (R Z5117 u84 84) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1867,(R (R Z5718 u48 48) u112 112),Z1867,Z1867⟩,⟨(R u62 Z2790 62),Z7195,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4561 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5242 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2054 u48 48),(R (R (R Z5844 u48 48) u112 112) u120 120),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u128 (R u127 Z3243 127) 128),Z7348,(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨Z543,Z4838,Z543,Z543⟩,⟨(R Z1390 u89 89),(R Z5462 u124 124),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u44 Z2257 44),Z6795,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3506,(R Z7586 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z739 71),Z5003,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,(R Z5613 u96 96),Z1758,Z1758⟩,⟨Z2645,(R (R Z6999 u28 28) u52 52),Z2645,Z2645⟩⟩,⟨⟨Z269,(R Z4112 u120 120),Z269,Z269⟩,⟨(R Z967 u84 84),(R Z5151 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5741 u124 124),Z1911,Z1911⟩,⟨(R Z2874 u120 120),Z7241,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4651 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5265 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6031,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7398,Z3333,Z3333⟩⟩,⟨⟨Z577,(R (R (R Z4886 u48 48) u112 112) u120 120),Z577,Z577⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5496 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6857,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3534,Z7672,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z785,(R (R Z5036 u48 48) u112 112),Z785,Z785⟩,⟨Z1797,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),Z1797,Z1797⟩,⟨Z2664,Z7069,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z305 7),(R Z4248 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1050,(R Z5178 u84 84),Z1050,Z1050⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5776 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,Z4737,Z473,Z473⟩,⟨Z1203,(R (R Z5294 u48 48) u112 112),Z1203,Z1203⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6527 u52 52),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3385,Z7454,Z3385,Z3385⟩⟩,⟨⟨Z620,Z4922,Z620,Z620⟩,⟨(R Z1579 u63 63),Z5526,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6890,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3611,Z7717,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1829 44),(R (R Z5689 u48 48) u112 112),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2758,Z7146,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R Z4456 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1078,(R Z5222 u96 96),Z1078,Z1078⟩,⟨(R u71 Z2007 71),(R (R Z5817 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7298,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z514,(R Z4781 u120 120),Z514,Z514⟩,⟨Z1352,Z5426,Z1352,Z1352⟩,⟨Z2233,Z6743,Z2233,Z2233⟩,⟨Z3446,Z7487,Z3446,Z3446⟩⟩,⟨⟨Z651,Z4955,Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z5557 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6911,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R (R Z7768 u28 28) u52 52),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7825 u52 52),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),(R Z4983 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z5594 u96 96),Z1743,Z1743⟩,⟨(R (R Z2612 u118 118) u122 122),Z6945,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z194,Z4014,Z194,Z194⟩,⟨Z924,(R (R (R Z5125 u84 84) u96 96) u124 124),Z924,Z924⟩,⟨Z1871,(R (R Z5725 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2828,Z7201,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),(R Z4578 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5251 u48 48) u112 112),Z1129,Z1129⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3247 127) 128),Z7365,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z547,(R (R Z4852 u48 48) u112 112),Z547,Z547⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5475,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R u44 Z2267 44) u48 48),(R Z6808 u28 28),(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,⟨Z3512,(R Z7610 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z746 71),(R Z5009 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1763,Z1763⟩,⟨Z2649,(R Z7020 u52 52),Z2649,Z2649⟩⟩,⟨⟨Z287,(R Z4144 u84 84),Z287,Z287⟩,⟨Z973,(R (R Z5162 u84 84) u120 120),Z973,Z973⟩,⟨Z1922,(R Z5748 u124 124),Z1922,Z1922⟩,⟨(R Z2902 u64 64),(R Z7246 u52 52),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4658 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5273,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z6163 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R Z7421 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z584,(R Z4896 u124 124),Z584,Z584⟩,⟨(R u62 Z1509 62),(R Z5504 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),Z6866,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,(R Z7692 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5040 u48 48) u112 112) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1813,(R (R Z5645 u96 96) u124 124),Z1813,Z1813⟩,⟨(R (R Z2715 u84 84) u120 120),Z7075,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4372 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R (R Z5188 u84 84) u124 124),Z1056,Z1056⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5784 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7278,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z480 90),Z4742,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5299,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2193 44),Z6653,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3412,Z7463,Z3412,Z3412⟩⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨(R u127 Z1595 127),(R Z5530 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2440,Z6894,Z2440,Z2440⟩,⟨Z3616,(R Z7732 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z153,Z3874,Z153,Z153⟩,⟨Z864,(R Z5069 u84 84),Z864,Z864⟩,⟨Z1845,Z5694,Z1845,Z1845⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7156 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4487 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R (R Z5228 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7304,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,(R Z4813 u96 96),Z519,Z519⟩,⟨(R Z1364 u28 28),(R (R (R Z5436 u48 48) u96 96) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2237 u108 108),(R Z6754 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3456,(R Z7499 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z656,(R Z4964 u124 124),Z656,Z656⟩,⟨(R u65 Z1694 65),Z5562,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7781,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,Z7834,(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R Z4987 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5600 u96 96),Z1750,Z1750⟩,⟨Z2632,Z6975,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4028,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,(R Z5134 u84 84),Z940,Z940⟩,⟨Z1895,(R (R Z5732 u48 48) u112 112),Z1895,Z1895⟩,⟨(R Z2849 u63 63),Z7216,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4596 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5255 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5858 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u127 Z3257 127),Z7377,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4861 u48 48) u112 112),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1461,(R Z5485 u120 120),Z1461,Z1461⟩,⟨Z2313,Z6822,Z2313,Z2313⟩,⟨Z3521,Z7634,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,Z5017,Z754,Z754⟩,⟨Z1787,(R Z5626 u96 96),Z1787,Z1787⟩,⟨Z2656,Z7030,Z2656,Z2656⟩⟩,⟨⟨Z292,(R Z4204 u96 96),Z292,Z292⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5167 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1928,(R Z5759 u124 124),Z1928,Z1928⟩,⟨(R u57 Z2938 57),(R Z7256 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z440,(R (R (R Z4666 u48 48) u112 112) u124 124),Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z5282 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6405,Z2136,Z2136⟩,⟨Z3357,Z7435,Z3357,Z3357⟩⟩,⟨⟨(R Z595 u108 108),(R Z4907 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u62 Z1520 62),(R Z5512 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),(R Z6876 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3589,(R Z7703 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),(R Z5048 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R (R Z5656 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2719,(R Z7116 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4412 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,Z5210,Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R Z5794 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z7285 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4754 u84 84),Z484,Z484⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5305 u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2200,Z6720,Z2200,Z2200⟩,⟨Z3424,(R Z7472 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z635,Z4931,Z635,Z635⟩,⟨Z1614,(R Z5539 u120 120),Z1614,Z1614⟩,⟨(R Z2449 u112 112),(R Z6899 u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3632,(R (R Z7746 u28 28) u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R Z885 u26 26),(R Z5097 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1851,(R Z5702 u120 120),Z1851,Z1851⟩,⟨(R u62 Z2774 62),(R Z7172 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4525 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1100,(R Z5233 u124 124),Z1100,Z1100⟩,⟨(R u71 Z2022 71),(R Z5829 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3181 62),Z7332,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z525,(R Z4824 u124 124),Z525,Z525⟩,⟨Z1375,(R (R Z5441 u96 96) u124 124),Z1375,Z1375⟩,⟨Z2241,Z6772,Z2241,Z2241⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨Z669,Z4969,Z669,Z669⟩,⟨(R u65 Z1701 65),(R (R Z5567 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z6926,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3691,(R Z7801 u52 52),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7811,(R u1 Z5 1)⟩,⟨Z683,Z4975,Z683,Z683⟩,⟨Z1724,(R Z5574 u120 120),Z1724,Z1724⟩,⟨Z2590,Z6934,Z2590,Z2590⟩⟩,⟨⟨Z178,Z3974,Z178,Z178⟩,⟨(R u90 Z899 90),(R Z5111 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1863,Z5713,Z1863,Z1863⟩,⟨(R u62 Z2786 62),Z7191,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4540,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5239 u96 96),Z1108,Z1108⟩,⟨Z2046,(R (R Z5839 u48 48) u112 112),Z2046,Z2046⟩,⟨(R u62 Z3193 62),(R Z7341 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z538,(R (R (R Z4831 u48 48) u96 96) u112 112),Z538,Z538⟩,⟨Z1386,(R (R Z5457 u48 48) u112 112),Z1386,Z1386⟩,⟨(R u44 Z2251 44),Z6786,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3501,(R Z7566 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7848 u52 52),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),Z4997,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1755,Z1755⟩,⟨Z2642,Z6985,Z2642,Z2642⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨Z961,(R (R Z5146 u84 84) u124 124),Z961,Z961⟩,⟨Z1903,Z5738,Z1903,Z1903⟩,⟨(R u127 Z2866 127),Z7237,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z387,(R Z4644 u124 124),Z387,Z387⟩,⟨(R u7 Z1148 7),Z5262,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z7389,Z3322,Z3322⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4883 u48 48) u112 112),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1487,(R (R (R Z5491 u48 48) u112 112) u120 120),Z1487,Z1487⟩,⟨Z2336,(R (R Z6846 u28 28) u52 52),Z2336,Z2336⟩,⟨Z3528,(R Z7665 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z780 u48 48),(R (R Z5029 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1793,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1793,Z1793⟩,⟨Z2661,Z7056,Z2661,Z2661⟩⟩,⟨⟨Z298,Z4240,Z298,Z298⟩,⟨Z1044,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1044,Z1044⟩,⟨Z1954,(R (R Z5770 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u57 Z2943 57),Z7267,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4716 u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1195,(R Z5290 u124 124),Z1195,Z1195⟩,⟨Z2171,Z6503,Z2171,Z2171⟩,⟨Z3380,(R Z7442 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z605,(R (R (R Z4914 u48 48) u84 84) u112 112),Z605,Z605⟩,⟨Z1574,(R (R Z5518 u96 96) u120 120),Z1574,Z1574⟩,⟨(R Z2423 u48 48),Z6887,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3606,Z7713,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z5060 u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1823 44),(R Z5685 u124 124),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2741,Z7140,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z324 71),(R Z4440 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,Z5216,Z1075,Z1075⟩,⟨(R u7 Z1995 7),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z7294,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,Z4773,Z499,Z499⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5421,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2228,(R Z6729 u52 52),Z2228,Z2228⟩,⟨Z3441,Z7480,Z3441,Z3441⟩⟩,⟨⟨Z647,Z4952,Z647,Z647⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5549 u124 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6906,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R (R Z7761 u28 28) u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7821 u52 52),(R u1 Z12 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4980 u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1739,(R (R Z5584 u120 120) u124 124),Z1739,Z1739⟩,⟨(R (R Z2608 u118 118) u122 122),Z6940,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),Z3996,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z913 u84 84),(R (R Z5118 u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u108 108),Z5721,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2792 62),Z7197,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4562 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5243 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2055 u48 48),(R (R (R Z5845 u48 48) u112 112) u124 124),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7351 u52 52),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z544,(R (R Z4842 u48 48) u112 112),Z544,Z544⟩,⟨(R Z1391 u89 89),(R (R Z5466 u48 48) u112 112),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u44 Z2258 44),(R Z6796 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3508,Z7587,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z740 71),Z5004,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,(R (R Z5614 u96 96) u120 120),Z1760,Z1760⟩,⟨Z2646,(R Z7007 u52 52),Z2646,Z2646⟩⟩,⟨⟨Z270,(R Z4116 u124 124),Z270,Z270⟩,⟨(R Z968 u84 84),(R (R Z5154 u84 84) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,(R Z5744 u120 120),Z1914,Z1914⟩,⟨Z2888,Z7242,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4652 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z5266 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6041,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,Z7400,Z3335,Z3335⟩⟩,⟨⟨Z578,(R (R (R Z4887 u48 48) u112 112) u124 124),Z578,Z578⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5497 u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6858,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7673,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z795,(R (R Z5037 u48 48) u112 112),Z795,Z795⟩,⟨Z1799,(R (R Z5640 u96 96) u120 120),Z1799,Z1799⟩,⟨Z2665,Z7070,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4341 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R (R Z5180 u84 84) u120 120),Z1051,Z1051⟩,⟨(R Z1973 u118 118),(R Z5777 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4738 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1205,(R (R (R Z5295 u48 48) u112 112) u120 120),Z1205,Z1205⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6561 u28 28) u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3386,(R Z7459 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4923,Z621,Z621⟩,⟨Z1591,Z5527,Z1591,Z1591⟩,⟨(R Z2427 u63 63),(R Z6891 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3613,(R Z7721 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),(R Z5064 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R (R Z5690 u48 48) u112 112) u120 120),Z1831,Z1831⟩,⟨Z2761,Z7147,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4464 u96 96) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5223,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R (R Z5818 u48 48) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),Z7299,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,(R Z4782 u124 124),Z515,Z515⟩,⟨Z1358,(R Z5429 u124 124),Z1358,Z1358⟩,⟨Z2234,(R Z6746 u52 52),Z2234,Z2234⟩,⟨Z3447,(R Z7488 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z652,Z4958,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5559 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6912,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7771,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7826,(R u1 Z16 1)⟩,⟨(R u7 Z710 7),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R Z5595 u96 96) u120 120),Z1744,Z1744⟩,⟨Z2613,(R Z6957 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4020,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,(R Z5129 u84 84),Z926,Z926⟩,⟨Z1879,Z5728,Z1879,Z1879⟩,⟨Z2829,Z7203,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4593 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5252,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u112 112),(R Z5854 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u127 Z3254 127),Z7370,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z548,Z4853,Z548,Z548⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3515,Z7613,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),(R Z5010 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R Z5622 u96 96) u120 120),Z1765,Z1765⟩,⟨Z2651,Z7021,Z2651,Z2651⟩⟩,⟨⟨Z288,(R (R (R Z4162 u48 48) u84 84) u112 112),Z288,Z288⟩,⟨Z976,(R (R Z5163 u84 84) u124 124),Z976,Z976⟩,⟨Z1923,(R (R Z5750 u120 120) u124 124),Z1923,Z1923⟩,⟨(R (R Z2904 u52 52) u64 64),Z7247,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4660 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5274 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6305,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z7423,Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z4899 u124 124),Z586,Z586⟩,⟨(R u62 Z1510 62),(R (R Z5506 u120 120) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),(R Z6867 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,(R (R Z7695 u28 28) u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5043,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1814,(R (R Z5648 u96 96) u124 124),Z1814,Z1814⟩,⟨(R (R Z2716 u84 84) u124 124),Z7077,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z315 7),Z4392,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1058,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1058,Z1058⟩,⟨Z1977,(R (R Z5786 u120 120) u124 124),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7281 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z481,Z4743,Z481,Z481⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5300 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2194 44),Z6713,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3413,(R Z7466 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z629,Z4928,Z629,Z629⟩,⟨(R u127 Z1597 127),Z5534,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2443 127),Z6895,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3618,(R (R Z7739 u28 28) u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,⟨Z868,(R (R Z5070 u84 84) u120 120),Z868,Z868⟩,⟨Z1847,(R Z5695 u120 120),Z1847,Z1847⟩,⟨(R (R Z2769 u118 118) u125 125),Z7157,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4488 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1087,Z5229,Z1087,Z1087⟩,⟨(R u71 Z2018 71),Z5824,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7305 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z520,Z4818,Z520,Z520⟩,⟨(R Z1365 u28 28),(R Z5437 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2238 u108 108),Z6757,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3458,Z7505,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4966 u96 96),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5563 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3677,(R Z7785 u52 52),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R Z7835 u52 52),(R u65 Z20 65)⟩,⟨(R u7 Z719 7),(R (R Z4988 u96 96) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1751,Z1751⟩,⟨Z2633,Z6976,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4036,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z942,(R (R Z5135 u84 84) u120 120),Z942,Z942⟩,⟨Z1897,(R (R Z5733 u48 48) u112 112),Z1897,Z1897⟩,⟨(R Z2850 u63 63),Z7220,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4621 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5256 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5860 u120 120) u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7378,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4869 u48 48) u112 112),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1464,(R Z5486 u124 124),Z1464,Z1464⟩,⟨Z2318,(R Z6827 u52 52),Z2318,Z2318⟩,⟨Z3522,Z7636,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R Z5019 u124 124),Z758,Z758⟩,⟨Z1788,(R Z5627 u96 96),Z1788,Z1788⟩,⟨Z2657,(R Z7036 u52 52),Z2657,Z2657⟩⟩,⟨⟨Z293,Z4212,Z293,Z293⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5168 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1931,(R (R Z5761 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R Z7263 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4667 u48 48) u112 112) u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1177,(R (R Z5285 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2145,Z6407,Z2145,Z2145⟩,⟨Z3359,Z7436,Z3359,Z3359⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4908 u84 84) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1553,(R Z5513 u96 96),Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R Z6883 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3591,Z7705,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z817 1),(R Z5049 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R Z5665 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2729,Z7119,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z319 71),(R Z4416 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z5211,Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R (R Z5796 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z7286,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4755 u84 84) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u57 Z1248 57),(R Z5307 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,Z6723,Z2206,Z2206⟩,⟨Z3425,Z7473,Z3425,Z3425⟩⟩,⟨⟨Z637,Z4932,Z637,Z637⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5540 u124 124),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,⟨Z3633,(R Z7749 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,⟨Z887,(R (R Z5100 u84 84) u124 124),Z887,Z887⟩,⟨Z1854,(R Z5703 u124 124),Z1854,Z1854⟩,⟨(R u62 Z2777 62),Z7173,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4526 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1101,(R Z5235 u96 96),Z1101,Z1101⟩,⟨(R u71 Z2023 71),(R Z5830 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3182 62),(R Z7333 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z526,(R Z4826 u96 96),Z526,Z526⟩,⟨Z1376,Z5445,Z1376,Z1376⟩,⟨(R u44 Z2244 44),Z6779,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3472,(R Z7520 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z675,Z4970,Z675,Z675⟩,⟨(R u65 Z1703 65),(R (R Z5568 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6927,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3692,Z7802,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R Z7817 u52 52),(R u1 Z6 1)⟩,⟨(R Z699 u94 94),(R Z4976 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,(R Z5575 u124 124),Z1726,Z1726⟩,⟨Z2596,Z6935,Z2596,Z2596⟩⟩,⟨⟨Z185,Z3976,Z185,Z185⟩,⟨(R u90 Z907 90),(R (R Z5113 u84 84) u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1865 u108 108),(R Z5714 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2787 62),(R Z7192 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4548 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R (R (R Z5240 u48 48) u96 96) u112 112),Z1114,Z1114⟩,⟨(R Z2052 u48 48),(R (R (R Z5840 u48 48) u112 112) u120 120),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7342,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z540,(R Z4832 u96 96),Z540,Z540⟩,⟨Z1387,Z5458,Z1387,Z1387⟩,⟨(R u44 Z2252 44),(R Z6791 u52 52),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),(R Z5000 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R Z5611 u96 96),Z1756,Z1756⟩,⟨Z2643,Z6986,Z2643,Z2643⟩⟩,⟨⟨Z267,(R (R Z4093 u48 48) u112 112),Z267,Z267⟩,⟨(R Z964 u84 84),(R Z5149 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨(R u127 Z2868 127),Z7239,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4649 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5263,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z6023 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,(R Z7390 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z574,(R (R Z4884 u48 48) u112 112),Z574,Z574⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z5492 u48 48) u112 112) u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,⟨Z3530,Z7668,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z782 u48 48),(R Z5033 u120 120),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1794,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1794,Z1794⟩,⟨Z2662,Z7060,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z302 7),(R Z4244 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),Z1046,Z1046⟩,⟨Z1957,(R (R (R Z5771 u48 48) u112 112) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7270 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z470,(R (R Z4724 u120 120) u124 124),Z470,Z470⟩,⟨Z1197,(R (R Z5292 u48 48) u112 112),Z1197,Z1197⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6513,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3382,Z7443,Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R Z4918 u84 84) u120 120),Z609,Z609⟩,⟨(R Z1577 u63 63),(R (R Z5519 u96 96) u124 124),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2424 u48 48) u63 63),Z6888,(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,⟨Z3609,Z7715,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),(R Z5061 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R (R Z5687 u48 48) u112 112),Z1825,Z1825⟩,⟨Z2744,(R Z7143 u52 52),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5219 u120 120),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5809 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7295,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z503,(R (R Z4777 u48 48) u112 112),Z503,Z503⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5423,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2230,Z6737,Z2230,Z2230⟩,⟨Z3443,(R Z7481 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z649,(R Z4953 u96 96),Z649,Z649⟩,⟨Z1659,Z5551,Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6909,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,(R Z7762 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,Z7822,(R u1 Z13 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4981 u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1740,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1740,Z1740⟩,⟨(R Z2610 u122 122),Z6941,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z191 u84 84),Z4008,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z917,(R (R Z5119 u84 84) u96 96),Z917,Z917⟩,⟨(R Z1869 u108 108),(R Z5722 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2825,Z7199,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4563 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5244 u96 96) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2057,(R (R (R Z5847 u48 48) u112 112) u120 120),Z2057,Z2057⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z7357 u28 28),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z545,Z4850,Z545,Z545⟩,⟨(R Z1393 u89 89),(R Z5471 u124 124),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u44 Z2262 44),Z6799,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3509,(R (R Z7595 u28 28) u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),(R (R Z5005 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R (R Z5615 u96 96) u124 124),Z1761,Z1761⟩,⟨Z2647,Z7009,Z2647,Z2647⟩⟩,⟨⟨Z271,(R Z4124 u84 84),Z271,Z271⟩,⟨Z969,(R (R Z5155 u84 84) u124 124),Z969,Z969⟩,⟨Z1919,(R Z5745 u124 124),Z1919,Z1919⟩,⟨(R (R Z2899 u52 52) u64 64),Z7243,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4654 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5268,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z6043,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,Z7412,Z3339,Z3339⟩⟩,⟨⟨Z580,(R Z4891 u120 120),Z580,Z580⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5500 u120 120),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6861 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3547,(R Z7680 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z805 u96 96),(R (R Z5038 u48 48) u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1805,(R (R Z5641 u96 96) u124 124),Z1805,Z1805⟩,⟨Z2695,Z7071,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4342 u48 48) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1053,(R (R Z5181 u84 84) u124 124),Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5781 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7276 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z478 90),Z4739,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1207,(R (R (R Z5296 u48 48) u112 112) u124 124),Z1207,Z1207⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z6563 u28 28) u52 52),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3388,Z7461,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4924 u96 96),Z625,Z625⟩,⟨(R u127 Z1592 127),Z5528,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2438,Z6892,Z2438,Z2438⟩,⟨Z3614,(R Z7725 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1833 44),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2764,(R Z7150 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),Z4469,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1080,Z5224,Z1080,Z1080⟩,⟨(R u71 Z2012 71),(R (R Z5819 u48 48) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z517,(R (R Z4806 u48 48) u112 112),Z517,Z517⟩,⟨Z1359,(R Z5432 u96 96),Z1359,Z1359⟩,⟨Z2235,Z6750,Z2235,Z2235⟩,⟨Z3449,(R Z7491 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z653,(R (R Z4959 u48 48) u112 112),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5560,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6915 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7777,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,Z7831,(R u1 Z17 1)⟩,⟨(R u7 Z713 7),(R Z4985 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R (R Z5596 u96 96) u124 124),Z1746,Z1746⟩,⟨Z2629,Z6960,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4022 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R (R (R Z5131 u48 48) u84 84) u112 112),Z935,Z935⟩,⟨Z1893,(R Z5729 u120 120),Z1893,Z1893⟩,⟨Z2832,Z7204,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4594 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5253,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u120 120),(R Z5855 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3255 127),Z7372,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4856 u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1455,(R Z5479 u124 124),Z1455,Z1455⟩,⟨Z2304,(R Z6816 u52 52),Z2304,Z2304⟩,⟨Z3517,(R Z7616 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z749 71),Z5013,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R (R Z5623 u96 96) u124 124),Z1771,Z1771⟩,⟨Z2652,Z7028,Z2652,Z2652⟩⟩,⟨⟨Z289,(R Z4172 u84 84),Z289,Z289⟩,⟨Z982,(R (R (R Z5165 u48 48) u84 84) u112 112),Z982,Z982⟩,⟨Z1924,(R (R Z5754 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z7250 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4662 u48 48) u112 112) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5275 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6307,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z7432 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z589,(R (R Z4901 u120 120) u124 124),Z589,Z589⟩,⟨(R u62 Z1515 62),(R Z5509 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),Z6869,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3577,(R Z7696 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5044 u120 120),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1815,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1815,Z1815⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7080 u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4394 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1062,Z5208,Z1062,Z1062⟩,⟨(R u7 Z1981 7),(R (R Z5789 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7282,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4744 u48 48) u112 112),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5301 u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u44 Z2196 44),Z6717,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3415,Z7467,Z3415,Z3415⟩⟩,⟨⟨Z631,Z4929,Z631,Z631⟩,⟨(R u127 Z1598 127),(R (R Z5535 u48 48) u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2444 127),Z6896,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3619,(R Z7740 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3876,Z158,Z158⟩,⟨Z877,(R (R Z5071 u84 84) u124 124),Z877,Z877⟩,⟨Z1848,(R Z5696 u124 124),Z1848,Z1848⟩,⟨(R (R Z2770 u118 118) u125 125),Z7158,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4516,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5230,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5825 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7306,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z522,(R (R Z4819 u48 48) u112 112),Z522,Z522⟩,⟨Z1372,(R Z5438 u96 96),Z1372,Z1372⟩,⟨(R Z2239 u108 108),Z6759,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3469,(R Z7510 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z663,Z4967,Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5564 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z6924,Z2556,Z2556⟩,⟨Z3689,(R Z7789 u52 52),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7836,(R u65 Z21 65)⟩,⟨(R u7 Z720 7),(R (R Z4989 u96 96) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5602 u96 96),Z1752,Z1752⟩,⟨(R Z2635 u52 52),(R Z6980 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4044 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R (R (R Z5141 u48 48) u84 84) u112 112),Z943,Z943⟩,⟨Z1899,(R (R Z5734 u48 48) u112 112),Z1899,Z1899⟩,⟨(R Z2851 u63 63),Z7227,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4622 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5258,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5864 u124 124),Z2083,Z2083⟩,⟨Z3318,(R Z7381 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4874 u124 124),Z557,Z557⟩,⟨Z1469,(R (R Z5488 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2320,(R Z6829 u28 28),Z2320,Z2320⟩,⟨Z3524,(R Z7641 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z770,(R (R Z5022 u48 48) u112 112),Z770,Z770⟩,⟨Z1789,(R (R Z5629 u96 96) u120 120),Z1789,Z1789⟩,⟨Z2658,Z7042,Z2658,Z2658⟩⟩,⟨⟨Z294,Z4214,Z294,Z294⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5170 u84 84) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1937,(R Z5766 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z7264,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,(R (R (R Z4668 u48 48) u112 112) u124 124),Z462,Z462⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨(R u44 Z2147 44),(R Z6443 u52 52),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3372,Z7437,Z3372,Z3372⟩⟩,⟨⟨(R Z597 u108 108),(R Z4909 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1554,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1554,Z1554⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,⟨Z3593,Z7707,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z823 1),(R Z5052 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨Z2735,Z7121,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4428 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,Z5212,Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R (R Z5797 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R Z7290 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1328 90),(R Z5308 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2207,Z6724,Z2207,Z2207⟩,⟨Z3427,Z7474,Z3427,Z3427⟩⟩,⟨⟨Z641,Z4933,Z641,Z641⟩,⟨(R (R Z1629 u28 28) u64 64),Z5543,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6902,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R (R Z7752 u28 28) u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨(R Z888 u26 26),(R (R Z5102 u84 84) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1856,(R (R Z5705 u120 120) u124 124),Z1856,Z1856⟩,⟨(R u62 Z2780 62),Z7179,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4527 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1102,(R Z5236 u96 96),Z1102,Z1102⟩,⟨Z2024,(R Z5833 u124 124),Z2024,Z2024⟩,⟨(R u62 Z3183 62),Z7336,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z529,(R Z4827 u96 96),Z529,Z529⟩,⟨Z1377,(R (R Z5447 u48 48) u112 112),Z1377,Z1377⟩,⟨(R u44 Z2245 44),Z6780,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3489,(R (R Z7529 u28 28) u52 52),Z3489,Z3489⟩⟩,⟨⟨Z678,Z4971,Z678,Z678⟩,⟨(R u65 Z1704 65),(R (R (R Z5569 u48 48) u112 112) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),(R Z6930 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3694,(R Z7806 u52 52),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7818,(R u1 Z7 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4977 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,(R Z5579 u124 124),Z1729,Z1729⟩,⟨Z2602,Z6938,Z2602,Z2602⟩⟩,⟨⟨(R Z188 u84 84),(R Z3978 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z908 90),(R (R Z5115 u84 84) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1866 u108 108),(R Z5715 u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2789 62),Z7193,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4560,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R Z5241 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,(R (R (R Z5841 u48 48) u112 112) u124 124),Z2053,Z2053⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7346,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z541,(R (R Z4836 u96 96) u124 124),Z541,Z541⟩,⟨(R Z1389 u89 89),(R Z5461 u120 120),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u44 Z2256 44),Z6794,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3505,Z7581,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z736 71),Z5002,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R Z5612 u96 96),Z1757,Z1757⟩,⟨Z2644,(R Z6990 u52 52),Z2644,Z2644⟩⟩,⟨⟨Z268,(R (R Z4095 u48 48) u112 112),Z268,Z268⟩,⟨(R Z966 u84 84),(R (R (R Z5150 u48 48) u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1909,(R Z5740 u120 120),Z1909,Z1909⟩,⟨(R u127 Z2869 127),Z7240,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4650 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5264,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6029,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7391,Z3328,Z3328⟩⟩,⟨⟨Z575,(R (R Z4885 u48 48) u112 112),Z575,Z575⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5494,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3531,(R Z7671 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z783 u48 48),(R Z5034 u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1796,(R (R (R (R Z5635 u48 48) u96 96) u112 112) u120 120),Z1796,Z1796⟩,⟨Z2663,Z7063,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),(R Z4245 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z1049,Z1049⟩,⟨Z1963,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1963,Z1963⟩,⟨(R u57 Z2948 57),Z7271,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4734,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1200,(R (R Z5293 u48 48) u112 112),Z1200,Z1200⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6525 u52 52),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3384,(R (R Z7451 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z615,(R (R Z4919 u84 84) u124 124),Z615,Z615⟩,⟨(R Z1578 u63 63),(R (R Z5525 u48 48) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6889,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3610,(R Z7716 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),(R Z5062 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1827 44),(R (R Z5688 u48 48) u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2757,Z7145,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5220 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5814 u120 120) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7296,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨Z1341,(R (R Z5424 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2232,Z6741,Z2232,Z2232⟩,⟨Z3445,Z7482,Z3445,Z3445⟩⟩,⟨⟨Z650,Z4954,Z650,Z650⟩,⟨(R u1 Z1663 1),(R (R Z5552 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7767 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7824,(R u1 Z14 1)⟩,⟨Z705,(R Z4982 u96 96),Z705,Z705⟩,⟨Z1741,(R Z5592 u96 96),Z1741,Z1741⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6944 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z192 u84 84),Z4010,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z922,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z922,Z922⟩,⟨(R Z1870 u108 108),(R Z5723 u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2826,(R Z7200 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4564 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5245 u96 96) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2069,(R (R (R Z5848 u48 48) u112 112) u124 124),Z2069,Z2069⟩,⟨(R u128 (R u127 Z3246 127) 128),(R (R Z7360 u28 28) u52 52),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z546,Z4851,Z546,Z546⟩,⟨(R u90 Z1423 90),(R (R Z5474 u48 48) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z6804 u52 52),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3510,Z7605,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z5008,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R Z5617 u96 96),Z1762,Z1762⟩,⟨Z2648,Z7017,Z2648,Z2648⟩⟩,⟨⟨Z286,(R Z4131 u84 84),Z286,Z286⟩,⟨Z971,(R (R (R Z5158 u48 48) u84 84) u112 112),Z971,Z971⟩,⟨Z1920,(R Z5747 u120 120),Z1920,Z1920⟩,⟨(R (R Z2900 u52 52) u64 64),Z7245,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4655 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z5270 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6127,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z7416,Z3341,Z3341⟩⟩,⟨⟨Z583,(R Z4892 u124 124),Z583,Z583⟩,⟨(R u62 Z1504 62),(R Z5501 u124 124),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2347 u125 125),Z6863,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R Z7689 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R (R Z5039 u48 48) u112 112) u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1808,(R (R Z5644 u96 96) u120 120),Z1808,Z1808⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7074,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4344 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R (R Z5185 u84 84) u124 124),Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5783 u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7277,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z479,Z4740,Z479,Z479⟩,⟨(R (R Z1229 u84 84) u96 96),Z5298,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2189,(R Z6623 u52 52),Z2189,Z2189⟩,⟨Z3390,Z7462,Z3390,Z3390⟩⟩,⟨⟨Z626,Z4926,Z626,Z626⟩,⟨(R u127 Z1594 127),(R Z5529 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2439 127),Z6893,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3615,Z7726,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R Z859 u89 89),(R Z5067 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u44 Z1836 44),Z5693,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7153,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4486 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1081,Z5227,Z1081,Z1081⟩,⟨(R u71 Z2013 71),(R (R (R Z5820 u48 48) u112 112) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),Z7302,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,(R Z4811 u124 124),Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z5434 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2236 u108 108),Z6753,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩,⟨⟨Z654,(R Z4963 u120 120),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6916,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7780 u52 52),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7832 u52 52),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R Z4986 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,(R Z5599 u96 96),Z1749,Z1749⟩,⟨Z2630,(R Z6969 u52 52),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4024 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R Z5133 u84 84),Z938,Z938⟩,⟨Z1894,(R Z5730 u124 124),Z1894,Z1894⟩,⟨Z2848,Z7208,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4595 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5254,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5857 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u127 Z3256 127),Z7376,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z551,(R Z4857 u124 124),Z551,Z551⟩,⟨Z1458,(R (R Z5481 u48 48) u112 112),Z1458,Z1458⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,⟨Z3519,(R Z7632 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨(R u71 Z751 71),(R (R Z5014 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1773,Z1773⟩,⟨Z2655,(R Z7029 u52 52),Z2655,Z2655⟩⟩,⟨⟨Z291,(R Z4176 u84 84),Z291,Z291⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5166 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1925,Z5757,Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4665 u48 48) u112 112) u124 124),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1174 71),(R (R Z5278 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,(R Z6341 u52 52),Z2131,Z2131⟩,⟨Z3355,(R Z7434 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z594 u108 108),(R Z4904 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u62 Z1516 62),(R Z5511 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2365 62),(R Z6872 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3579,Z7698,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,(R Z5045 u124 124),Z811,Z811⟩,⟨Z1816,Z5655,Z1816,Z1816⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7105 u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),Z4408,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R Z5209 u96 96),Z1064,Z1064⟩,⟨(R u7 Z1984 7),Z5791,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7284,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z483 90),(R Z4749 u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5304 u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2198 44),Z6719,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3422,Z7469,Z3422,Z3422⟩⟩,⟨⟨Z632,(R (R Z4930 u48 48) u112 112),Z632,Z632⟩,⟨(R Z1600 u96 96),Z5536,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2446 127),Z6898,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z883,(R (R (R Z5095 u48 48) u84 84) u112 112),Z883,Z883⟩,⟨Z1850,(R Z5700 u124 124),Z1850,Z1850⟩,⟨(R Z2771 u125 125),(R Z7165 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,Z4524,Z334,Z334⟩,⟨Z1098,(R Z5232 u120 120),Z1098,Z1098⟩,⟨(R u71 Z2021 71),(R Z5826 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7313,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z523,Z4821,Z523,Z523⟩,⟨Z1373,(R (R Z5440 u96 96) u120 120),Z1373,Z1373⟩,⟨(R Z2240 u108 108),(R Z6762 u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z667,Z4968,Z667,Z667⟩,⟨(R u65 Z1700 65),(R (R Z5566 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6925,Z2560,Z2560⟩,⟨Z3690,Z7798,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7846 u52 52),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R (R Z4995 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R (R Z5605 u96 96) u120 120),Z1753,Z1753⟩,⟨(R Z2637 u52 52),(R Z6982 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z956,(R Z5142 u84 84),Z956,Z956⟩,⟨Z1900,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1900,Z1900⟩,⟨(R u127 Z2862 127),(R Z7228 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4623 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z5260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R Z5866 u120 120) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7382,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4876 u48 48) u112 112),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1470,(R (R Z5489 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,⟨Z3525,(R (R Z7650 u28 28) u52 52),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z772,(R Z5026 u120 120),Z772,Z772⟩,⟨Z1790,(R (R Z5630 u96 96) u124 124),Z1790,Z1790⟩,⟨Z2659,(R Z7051 u52 52),Z2659,Z2659⟩⟩,⟨⟨Z295,(R (R Z4226 u48 48) u112 112),Z295,Z295⟩,⟨Z1023,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1023,Z1023⟩,⟨Z1949,(R (R Z5768 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u57 Z2941 57),Z7265,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4688 u124 124),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1191,Z5287,Z1191,Z1191⟩,⟨(R u44 Z2151 44),(R Z6493 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3373,Z7438,Z3373,Z3373⟩⟩,⟨⟨(R Z598 u108 108),(R Z4911 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1556,(R Z5515 u96 96),Z1556,Z1556⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,⟨Z3595,(R Z7710 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),(R (R Z5054 u120 120) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1820 44),(R (R Z5673 u48 48) u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2738,Z7123,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z321 71),(R Z4430 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,Z5214,Z1073,Z1073⟩,⟨(R u7 Z1992 7),(R (R Z5798 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7291,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z488,(R (R Z4766 u84 84) u124 124),Z488,Z488⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5310 u120 120) u124 124),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2209,Z6725,Z2209,Z2209⟩,⟨Z3428,(R Z7477 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z644,(R Z4934 u120 120),Z644,Z644⟩,⟨(R Z1630 u64 64),(R (R Z5544 u48 48) u112 112),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2512 57),Z6903,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,(R Z3903 u84 84),Z164,Z164⟩,⟨(R u90 Z895 90),(R Z5107 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1857,Z5709,Z1857,Z1857⟩,⟨(R u62 Z2781 62),(R Z7186 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4528 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R Z5237 u96 96),Z1103,Z1103⟩,⟨Z2030,(R (R Z5835 u120 120) u124 124),Z2030,Z2030⟩,⟨(R u62 Z3191 62),Z7338,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z531,(R Z4829 u96 96),Z531,Z531⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u44 Z2246 44),Z6782,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3498,Z7532,Z3498,Z3498⟩⟩,⟨⟨Z679,(R (R Z4972 u48 48) u112 112),Z679,Z679⟩,⟨Z1706,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1706,Z1706⟩,⟨Z2585,Z6931,Z2585,Z2585⟩,⟨Z3696,Z7809,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44134 ok44134)
