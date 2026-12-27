import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s40948 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 128653330300956) (lf 123705863938201) (lf 123705863938201)) (node (lf 1468229559387799623) (lf 123157785346106) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 8633995053186144632872) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 128657893703776) (lf 14966989007) (lf 14966989007)) (node (lf 62129454243941) (lf 8560262110191096102934) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 8855419034664868462636) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 8855401037858544992332) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449960527) (lf 8191246185913173721150) (lf 7449960527) (lf 7449960527))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 9150548929844295155764) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287955625001034) (lf 8855464095949909688410) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 7986798679))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338083) (lf 8634040082585348653084) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175328519692063694914) (lf 8265096210403906191418) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772459235) (lf 7674638245168773726220) (lf 15772459235) (lf 15772459235))) (node (node (lf 10805715085) (lf 3342681) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307651620) (lf 8043600165833586163756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595533) (lf 123158993305676) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789404841) (lf 8560145022098342395936) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187605) (lf 100067638165556) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 8855473095452583051340) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 8560262142076933308496) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025429) (lf 8855464059666025971736) (lf 33537051025429) (lf 33537051025429)) (node (lf 11732412989545260630046) (lf 9150620987438333214772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 9150639026026098540640) (lf 6241869901) (lf 6241869901)) (lf 16712130777))) (node (node (node (lf 92919001325701) (lf 3408183) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503646895) (lf 7527046293573482151976) (lf 15503646895) (lf 15503646895)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930430971941) (lf 8781370836397368541204) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 117659287601196) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 126458199326806) (lf 14430150867) (lf 14430150867)) (node (lf 13355938164705535279146) (lf 999903577189629988) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 48929945346057) (lf 6715389545532692463640) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292339) (lf 123157382692916) (lf 12819292339) (lf 12819292339)) (node (lf 53332287348821) (lf 8486511196778003169364) (lf 53332287348821) (lf 53332287348821)) (lf 132507191877809)) (node (node (lf 2214846491) (lf 98966515908636) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 112162400469046) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 972881980969123902) (lf 6376087639) (lf 6376087639)) (lf 1974497))) (node (node (node (lf 112710479093893) (lf 3178821) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046766601) (lf 116559507521576) (lf 7046766601) (lf 7046766601)) (node (lf 114362968260748) (lf 136353669906516) (lf 114362968260748) (lf 114362968260748)) (node (lf 61029942616135) (lf 7010456384819777716246) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86321931657363) (lf 3162479) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 8265096202707324796972) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632900) (lf 131956697071716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194661) (lf 7969849217236121141290) (lf 7584194661) (lf 7584194661))) (node (node (lf 119307280490633) (lf 9150404799263056248856) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120508441) (lf 8265060178308352278580) (lf 8120508441) (lf 8120508441)) (node (lf 136904298930389) (lf 8855419057754612645974) (lf 136904298930389) (lf 136904298930389)) (lf 1859795)) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 8412670160794827784246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926708908190) (lf 8560009900915381501960) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178765)))) (node (node (node (node (lf 1161964990027153412) (lf 3375389) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8264866511433774596240) (lf 8043699236229295472668) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 127008023044291) (lf 131953878499386) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 113261375897744) (lf 3293521) (lf 113261375897744) (lf 113261375897744)) (node (lf 1053937981860438178) (lf 8855419032465845207080) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714443) (lf 128658162139236) (lf 16040714443) (lf 16040714443)) (node (lf 66527500754985) (lf 7010483408616565243930) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 8634085127377715462188) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 8634058123372137234508) (lf 65427317907527) (lf 65427317907527)) (node (lf 110620845065368920025317422) (lf 8191291221909447508030) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073885339) (lf 126454038577176) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 8855419039062914973748) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287405265141786) (lf 9150621008329054142554) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 16712130775))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 9150566931048665137180) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410282221763) (lf 8634085135074296856634) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007363) (lf 8191210129628363997196) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 3473755) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 112161729380396) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353681) (lf 131955086458956) (lf 132506252353681) (lf 132506252353681)) (node (lf 136904835899561) (lf 8191237162221244547104) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 819742003801809042) (lf 3506559) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3557072917) (lf 9150404814656219037748) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 9150666036628746534988) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913457) (lf 8781650096957661364312) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663781805736280084) (lf 92369446043676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015844192430) (lf 102266795671606) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321693) (lf 8855491123045232099428) (lf 6510321693) (lf 6510321693)) (lf 958525))) (node (node (node (lf 92368641532036) (lf 3227961) (lf 92368641532036) (lf 92368641532036)) (node (lf 126456052433064) (lf 8412490009113151242280) (lf 126456052433064) (lf 126456052433064)) (node (lf 59928820162629) (lf 125358016593996) (lf 59928820162629) (lf 59928820162629)) (node (lf 107598678076773038304280612) (lf 1071938082556903444) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013723795) (lf 3359079) (lf 12013723795) (lf 12013723795)) (node (lf 1433771) (lf 126455380754476) (lf 1433771) (lf 1433771)) (node (lf 14698602707) (lf 123159932829786) (lf 14698602707) (lf 14698602707)) (node (lf 131407411962027) (lf 972888576092618788) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5972893717) (lf 7822194189957278826520) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322647) (lf 131953475846196) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348761) (lf 8486529211176512684116) (lf 53332287348761) (lf 53332287348761)) (lf 16174948529)) (node (node (lf 2080595991) (lf 8043591149838238384156) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 123157516910646) (lf 14161600707) (lf 14161600707)) (node (lf 6376054815) (lf 5460866824533992112136) (lf 6376054815) (lf 6376054815)) (lf 3195139))) (node (node (node (lf 918820095555379332) (lf 3211591) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104984289417) (lf 125355600674856) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465227) (lf 126458199326806) (lf 5436465227) (lf 5436465227)) (node (lf 13208400238713586335814) (lf 8560009908611962896406) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 8855392013067104190508) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400518164) (lf 136354877866086) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7315693613) (lf 8781623050071129653290) (lf 7315693613) (lf 7315693613))) (node (node (lf 972865490711134356) (lf 1245208) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1405189057927249944) (lf 9150503893848021368884) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 1117015867454570708) (lf 8855446079352376918102) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 991349)) (node (node (lf 8191210140627843104918) (lf 125354795368476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 8486484158687564480566) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690051161) (lf 8781505937789120135176) (lf 53332690051161) (lf 53332690051161)) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 1008894837687255184) (lf 8855355975473992138780) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 126458200121538) (lf 117660227125306) (lf 126458200121538) (lf 126458200121538)) (node (lf 15101272225) (lf 6272568601973985820684) (lf 15101272225) (lf 15101272225))) (node (node (lf 3288473613) (lf 3424597) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 7527082324569524437036) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 131956831289446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528037642281) (lf 8781650062872800903194) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256632915856673923090) (lf 3375485) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12550856883) (lf 8855464070661142249516) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 8486511192379956658252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 131407411994831) (lf 8781650082664010203198) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 837756402579759250) (lf 8633995044390051610648) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124077) (lf 8634085131775761973300) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 8486529217773582450784) (lf 120410684874907) (lf 120410684874907)) (lf 16577650871))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 8855446047466539712540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 1753174) (lf 129207314800843) (lf 129207314800843)) (node (lf 8634112179769926238370) (lf 8560289126291302236172) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14027202705) (lf 3375457) (lf 14027202705) (lf 14027202705)) (node (lf 11812577420) (lf 123156845821996) (lf 11812577420) (lf 11812577420)) (node (lf 1080987069898670224) (lf 123159530176596) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1117024664621449384) (lf 8781695102167609573408) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 963870386419851410) (lf 85772107743256) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12148162708) (lf 8264979113515059462196) (lf 12148162708) (lf 12148162708)) (node (lf 135804116066455) (lf 8855401042256591503444) (lf 135804116066455) (lf 135804116066455)) (lf 13577312605488510992464)) (node (node (lf 86322065875085) (lf 8633832917002489233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 117659958689846) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 9150639029324633423974) (lf 1826911) (lf 1826911)) (lf 1711431637323710524))) (node (node (node (lf 42333143932933) (lf 3391803) (lf 42333143932933) (lf 42333143932933)) (node (lf 26940786647049) (lf 8043591156435308150824) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 136353133035596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474425541) (lf 7674755343157132083220) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1958063) (lf 7822338316140471222316) (lf 1958063) (lf 1958063)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 130857656139946) (lf 999917870841004068) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5972893705) (lf 9150359763266782461976) (lf 5972893705) (lf 5972893705)) (node (lf 3691421721) (lf 117659824472116) (lf 3691421721) (lf 3691421721)) (node (lf 66526426865689) (lf 8634112170965712289876) (lf 66526426865689) (lf 66526426865689)) (lf 974931)) (node (node (lf 6375596055) (lf 100066027552796) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 131953610063926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 5903633718300100444168) (lf 123710025195679) (lf 123710025195679)) (lf 3482023))) (node (node (node (lf 385041) (lf 3342663) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 123159932829786) (lf 5302214727) (lf 5302214727)) (node (lf 15638257863) (lf 6494019608349008805910) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3457393) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833297) (lf 8412679162496524402732) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 8043735291414593568844) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211051) (lf 8191327243009885143088) (lf 7584211051) (lf 7584211051))) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 8486457135990288580660) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554264) (lf 9150621006130030886998) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 2023543)) (node (node (lf 53328528744465) (lf 136349911810076) (lf 53328528744465) (lf 53328528744465)) (node (lf 1026932878448541828) (lf 8634112154473037873206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018337) (lf 5534689831825006821388) (lf 53332690018337) (lf 53332690018337)) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 8486457122796149047324) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 128655343566906) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181475939) (lf 1044912086343516172) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288604689) (lf 3408215) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 9150395803058917769260) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 136355548954736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13282196226605860028456) (lf 7010555469509138186272) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10256777044239291965458) (lf 3473789) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 8634103159368411021388) (lf 119311441748119) (lf 119311441748119)) (node (lf 8855513644349823500462) (lf 8191327254005001420868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952621714) (lf 8043744270026546003992) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094009373) (lf 8855464075059188760628) (lf 4094009373) (lf 4094009373)) (node (lf 120410617757850) (lf 8634112177562782056544) (lf 120410617757850) (lf 120410617757850)) (lf 8121147481))) (node (node (node (lf 1188963496839159812) (lf 3326257) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15503581353) (lf 8634112140179386712092) (lf 15503581353) (lf 15503581353)) (node (lf 1053962173398221003) (lf 1884262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 57731139264549) (lf 7674566191972782178324) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 131955623329876) (lf 6107603027) (lf 6107603027)) (node (lf 61030076604459) (lf 972874282441244708) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768329) (lf 92369177608216) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405335) (lf 112162266251316) (lf 3691405335) (lf 3691405335)) (node (lf 9076770979996205891734) (lf 8634058127770183745620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16175194345)) (node (node (lf 87971467575436) (lf 7822194192156302082076) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033746499) (lf 126456051843126) (lf 5033746499) (lf 5033746499)) (node (lf 6510338135) (lf 999887086058979360) (lf 6510338135) (lf 6510338135)) (lf 210014640521278))) (node (node (node (lf 95118293082253) (lf 3277119) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112224777) (lf 8633913988392851816488) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 125358553464916) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369781444) (lf 8191327227616722354196) (lf 15369781444) (lf 15369781444))) (node (node (lf 46731190542357) (lf 3441003) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 8412634126500250615852) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995625029) (lf 131956428636256) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584194667) (lf 1071978764487606308) (lf 7584194667) (lf 7584194667))) (node (node (lf 119307817394327) (lf 8043591147639215128600) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120623129) (lf 131953475846196) (lf 8120623129) (lf 8120623129)) (node (lf 136903762043093) (lf 9150666041026793046100) (lf 136903762043093) (lf 136903762043093)) (lf 13651122103079349665842)) (node (node (lf 12819112095) (lf 8264979100320919928860) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 8633995060882726027318) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099679) (lf 8559964864919107715080) (lf 122610245099679) (lf 122610245099679)) (lf 3227913))) (node (node (node (lf 647215) (lf 3342667) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 131956025983066) (lf 7449731143) (lf 7449731143)) (node (lf 16040911047) (lf 8191210135125922136086) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670533) (lf 3424627) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855234388183685070992) (lf 8265123224305089069100) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117112082825364) (lf 8855392030659290234956) (lf 117112082825364) (lf 117112082825364)) (node (lf 7584210991) (lf 7969876249829001691198) (lf 7584210991) (lf 7584210991))) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11584825526706189451290) (lf 8043744285419708792884) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52233044189211) (lf 8486511200076538052698) (lf 52233044189211) (lf 52233044189211)) (lf 8121147447)) (node (node (lf 88521357631641) (lf 119857237147676) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687883331) (lf 112162668904506) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738600517712) (lf 6272559594774731063308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 131951865233436) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 125356808634426) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15101321433) (lf 7453151215494289850380) (lf 15101321433) (lf 15101321433))) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 8265096200508301541416) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 131956428636256) (lf 16040730831) (lf 16040730831)) (node (lf 66527500755045) (lf 8560289131788860375062) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 9150566939844758159404) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 9150548943038434689100) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449960495) (lf 8781541996272953114686) (lf 7449960495) (lf 7449960495))) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 8265123228703135580212) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287955625000986) (lf 9150612001129799385178) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 7986798647))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 8855401011470265925660) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 8412670162993851039802) (lf 113813212455107) (lf 113813212455107)) (node (lf 15369789635) (lf 7969786150348663422988) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879456909) (lf 3359067) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238057828838834188) (lf 8633895976193365557292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353741) (lf 125358016593996) (lf 132506252353741) (lf 132506252353741)) (node (lf 136904835915945) (lf 8781505950983259668512) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661834789) (lf 100067638165556) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 9150621000632472748108) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 8781623070961850581072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143888187405) (lf 8634112137980363456536) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 8855491096656953032756) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869853) (lf 9150666047623862812768) (lf 6241869853) (lf 6241869853)) (lf 16712016089))) (node (node (node (lf 92919001391241) (lf 3424567) (lf 92919001391241) (lf 92919001391241)) (node (lf 100067236446370) (lf 7895981175048344272936) (lf 100067236446370) (lf 100067236446370)) (node (lf 59928820162635) (lf 117661435084876) (lf 59928820162635) (lf 59928820162635)) (node (lf 57731139018789) (lf 936830091722522644) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 1450159) (lf 119858310889516) (lf 1450159) (lf 1450159)) (node (lf 14698586323) (lf 128657222615126) (lf 14698586323) (lf 14698586323)) (node (lf 13355929156955920744490) (lf 1044939574134423588) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5972893719) (lf 6862963498122637312024) (lf 5972893719) (lf 5972893719)) (node (lf 12282388631) (lf 125356405981236) (lf 12282388631) (lf 12282388631)) (node (lf 66526426882133) (lf 8634085149367948017748) (lf 66526426882133) (lf 66526426882133)) (lf 16175145169)) (node (node (lf 2214846487) (lf 98966515908636) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 116560447045686) (lf 14161584323) (lf 14161584323)) (node (lf 6376087631) (lf 999903578733396030) (lf 6376087631) (lf 6376087631)) (lf 16644964576))) (node (node (node (lf 112711552835717) (lf 3195205) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653513) (lf 117659019165736) (lf 11879653513) (lf 11879653513)) (node (lf 112713499443340) (lf 119861129461846) (lf 112713499443340) (lf 112713499443340)) (node (lf 65427989127239) (lf 7010483406417541988374) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 99516071190675) (lf 3244399) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795094032) (lf 8412670155297269645356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400632852) (lf 136354743648356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194637) (lf 8191210146121038413866) (lf 7584194637) (lf 7584194637))) (node (node (lf 119307817394313) (lf 102264782405656) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405152774043533336) (lf 8412634130898297126964) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123709622493337) (lf 9150566962934502342742) (lf 123709622493337) (lf 123709622493337)) (lf 1859763)) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 8486457137089800208438) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 999873890375467016) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 1008894837821505688) (lf 8265060165114212745244) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023109831) (lf 136351925076026) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321377) (lf 8559955859918876213260) (lf 15101321377) (lf 15101321377))) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 9150611973642008690728) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972615) (lf 131956697071716) (lf 14966972615) (lf 14966972615)) (node (lf 66528037642341) (lf 8191210137324945391642) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 8855446056262632734764) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 8855419052257054507084) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192090855) (lf 8781587032269226901566) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120407194820755) (lf 128653061865496) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816283967642) (lf 9150566944242804670516) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066955) (lf 8855491117547673960538) (lf 122610245066955) (lf 122610245066955)) (lf 16712130743))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 8412724189696705167388) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 8855464078357723643962) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504007331) (lf 8781505939988143390732) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940553) (lf 3490139) (lf 14026940553) (lf 14026940553)) (node (lf 11812577450) (lf 116559775957036) (lf 11812577450) (lf 11812577450)) (node (lf 1080987069898670284) (lf 136353133035596) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1117024664621465828) (lf 7969930276531855818784) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 963857191877664914) (lf 3539327) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068487) (lf 8043744303011894837332) (lf 135804653068487) (lf 135804653068487)) (lf 62129856716849)) (node (node (lf 85837127663780156267462668) (lf 7527028272577902870556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015844192414) (lf 1490998) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241820749) (lf 9150639028225121796196) (lf 6241820749) (lf 6241820749)) (lf 893021))) (node (node (node (lf 92369178402948) (lf 3277113) (lf 92369178402948) (lf 92369178402948)) (node (lf 126456052433058) (lf 8633850937998068514856) (lf 126456052433058) (lf 126456052433058)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678058756990325784612) (lf 8191147083631627206676) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14161207443) (lf 3408231) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 128654404042796) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 125358956118106) (lf 14430134467) (lf 14430134467)) (node (lf 131407411765419) (lf 972891874627551268) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214797321) (lf 8043555118842196099096) (lf 2214797321) (lf 2214797321)) (node (lf 16577388695) (lf 136351522422836) (lf 16577388695) (lf 16577388695)) (node (lf 66526426882073) (lf 8634103163766457532500) (lf 66526426882073) (lf 66526426882073)) (lf 1085498367650955440)) (node (node (lf 4228112411) (lf 8264952078723155656732) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 125356540198966) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 5534689829625983565832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619))) (node (node (node (lf 918828891648401540) (lf 3227975) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127555161366664) (lf 126455112319016) (lf 127555161366664) (lf 127555161366664)) (node (lf 5436465223) (lf 128657222615126) (lf 5436465223) (lf 5436465223)) (node (lf 15638257891) (lf 765694402843934742) (lf 15638257891) (lf 15638257891))) (node (node (lf 86321931657349) (lf 3375473) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849705) (lf 9150539918246993887276) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307530437) (lf 131957099724906) (lf 119311307530437) (lf 119311307530437)) (node (lf 7315497005) (lf 7969849220534656024624) (lf 7315497005) (lf 7315497005))) (node (node (lf 972861642219094152) (lf 112160387203096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 8043735278220454035508) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638552) (lf 9150593984532266614870) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 958565)) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690051153) (lf 8191327221019652587528) (lf 53332690051153) (lf 53332690051153)) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3244321) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 126458200178887) (lf 119859250413626) (lf 126458200178887) (lf 126458200178887)) (node (lf 1013431976446263456) (lf 6493929530858903093260) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731785) (lf 3473749) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 7822230229749414133804) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 136354877866086) (lf 1712209) (lf 1712209)) (node (lf 13282160193960349040680) (lf 972865486348124192) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10256777031044749778962) (lf 3391869) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12282388643) (lf 9150611975841031946284) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 8634085144969901506636) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 131407411994799) (lf 8781695118660283990078) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981871590655615122) (lf 8043735262827291246616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094124061) (lf 8855446060660679245876) (lf 4094124061) (lf 4094124061)) (node (lf 122060489244874) (lf 8634103170363527299168) (lf 122060489244874) (lf 122060489244874)) (lf 1117028512710705334))) (node (node (node (lf 882786900221427845) (lf 3244337) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12282306723) (lf 9150593952646429409308) (lf 12282306723) (lf 12282306723)) (node (lf 129207314768067) (lf 1785946) (lf 129207314768067) (lf 129207314768067)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069))) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 125358553464916) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1925227) (lf 972870983906312228) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 12148162708) (lf 8412553066105004310580) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061571270) (lf 8265123246295321624660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13577312605488510992432)) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 119858981978166) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 9150666050922397696102) (lf 53332690034775) (lf 53332690034775)) (lf 7449862207))) (node (node (node (lf 42334217805837) (lf 3522875) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128485) (lf 8412526037910170271784) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 117661971955796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 127558718603460) (lf 7969930269934786052116) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1220629) (lf 3309929) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 7896125292435443646508) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 125359358771296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 130857655943338) (lf 1044953867785797668) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623157) (lf 123157382692916) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769369) (lf 8855473099850629562452) (lf 66526963769369) (lf 66526963769369)) (lf 811091)) (node (node (lf 6375858207) (lf 102265050841116) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 123710025162959) (lf 7010438362724686807048) (lf 123710025162959) (lf 123710025162959)) (lf 3514795))) (node (node (node (lf 647185) (lf 3162443) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 112161460944936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 6375989323) (lf 125358956118106) (lf 6375989323) (lf 6375989323)) (node (lf 16040911075) (lf 7010555464011580047382) (lf 16040911075) (lf 16040911075))) (node (node (lf 117108257235077) (lf 3482023) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030800529) (lf 8634040091381441675308) (lf 132503030800529) (lf 132503030800529)) (node (lf 118761551708356) (lf 8265096220299510841420) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129856929839) (lf 8560262124484747264048) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 8634031088580233429044) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 8855491115348650704982) (lf 1794139) (lf 1794139)) (lf 991351)) (node (node (lf 10625473221738958618640) (lf 112160655638556) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026937276495052932) (lf 8855491097756464660534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (lf 3195157)))) (node (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 1859747) (lf 8634031075386093895708) (lf 1859747) (lf 1859747)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 6778806307) (lf 7969759128750899150860) (lf 6778806307) (lf 6778806307))) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (node (lf 33538393350181) (lf 100067101294636) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540220432) (lf 116561923440716) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132506789404901) (lf 7674701306558673305632) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 87421443301523) (lf 3506557) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 8855491092258906521644) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 8855464088253328293964) (lf 122610110881991) (lf 122610110881991)) (node (lf 1080995317913600174) (lf 8560262135479863541828) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 9150611980239078457396) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 8855473106447699329120) (lf 999919527894007962) (lf 999919527894007962)) (lf 8121032793))) (node (node (node (lf 1188972292932182020) (lf 3391797) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 15503646889) (lf 8855491083462813499420) (lf 15503646889) (lf 15503646889)) (node (lf 1053962173263995074) (lf 1917034) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 59930162520133) (lf 7969714097152671875092) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 136350985551916) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 136353669906516) (lf 6107619411) (lf 6107619411)) (node (lf 58830516477995) (lf 999895880608120868) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214797335) (lf 8412471985918548705304) (lf 2214797335) (lf 2214797335)) (node (lf 4228309015) (lf 116560312827956) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061472918) (lf 8855419056655101018196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 132507192074449)) (node (node (lf 86321998758028) (lf 7895981168451274506268) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570617411) (lf 128655075131446) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001951) (lf 1044923082332766240) (lf 53332690001951) (lf 53332690001951)) (lf 210014103650366))) (node (node (node (lf 112710479126669) (lf 3309887) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670217) (lf 9150422822457658785832) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 126458065109076) (lf 114912724033677) (lf 114912724033677)) (node (lf 15571132612) (lf 8560289130689348747284) (lf 15571132612) (lf 15571132612))) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215841098488869093392) (lf 8633995055385167888428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 136354475212896) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315742821) (lf 1071984262045827108) (lf 7315742821) (lf 7315742821))) (node (node (lf 119307280507017) (lf 8855247886883911794712) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557105689) (lf 136351522422836) (lf 3557105689) (lf 3557105689)) (node (lf 119311441764505) (lf 8412697199984778100822) (lf 119311441764505) (lf 119311441764505)) (lf 2023651)) (node (node (lf 14966595743) (lf 8412553052910864777244) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 9150503894947532996662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1008928926708973774) (lf 7010483398720960593928) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260681))) (node (node (node (lf 1216014783430770704) (lf 3375437) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 136354072559706) (lf 7449862223) (lf 7449862223)) (node (lf 16577781959) (lf 8560145016600784257046) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328720) (lf 8412697176895033917484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551593620) (lf 9150539935839179931724) (lf 118761551593620) (lf 118761551593620)) (node (lf 7449960551) (lf 8191237178713918963774) (lf 7449960551) (lf 7449960551))) (node (node (lf 10404368998033204142098) (lf 131951596797976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11584834533905444192282) (lf 8412679166894570913844) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 51133398212635) (lf 8634085152666482901082) (lf 51133398212635) (lf 51133398212635)) (lf 974951)) (node (node (lf 123705863954589) (lf 123155772080156) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687948871) (lf 116560715481146) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517664) (lf 6493920523659648335884) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277079))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 136349911810076) (lf 123705863905425) (lf 123705863905425)) (node (lf 118211393151171) (lf 126456320278586) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179297) (lf 7674512144379207122956) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695903) (lf 3244369) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 8412670153098246389800) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 136354475212896) (lf 13893198023) (lf 13893198023)) (node (lf 66528037642343) (lf 8781650060673777647638) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 8265123241897275113548) (lf 52232641470535) (lf 52232641470535)) (node (lf 7449927759) (lf 8781560010671462629438) (lf 7449927759) (lf 7449927759))) (node (node (lf 102814874558611) (lf 123155503644696) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454634) (lf 8412697181293080428596) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955624935450) (lf 8634112174264247173210) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 7986667575))) (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 8265123215508996046876) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 8855392020763685584954) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789603) (lf 8560081960708442816524) (lf 15369789603) (lf 15369789603))) (node (node (lf 14026940557) (lf 3391835) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307602444) (lf 102266124582956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556881) (lf 126457528238156) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905372803301) (lf 7674728328156437577760) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074917) (lf 7896026217641687826484) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631495) (lf 8855491109851092566092) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856946257) (lf 8781695128555888640080) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537319477269) (lf 8855491081263790243864) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911309471) (lf 9150639001836842729524) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 8855473108646722584676) (lf 6510321749) (lf 6510321749)) (lf 136905708339416))) (node (node (node (lf 756688309946753156) (lf 3178809) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 126455515512994) (lf 8043555127638289121320) (lf 126455515512994) (lf 126455515512994)) (node (lf 44535388921869) (lf 119860458373196) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930162274341) (lf 999880487445233684) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 123156845821996) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 131955757547606) (lf 14295916739) (lf 14295916739)) (node (lf 13355938164155175485482) (lf 1071961172301299748) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214797333) (lf 94568200896536) (lf 2214797333) (lf 2214797333)) (node (lf 12819292311) (lf 126455917625396) (lf 12819292311) (lf 12819292311)) (node (lf 48934106603545) (lf 8855446078252865290324) (lf 48934106603545) (lf 48934106603545)) (lf 16175145137)) (node (node (lf 4228128799) (lf 7527082315773431414812) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 117659958689846) (lf 15235326147) (lf 15235326147)) (node (lf 6376087583) (lf 1071961172771455038) (lf 6376087583) (lf 6376087583)) (lf 3162371))) (node (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637815465) (lf 119858042454056) (lf 15637815465) (lf 15637815465)) (node (lf 114362968211596) (lf 123159664394326) (lf 114362968211596) (lf 114362968211596)) (node (lf 108203214782563847118798918) (lf 7969714098252183502870) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914660876304) (lf 8486457131592242069548) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974708232082422267924) (lf 128658296356966) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194605) (lf 8781505956480817807402) (lf 7584194605) (lf 7584194605))) (node (node (lf 720660063086346376) (lf 102264782405656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308763640348606488) (lf 8633995059783214399540) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 136903762026649) (lf 8412724221582542372950) (lf 136903762026649) (lf 136903762026649)) (lf 1728691)) (node (node (lf 14966579351) (lf 119857237147676) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 8634031089679745056822) (lf 125908377247941) (lf 125908377247941)) (node (lf 1004422578034032798) (lf 7969849198544423469064) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 1008894837821505680) (lf 8412634117704157593628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117661570228418) (lf 112162668904506) (lf 117661570228418) (lf 117661570228418)) (node (lf 15101272273) (lf 8781316788803793485836) (lf 15101272273) (lf 15101272273))) (node (node (lf 1140957193) (lf 3375445) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064422562) (lf 9150620980841263448104) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 136354743648356) (lf 16040714439) (lf 16040714439)) (node (lf 62129454227497) (lf 8781559990880253329434) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 9150593961442522431532) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 9150566957436944203852) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192090831) (lf 8191327250706466537534) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120409073901723) (lf 131951596797976) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 8412724202890844700724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (lf 16577781975))) (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 8486511165991677591580) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 1671244) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772442819) (lf 8191327223218675843084) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879587985) (lf 3244383) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 117659287601196) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322190992) (lf 117661971955796) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1080992019110461608) (lf 8560262115688654241824) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 963870386017198226) (lf 6346382606463792283672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93091568025196665124454420) (lf 102266661453876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (lf 62129722695761)) (node (node (lf 88521223397525) (lf 7822176177757792567324) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844126878) (lf 112162400469046) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820701) (lf 9150666049822886068324) (lf 6241820701) (lf 6241820701)) (lf 892989))) (node (node (node (lf 92369178460297) (lf 3309881) (lf 92369178460297) (lf 92369178460297)) (node (lf 1384489) (lf 9150359772062875484200) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 128656551526476) (lf 59928820162573) (lf 59928820162573)) (node (lf 107598678076771388835266596) (lf 7969849205141493235732) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 131952938975276) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 128657491050586) (lf 14430134419) (lf 14430134419)) (node (lf 129207851638955) (lf 999913472794427428) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48930482233353) (lf 8264916047727113371672) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161174) (lf 112162266251316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 8855464092651374805076) (lf 66526963769429) (lf 66526963769429)) (lf 958563)) (node (node (lf 6375596059) (lf 8855247889082935050268) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 126456051843126) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 5903624711100845686792) (lf 123710025195735) (lf 123710025195735)) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 3260743) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 131955757547606) (lf 6376005711) (lf 6376005711)) (node (lf 131407277777095) (lf 792716001010810902) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 8043744281021662281772) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307530389) (lf 136355146301546) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 8191210149419573297200) (lf 1957999) (lf 1957999))) (node (node (lf 972865490711134344) (lf 116558433779736) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638710399003) (lf 8265096207105371308084) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843240088) (lf 8486529212276024311894) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 958549)) (node (node (lf 53328528793625) (lf 128653330300956) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276964839618) (lf 8486511180285328752694) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332690051105) (lf 8781623031379431981064) (lf 53332690051105) (lf 53332690051105)) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 8043735265026314502172) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442498) (lf 123157785346106) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1859683) (lf 855760899175383052) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 3490133) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 7896017206044386557996) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 131957099724906) (lf 62128917192783) (lf 62128917192783)) (node (lf 13282196222757368004648) (lf 999887084515000352) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10256777044238889312274) (lf 3416479) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12282388627) (lf 8634112148975479734316) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 8855446073854818779212) (lf 122610110882003) (lf 122610110882003)) (node (lf 1080995317913796814) (lf 8191291225207982391364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 981886983952629915) (lf 8634031073187070640152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 9150593965840568942644) (lf 4094074925) (lf 4094074925)) (node (lf 122060489244826) (lf 8855464099248444571744) (lf 122060489244826) (lf 122060489244826)) (lf 2039929))) (node (node (node (lf 1122313) (lf 3260721) (lf 1122313) (lf 1122313)) (node (lf 15503532195) (lf 8634103132980131954716) (lf 15503532195) (lf 15503532195)) (node (lf 981897982156300482) (lf 1835104) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 59930430972003) (lf 8781325800401094754324) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 61030211084387) (lf 1044928579017981988) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 18143619768341) (lf 8633778871607937433624) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482900) (lf 9150422829054728552500) (lf 1482900) (lf 1482900)) (node (lf 8191327264458147414166) (lf 8412697198885266473044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13577312605488510795824)) (node (node (lf 720662262378037388) (lf 94568469331996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 123157516910646) (lf 4765294659) (lf 4765294659)) (node (lf 6510338139) (lf 9150666053121420951658) (lf 6510338139) (lf 6510338139)) (lf 210014640652382))) (node (node (node (lf 9887652997286160605188) (lf 3162431) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 2751766537) (lf 100066832859176) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 119860995244116) (lf 114912724082885) (lf 114912724082885)) (node (lf 15571132642) (lf 8191291198819703324692) (lf 15571132642) (lf 15571132642))) (node (node (lf 46732801122323) (lf 3359083) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 126458870415456) (lf 1744981) (lf 1744981)) (node (lf 129207784521898) (lf 1071975465952673828) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691323417) (lf 126455917625396) (lf 3691323417) (lf 3691323417)) (node (lf 12691900407449987498008) (lf 8855491114249139077204) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 811059)) (node (node (lf 10805829787) (lf 102265050841116) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 7822338321638029361206) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162911) (lf 7969669054559328321544) (lf 123710025162911) (lf 123710025162911)) (lf 3178761))) (node (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 123156577386536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 7449731147) (lf 126458467762266) (lf 7449731147) (lf 7449731147)) (node (lf 15504007367) (lf 7674701301061115166742) (lf 15504007367) (lf 15504007367))) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 8855401020266358947884) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551708308) (lf 8486457149184428113996) (lf 118761551708308) (lf 118761551708308)) (node (lf 7584211047) (lf 8781623053369664536624) (lf 7584211047) (lf 7584211047))) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051498) (lf 8855392017465150701620) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52233044189267) (lf 9150639020528540401750) (lf 52233044189267) (lf 52233044189267)) (lf 8121147495)) (node (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276964839556) (lf 9150639002936354357302) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 53332555735073) (lf 5903624713299868942348) (lf 53332555735073) (lf 53332555735073)) (lf 3162391)))) (node (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 8855392004271011168284) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500821782594) (lf 136351925076026) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7181492323) (lf 8560054939110678544396) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219409) (lf 3490135) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 117661435084876) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136904835916005) (lf 7969849211738563002400) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 100615582834835) (lf 3539325) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074931) (lf 9150638997438796218412) (lf 4094074931) (lf 4094074931)) (node (lf 135804653084887) (lf 9150611993433217990732) (lf 135804653084887) (lf 135804653084887)) (node (lf 1080995317645164718) (lf 8781650089261079969866) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143888236557) (lf 8265123213309972791320) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 8634112153373526245428) (lf 4228341815) (lf 4228341815)) (node (lf 6510321755) (lf 9150621011627589025888) (lf 6510321755) (lf 6510321755)) (lf 13872496543863466164312))) (node (node (node (lf 1188972293469052932) (lf 3424565) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12282355875) (lf 9150638988642703196188) (lf 12282355875) (lf 12282355875)) (node (lf 1053962173398212802) (lf 1966192) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 59930162520101) (lf 8191075026037589147668) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 3422740499) (lf 3375461) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 112161729380396) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 123159664394326) (lf 5839151171) (lf 5839151171)) (node (lf 13355938164705535475786) (lf 1044931877552914468) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 48930482233367) (lf 9150341748868272947224) (lf 48930482233367) (lf 48930482233367)) (node (lf 7986405399) (lf 117659824472116) (lf 7986405399) (lf 7986405399)) (node (lf 9076798001593970114710) (lf 9150566961834990714964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 132507192074417)) (node (node (lf 87971467526284) (lf 8043555121041219354652) (lf 87971467526284) (lf 87971467526284)) (node (lf 6644359235) (lf 131953610063926) (lf 6644359235) (lf 6644359235)) (node (lf 6510338127) (lf 1071944680097038368) (lf 6510338127) (lf 6510338127)) (lf 2040049))) (node (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046832169) (lf 1376296) (lf 7046832169) (lf 7046832169)) (node (lf 114362968260804) (lf 128657088397396) (lf 114362968260804) (lf 114362968260804)) (node (lf 1892455) (lf 8781650059574266019860) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 3506539) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126824) (lf 8855355984270085161004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51133264076869) (lf 126459138850916) (lf 51133264076869) (lf 51133264076869)) (node (lf 7315742797) (lf 7969786166841337839658) (lf 7315742797) (lf 7315742797))) (node (node (lf 88520954912905) (lf 100065759117336) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120606761) (lf 7822338320538517733428) (lf 8120606761) (lf 8120606761)) (node (lf 123709622509721) (lf 8486484176279750525014) (lf 123709622509721) (lf 123709622509721)) (lf 2023635)) (node (node (lf 10671579287) (lf 1277980) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 8043735279319965663286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8265145767599913156766) (lf 7969714090555602108424) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293449))) (node (node (node (lf 1302673) (lf 3457357) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 8265060171711282511912) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 9076870068535266394310) (lf 8781505945485701529622) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283269) (lf 3506547) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026295952) (lf 8486484153190006341676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 8043744298613848326220) (lf 1761367) (lf 1761367)) (node (lf 61030076833871) (lf 8781532989073698357310) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10404369013426501148690) (lf 136349643374616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015911276715) (lf 8634040095779488186420) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 8855446081551400173658) (lf 52232909840411) (lf 52232909840411)) (lf 974935)) (node (node (lf 123705863954585) (lf 125354795368476) (lf 123705863954585) (lf 123705863954585)) (node (lf 1468220762757849154) (lf 117660227125306) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 12986944728738600452128) (lf 7010429357724455305228) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293463))))) (node (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 7822338307344378200092) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127007486173379) (lf 128655343566906) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321425) (lf 7969660049559096819724) (lf 15101321425) (lf 15101321425))) (node (node (lf 1695919) (lf 3260753) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 8486457129393218813992) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 62129454243881) (lf 8781695096670051434518) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 8486511174787770613804) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 8486484170782192386124) (lf 47834326425623) (lf 47834326425623)) (node (lf 7449927727) (lf 7969930293024530235454) (lf 7449927727) (lf 7449927727))) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454618) (lf 8634058110177997701172) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765561280206010400794) (lf 8855473103149164445786) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 16712130791))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 8855419025868775440412) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509478091) (lf 8412724206189379584058) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772475619) (lf 7969849200743446724620) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715081) (lf 3440987) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1409068) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 128656551526476) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789388457) (lf 7969876233336327274528) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074901) (lf 8412535051706494795828) (lf 4094074901) (lf 4094074901)) (node (lf 122609976631447) (lf 9150639015030982262860) (lf 122609976631447) (lf 122609976631447)) (node (lf 62129856913489) (lf 8560289168072744091736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537050976269) (lf 9150638986443679940632) (lf 33537050976269) (lf 33537050976269)) (node (lf 860289795624386718) (lf 9150666023434607001652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321741) (lf 9150621013826612281444) (lf 6510321741) (lf 6510321741)) (lf 958557))) (node (node (node (lf 83572548509828) (lf 3211577) (lf 83572548509828) (lf 83572548509828)) (node (lf 126456052383906) (lf 8264916056523206393896) (lf 126456052383906) (lf 126456052383906)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 107598678076773038304280644) (lf 1044916484390027284) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 125355869110316) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 131407411962059) (lf 999906875724562468) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1677893641) (lf 94568200896536) (lf 1677893641) (lf 1677893641)) (node (lf 16577454263) (lf 128654940913716) (lf 16577454263) (lf 16577454263)) (node (lf 66526963769431) (lf 9150593983432754987092) (lf 66526963769431) (lf 66526963769431)) (lf 132506789224625)) (node (node (lf 6375612447) (lf 7822230220953321111580) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 119858981978166) (lf 13624729795) (lf 13624729795)) (node (lf 6376054863) (lf 1071978764957499486) (lf 6376054863) (lf 6376054863)) (lf 3187075))) (node (node (node (lf 774704907479523460) (lf 3162439) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15637749897) (lf 123156577386536) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 125358687682646) (lf 1695823) (lf 1695823)) (node (lf 13208400242012188368994) (lf 8191075027137100775446) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 8634031084182186917932) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 131956831289446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7315693645) (lf 8191327239711350259754) (lf 7315693645) (lf 7315693645))) (node (node (lf 7969714099905612644488) (lf 9150422813661565763608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1405189058061467672) (lf 8855355988668131672116) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 136904298930329) (lf 8634085150467459645526) (lf 136904298930329) (lf 136904298930329)) (lf 135255098540210)) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 8855392018564662329398) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 8191210127429340741640) (lf 1843297) (lf 1843297)) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 1008894837821472912) (lf 8633995046589074866204) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 126457663250626) (lf 116560715481146) (lf 126457663250626) (lf 126457663250626)) (node (lf 123709622460577) (lf 675616912335618060) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2214731789) (lf 3391829) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 128658296356966) (lf 16040845519) (lf 16040845519)) (node (lf 66527500738601) (lf 8191327230915257237530) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 8634103141776224976940) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8412724216084984234060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090799) (lf 8781623061066245931070) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 8486511179185817124916) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 9150666044325327929434) (lf 122610245001371) (lf 122610245001371)) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 8634085118581622439964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206509461699) (lf 1736788) (lf 129206509461699) (lf 129206509461699)) (node (lf 15772442787) (lf 8781623033578455236620) (lf 15772442787) (lf 15772442787))) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (node (lf 11611226252) (lf 119858310889516) (lf 11611226252) (lf 11611226252)) (node (lf 1080978823360118928) (lf 119860995244116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1117024664621465768) (lf 8560289137286418513952) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 963870386419859607) (lf 85772107743256) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1482930) (lf 7822257255745224917044) (lf 1482930) (lf 1482930)) (node (lf 135804653068439) (lf 8412679184486756958292) (lf 135804653068439) (lf 135804653068439)) (lf 62129454063665)) (node (node (lf 88521223397517) (lf 8264898035527627112476) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015575691422) (lf 116560447045686) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241755165) (lf 8855491124144743727206) (lf 6241755165) (lf 6241755165)) (lf 761917))) (node (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 3288670245) (lf 98967321215016) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 131955086458956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 107598678076773038304034852) (lf 8781541973183208931348) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 136350985551916) (lf 1564847) (lf 1564847)) (node (lf 14698569923) (lf 131956025983066) (lf 14698569923) (lf 14698569923)) (node (lf 130857656139978) (lf 1044949469739221028) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5972959257) (lf 8633850929201975492632) (lf 5972959257) (lf 5972959257)) (node (lf 3691421737) (lf 116560312827956) (lf 3691421737) (lf 3691421737)) (node (lf 53332287332377) (lf 9150611997831264501844) (lf 53332287332377) (lf 53332287332377)) (lf 974947)) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 128655075131446) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 7969660047360073564168) (lf 123710025195727) (lf 123710025195727)) (lf 3350935))) (node (node (node (lf 253969) (lf 3293511) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 131952670539816) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 136353804124246) (lf 7449747535) (lf 7449747535)) (node (lf 16040927463) (lf 999881586956861462) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 8265105209906579554348) (lf 132503030833321) (lf 132503030833321)) (node (lf 117112149942421) (lf 136355548954736) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856929895) (lf 8781532981377116962864) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 972865490711117960) (lf 117657945423896) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576115755) (lf 8412670159695316156468) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454570648) (lf 8855473100950141190230) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 958517)) (node (node (lf 53328528777241) (lf 131951865233436) (lf 53328528777241) (lf 53328528777241)) (node (lf 954875284410613892) (lf 8855464076158700388406) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332690018385) (lf 8781695088973470040072) (lf 53332690018385) (lf 53332690018385)) (lf 3293455)))) (node (node (node (node (lf 106663500726404) (lf 3293473) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400995) (lf 8265096193911231774748) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 6913040483) (lf 972854491231846412) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (node (lf 33538124898341) (lf 8855247897879028072492) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192781) (lf 136355146301546) (lf 62128917192781) (lf 62128917192781)) (node (lf 13282196226605860044840) (lf 1044923081459793952) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10256777044239291973655) (lf 3441021) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 9150593979034708475980) (lf 119311441748167) (lf 119311441748167)) (node (lf 1080995317913796782) (lf 8560226106682844512324) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 981886983818403986) (lf 8855392002071987912728) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094074909) (lf 8634103146174271488052) (lf 4094074909) (lf 4094074909)) (node (lf 122060489179290) (lf 9150612004428334268512) (lf 122060489179290) (lf 122060489179290)) (lf 8121147497))) (node (node (node (lf 9740061028098951421956) (lf 3309873) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12282355881) (lf 8855464061865049227292) (lf 12282355881) (lf 12282355881)) (node (lf 1053955576194228418) (lf 1867876) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731139264581) (lf 8781343814799604269076) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 128654404042796) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 128657088397396) (lf 5839167571) (lf 5839167571)) (node (lf 61030076801099) (lf 855780690384781348) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1677910037) (lf 8855139800492854706200) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 1474612) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8486484175180238897236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13577312604388730732592)) (node (node (lf 87971467575444) (lf 7527046286976412385308) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033730115) (lf 125356540198966) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 666609718516678668) (lf 53332690001999) (lf 53332690001999)) (lf 210014640652350))) (node (node (node (lf 112709673787525) (lf 3244351) (lf 112709673787525) (lf 112709673787525)) (node (lf 7046766629) (lf 100066832859176) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 123159530176596) (lf 114912724082829) (lf 114912724082829)) (node (lf 127558718603460) (lf 8781587009179482718228) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 8265060173910305767468) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 128657893703776) (lf 48933972369477) (lf 48933972369477)) (node (lf 1071985919098699946) (lf 1044957166320730148) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954929289) (lf 7822230218754297856024) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120623145) (lf 128654940913716) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509781) (lf 9150639019429028773972) (lf 123709622509781) (lf 123709622509781)) (lf 679987)) (node (node (lf 10805829783) (lf 7822257242551085383708) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 8043699250522946633782) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 8191029983444245594120) (lf 122610245099727) (lf 122610245099727)) (lf 3211529))) (node (node (node (lf 647199) (lf 3244363) (lf 647199) (lf 647199)) (node (lf 10994736881380318601250) (lf 125355600674856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6375989319) (lf 128657491050586) (lf 6375989319) (lf 6375989319)) (node (lf 16577847527) (lf 7969849206241004863510) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626117) (lf 3391859) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328744) (lf 9150548925446248644652) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 972894631594852500) (lf 8634031101774372962380) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7584211023) (lf 7674728344649111994430) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 9150539922645040398388) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52233044189259) (lf 8412724223781565628506) (lf 52233044189259) (lf 52233044189259)) (lf 8121147479)) (node (node (lf 10625756950164884619280) (lf 117658213859356) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 1523770) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 666609713080860684) (lf 53332287299617) (lf 53332287299617)) (lf 3211543)))) (node (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094859710530) (lf 7896161328929044070458) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 15504023779) (lf 7010555458514021908492) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731940489) (lf 3277145) (lf 9731940489) (lf 9731940489)) (node (lf 59926672416805) (lf 7822239236948668891180) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573325) (lf 119860458373196) (lf 123709085573325) (lf 123709085573325)) (node (lf 128108608659625) (lf 8191210140623480274976) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118207768879251) (lf 3359103) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187621) (lf 9150666019036560490540) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881943) (lf 8634112166567665778764) (lf 122610110881943) (lf 122610110881943)) (node (lf 1076488969238724782) (lf 8191327260602071187536) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 33537319477275) (lf 8855419023669752184856) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341791) (lf 8855473082258443518004) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 8855491120846208843872) (lf 6241869909) (lf 6241869909)) (lf 16712130793))) (node (node (node (lf 1188972293469110281) (lf 3522869) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 15503646883) (lf 94569274638376) (lf 15503646883) (lf 15503646883)) (node (lf 1679437) (lf 2031736) (lf 1679437) (lf 1679437)) (node (lf 59930430971973) (lf 8560009907512451268628) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 116559775957036) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 125358687682646) (lf 5839151123) (lf 5839151123)) (node (lf 13355938164705535475754) (lf 972881979022753828) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1677910025) (lf 6641602569237720039448) (lf 1677910025) (lf 1677910025)) (node (lf 11437512784544503578646) (lf 119858847760436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 8412724220483030745172) (lf 1777753) (lf 1777753)) (lf 16175194289)) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 136351656640566) (lf 13356277955) (lf 13356277955)) (node (lf 6510338079) (lf 855777395541000234) (lf 6510338079) (lf 6510338079)) (lf 2040033))) (node (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128457) (lf 112161460944936) (lf 57727649128457) (lf 57727649128457)) (node (lf 936861435992506508) (lf 131955623329876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 57731273482311) (lf 5903651740395191353366) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 83418980840616371656237060) (lf 3539307) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 128658162139236) (lf 48933972254741) (lf 48933972254741)) (node (lf 7315742765) (lf 8560081977201117233194) (lf 7315742765) (lf 7315742765))) (node (node (lf 119307817394325) (lf 100065759117336) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120606745) (lf 8043699249423435006004) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043033) (lf 8634058128869695373398) (lf 136903762043033) (lf 136903762043033)) (lf 2023603)) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 8265096208204882935862) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708973726) (lf 8191075019440519381000) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326217))) (node (node (node (lf 1433745) (lf 3490125) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 8486421100596199784488) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 126458870415456) (lf 14027448519) (lf 14027448519)) (node (lf 1908841) (lf 8191327228716233981974) (lf 1908841) (lf 1908841))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961228892078224) (lf 8634058105779951190060) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 8265105227498765598796) (lf 52232775721031) (lf 52232775721031)) (node (lf 61030076833839) (lf 7969885257028256448574) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87421711769747) (lf 112160387203096) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 8855401024664405458996) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 9150593986731289870426) (lf 50033349713947) (lf 50033349713947)) (lf 974903)) (node (node (lf 88521223381137) (lf 126454307012636) (lf 88521223381137) (lf 88521223381137)) (node (lf 1468229558850871362) (lf 119859250413626) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 12986944727638820388896) (lf 7231790286609372577804) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p40948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75c0a98feaa0df17dc83750a58c5a005a851c2010f8520ae479882a8fb323fc3ec803ea017075c0ab812890430adc40fc09905b509de40f827482f3072c1b9827702f1201e80588208413076c302820884ef201c13b48258bc2178c2648598900f2094403485b915e216a850c5b915d921e642e8878900324344004135816e04d4088509f8182005a84ec1d70111426e2479070a1330474068509780563d5a84ac2cd0e3d15fe2bf857b1e8d1fb6053804680f71fb403d5093815200343f550918162423e23f8088a11b12dc7a3508b8162421e24080888ff3093402447eb84d201223f3c07b0fce1fac48688ff0faa1fe401b908702214226395849aa10f093419b8242a10b3fd43ea508390d641aa840c80310d1412682481f6a0bb0ee482e507f8b5e3d1a83ec86910eb243c43a507b8582022283cc2f10111400e03d9003022541de01c8f97800a0ff2433cf9710cd41d61a283b0a0e7028c838c2c3011141be01f903303ed41b62f3849c853f0a7c7a3506b88d241a61dc83fea0c7418c03d50679102126a832c72105c5418e3f59061a06200ea3f8c7f100f5417e09c8112a0bb1ae4210505b85220b6a82cc7e700f523de48a88f70eb11d1e3a382fca0af40c44194fd99fb200fa806c3bf08193fce2f9849c9fdb1f743fe900c90b3239442c47c980f63fb40fb4009801201ec7f987c8904f22bc413505583ca147c095486591fe2192438c85d10e11fa63f4807a9ed301ec24e8f690fcd414e81981f2a0a3023402a80390fcb40c43f2504f86e609ca826c59d097616cc2c1504b83aa06f2428c91510a141268028812904b239441249958ce2104a3e7c7cf111524d649a80d701b6286a49ac99501ba24d2823c2c3048541163d88903122a244a3e9c7d31129410e49188a5922a2292482c90712091fbe3f7807a913b227445d8928911f2454447481f903e3e5c16d50418efa16e43dc503f860e0e741bb4fff81423ffa48fc921123e3f2281ec157009540ee2418088a073123c2f0503780fa3f5a81ac90d103d40ce409903191fe1f62817c13903e540b603d9003023140ae41782e2909f2484427502987821192813c82120160b7a812cfdb05bd3d1e3ac87b11e8e23d2811d01d0f7140863b4901f9f9240763d88f47123d400679b88bc9fcb1d647f288bc90d721c43e7c07b0f9e1fc23e5c7eb00f51f1e03d87e70fd61f1c3e587d510d6400401d501b876a406603d83ff0fd6405e47f886aa02b178429950138772142c2015011827e3fea0aec02902b9403e04a825b027e01ec3f387eb0f8e1f2c3ea87f9201b00dc000811085c30b8403d47e380aa0b6c3f1900b921e20c2804c47d0111401e801807a906f20dc03d500591fe1fe2801c7f911fe1faa41bc7ed0ff60442170c7ef05c21f363e68836a00300141ff4fff83663f5a3fac90d0fe93ff600e809302723fee01b8fd980f63f643ea4ff991ca201a7fbc1c90221200e48788029feb24344334ff3921e1fa27f8c1f31fdf01ec7f6cfd910213fae05f81289fd3044401b8fe78fea24343ea47f3921e1fca7f2c92111e93f8e04c8fdc9fc3248c46bc91511ad3f7e06381989fbb0b6c7edc07b105e3f6648687e69faf00b40334fd5924e23c639987d18fa223c27e9c7730f6e3ce679c879c9fa316d42fc4f5f80563d7a7e7c49308b90eae24585e487530eac04183a89f9b086410d87668fa71f4c4854fcb82ee06a27e4c7730f7120ee48a883a9f8f03b47e2c30906613eee0f383ad010e178a2fec7b10bfa3eec4894fbf898215647df4fc38efe1ee27e0c0ed1f793efe07d84f49f7b0c2c1984fbb922a22ca7dcc4c10ab63e1e07784f4907b1ec47c3883c91f323e43ac4fb79016224648388909147228c49088089f6b22347d9c92111453ec6451892112013ebe05682f49f5b1d64453890711f1225e49088969f570e1c1c4831705113ea6483883c9f4f016c10181b89f4b1e142a4810f0a213e8e16582869f430b24144486187ca11723e2c3db0012218448687c49f3f10b422e4f9d8f6a1cc448f892111d522d62fc84b3920a241c45a44ab895602042594f9b8016004c1f74f65878e3d927ccc485078e10f27cbc90d105d3e5603e80810bc1215648688549f27103c3c6840c82bb029c0ae80469f2321b43fdc8e50ff53e3e185832e9f1b1b847c5c76b0c9e3e263d888c11f0f241c48b45358f1a14d4242840e9f0b12142064f83890e10f27c0c7890bb5084605782109eff123c0444f7d818a134a7bdc75b0ec214da7bcc1db0bb93dde3c387a49eeb029c108c163008d082e108807d04153dce3048f71890212c27b7c08304193db605682fa9ed7219c7b4c90d11013d9e163871c9ecb121421a453b8a761d7429a4f63890212c403e85e09eab0f047aa4f6188fe177e1df840e8bb7177c04285da9ebf02ac0244f5d83b618247adc4810bc13d6623f840e9eaf02ac0234f5588aa11f421a4f5388fe10327a8c765065d3d3e293851502d13d362d084190dba3d2e2c08f498f62228c7a3c92112213d1610b82869e871b7420c86c09e83240c45fc915117d0a8615087b1105623cc48c4f3f8b4210642c34f3d8cf23cc279dc59d0b053ce64808f379242247a79ac0cf03253cce26284c7002d3cc610b82c904953cbe2ce85b309761602796c6e30b4e113a795cc310a8e30d23cec7690f39) (ReplayFast.packedGroup 6 0x1b848d351eb8d0a1a0c670491f923e24028f4c4cb0a560f2c3b351e78992450a8f2c6190c99111622284411bfd478e39991e18fa224228efc89111b1440688083fc8283381c0a08df0a3bb410c2c151db815e028470241a388d6068c20051d98d723ff28ebc67904951f9603f820e80ab1f9402a51d5917224628e9c2cb011102de05b80bb1be5474610a829904e5473e314878f0ecd4736040807f0e35472e15a82db100e09ca8e4c2b5042a0a4413a51c788f219841ff51c5810e02048e1c2452383003402451bf83ba031c09851bd8a3646ee2458412a30f12148c350078386401c08b51b987023e8a8dbc6bf236b0e6c1368384a36722ac49488a911b61bc435e82ff8e9e1ed217bc2ff00fe0bda8d8c3110709170e2e187010f6946be03281bca35b1ebc8d285b9111a46ae79b87b4a3531d7c19751a78c2e19228d2c4b70a82138a8d1c667119222f28cdc4b7233546864918617117e19228cfc7af0a8216e482085fb233b22e4494519b8a8241042718891124946660768330a32f1a3c3ce519589921652084c0c10321040e084800b0205464e37887b6a3231d84329518f91b6453a8c6c2cb075d462e2e78436a313130c2795187878e103a8c2c6472307230446c518185aa45fe03282b087eb45dc27443ed87da003c1fa517d814a01aa8bdc02f08b20f041f751798ec619628bbc895123145d626184f4a2e7223c45f86470ea613828a7c6d9229d45c626184f8a25b0194896516f80ca06240dd516d87ca13e28b5c6df22d3244446a86c0a2cf048c8b2c7910a79458e3c8834ca2c3130427b515f922e457646d86c2a2b71d8432a5159898213d28abc42d0b3145561f28658a2a71e44091834ca2a30a041c5514f8de21b028a6c6210d9d452e2168592a293005c3128652a28f22cc2fc51458f22048c2ad8536a28706242ca51418c4a005a89fc5b50b0944f688884b92277229c89cc89109c544de4318882a26b03e427c51338c4a188c00b513191aa2442897c54d09c6138406983d3225b06f423281eb092617fa895c4c30b2541e61749078a223167c8884203840607ec044512981f60cca893c0dd035544961bc9123909e2022890c2810da1447e3108654a23b2444182884f06f14116822879ca2370a041c25119860a0de288bc0fb0669445648288d8895312042548088a227186436151118972161a887c0a1011123ee33388cf11f544360178068a05310e4814843c9c43025c04680951c411f861dc83ff0347421401d413583b602bc843408f8a1623fc7c881188043008404781a3026a1fd43f041a383460152885c2b70741442600f809504be00ea883c6270d9d441615b91038fde216c1d05101a10a00e287fc02700d143f6063900aa1f7175c87cc4c90b2543de0ee80c7032143d639386610e1143ce19d8110a1e303341858190a1df02a401587eaa0a7071482950ed899217342c950eb825204c428f816ea1d303040ea81ad0321439e3cd8696a1cb06440ca80cf0b253ff614882151ff9438e2808118a14b18bc85250e187960f243b350df92420fba86ec4c109e5436e0ec83aca1b3123420750d786120cba3a3c0b10e8d20f641e832ca1ab1f7c445849ca1a70794094473d8c42194a17cc2c70e7a0be2868c7c105f9433e04384aca19b0eb4865c3af06220e2a85ec1e721794326080810901860cba863c5f7093143161da83fca1871c3404450ab83c642aa860c00b008d42fe24790b0a17b0b4c7bf5033891640ca85dc4810bc540ce296841283eb40cc0fa50b9909e244285bc01507e13e5e45d87f10faa21c47cb50b5a1061f727cbcf97007542ce2858118a0cf22ec83350b185a61c72841c7cd05c5417e24685dea0b31cac1715027876a0ffa809c48d01113ff615a902704e93fce44084988fc71fd47fb4277813e0122001c295056a1f8c00182769e5b0a4410a827692430f141e18766904700dc7f38ff6903b08bc40e8822923b246445c85f8923702bc256417982723fda05cc0b902f124563cd836684ef0ad413b491388e2420a487c1c31ff914d629a853682f30aec0bc490d88da3fca483c2b705c523fe239901291f33cac61f4135838604d247ac1c320bd23ce23583fe8c971dac325464d8ed61932474c4971e590cb63b7832c89cb1db427244e98eda13a2273c76d09cd138e3b684e289c31db4270464f8ed6193a323c76b0c8d19263b5864891cf241c47c48cd920e233244dc9071135210e48388429183241c46048e1922a244a414c9151051234647f88d0909323fc424481d91fe207245dc90d20b121ce48688e090bf2434439485390be214a41fc85f107d20b642f882c901f217c40748b9917622e2455c8bb1155225645d889490ff22ec43f480d9176203246dc8f311b5233e47988ce90fb23cc43e48c391e6230a472c92111e9235649088d491932484464485d90ba23a2450c85d1141222e42e888a915f22bc47348d3915e234a426c8af1099227e472889e90972394425481591ca2052431c90f10c5206e487881a8f6324743d8491992361ec2489c9130f61244648887b0922f24643d848fd922e1ec23acc8fd0eb123ee47d875891eb23d43ac50538126414a857c37303960aec1d04ff781763fda4cac47f13293dce0578f729f0b0f1c7c250ad80563dd2855c2d3207542a6013809f008d414e8298036a14f)) (q (ReplayFast.packedGroup 6 0x4cee36d933a9f970e4c7e552af85864aba954c2c9255148ae2cf922aa4cf1bc49335293839a4a4a871c1d121c546ce36c91b2a3df1a0c8f751f5858a47d28fec1db23f943ce0e790f2a27f167489f504f8576413a486c09b1219241e04c8906a0bb11c482e505180364142988c46926214d9e0b1930aa60f0b0c983530383c24c0a977c1e125dd479636d91e4a0eb078c83a52558db249528f6c68123d9475e16891d6a34b16948d247eb81521faa2c6c1e10b194bee33592fa84ef009c13b4f4585923d129afc069005e4d7a9aed35d26ce01aa9b6c6a1081d4dae21c843709864da61e084f8a6cf00340078289010e10da9b2c1890b2d4d8e0c493618b2a1d941c5535f801e00b48b8843aa6bb01fc0408289002a10da9adc48f26b30b340445357892e17e29aac75f07094d4e11682a2a6a3062498f534f9f66161a9a6c77d0f694d2e1618248a69302fc005801322b20fca9a3c30b070d4d161488820a687122416686cb0e314d0624781e70bc14cfe5fd839313c14cf61c989e2a66b167c99a533b87ae479299cd33926761b8c3708d18a6774ce46d486e71a494ce636c86dd0db6346a99bcae70dca355299ac5ad0b5628226e7c39707322a6209bce331baa04dc6e74dcb9c66050c0a48dcaa66702c40568612a6634cbc3c8878f23754cbe245932d8ece438433a840ea6571bd43788ce4a6531e3c30f867ca64f2cdc1af8968a64b03748cd532399c61a4453b53218d021a2c67451eb99c647ac66e4055803601521d5c52507551636067858ca1ff027c87f531f8986165298ec1e102113f2e2d18fcaa6371d9c49093198c56005a79cc7731e721ed298bc3bf1ea54c562d293138a9a4112988c3b708821072987c66d21b13e8610b8fa080ab023402a8036a61b08743b386cd05194c2e053804ca613052c0498036a60f09943378248a60b009432183dca607121c2c785e0a60318b421586cea1a302b4868820ea547003c1e0928d06124a8a97fd2ff18ae150c64252ff8a82151c630471783c60eba38ac715010e1c5a97ec2810555468e30b91ed0dea468a97dc75b0ec209947e692f98586091297bc2b7013a1cbc7b452f5805e019a958c0a925614bce3738646a5d7167c25c84e0a3ab167c25c92ea8bff47542ff52f1833647e2977c58f032509ce139882724014bb67c88402a5d7223c27052e983a24b9e2858112a5cb11547aa917507dd4b8e32992e18ec213e20fac13903ea00da96fc61f0ca54b7637a8664a5b71d7c29e520b8f22482a952c189254948a62cf9228a5b3239448052d78c321b6c32452d58c3e1952969c7610eb614e2358c6b10d5e187c32c52d18c2e191a967c7f5022145b6260916ca59b1dcc3da52cb885a1b3a964c06508c94b1e1dc841ca3f707248fd52c5845a1ba432752c38b4a17ea925c6e924954b062ce9022a57f1f547fa83fca57b1b8492252bb896e13826e8c1431ba14ae609d8dcaa56f374409b8dcc9c67052c0a3813f1c654ad60c481b6a56745e419752b184d20132957c263008a4ab60068242a0ef1f6c4369076a5571b2c366867ca553085c90782ef0511442e0e2910aa54f0a34952c311070d4a8e2798104a0c3418444252a18056012a27bc00f002a3ccc27b43db88d2110420e83db10ca21da94fc085010205641075075859e41d294ec08100fe1c7a94dc45925330f0421a4ff1838a3fc22c6c58d03314a5e7e68242a52b097417152938afa05f2948c1c901760462947c1d10fdd4a36265928b879e1d9a944c3c10062005a943c58f1ec94a1601883f0a507032c2948130a1f7109487d528187d6196293fc4890d8e0f3c21b527d82e2105c2cb527b922e236c35e527991b622a293bc7750f3949d626092738f221d9a938c4c507e149be30c8646a4db048c3c8926b8992164c8c3853ca4d307648e952678db216d493187530ea21af4932cfe10f69498e2da86d92366495a930c75309b619328cdc5a52335497e2168462a4bb1e44299525b88ca183427951858dc21bc430c91850d79496618780e90665495e2ce85b50b014956377861d0d79494e03282aca4a3158c8ba524f81a60cd2926c3d309ed1e0e3c1861d1e8d48762d2876d2439492e113864ea493185c3b58f46a48f1a8c1255245a3aa17ea921d1772455490679b87b6a47f1d6444a84e0a43b0c1c1ce921ca47b03d419a523b87e213e291cc8e1120648de3b9879ca46b1d8c197523381a606ea918c55722b13ade3d8880f0355387e14c82911c3d385670a82951d6d48be30c8648a45b19fc32a522b8a9e48a625c84e2a44f1bc47885225922e1f4439848f191e2245a911c9171186191a910c8db0d7d1f8623887e0a43f40743db521d8722481a90dc4b90b6a3d3285cc17721720dda90cc5b50b05485e3e984e2a42b239c49252138fa2245a89cd13911f948468bb84e0a08b1da4822520f8592085c122520d805e01aa905c123098213cc29b85390916177a904c6df0df6238449191f6a40f1b7c1388911109e0dd210ec21d043e1d9a902c767043e0e2a901cf2f0a8e16cc45288b30bf5480615a87eea3ff11c41dc840320fa10828fec6050bc547ee05d900288e711cc45d4ea981e20cd2753cea70bde17dc7544ea79e3217cc75351f983be0e040c851f78ef61eda8fac0ad03b202228f9c0ad03b602228f8c48d082547be3458ce6a3db) (q (ReplayFast.packedGroup 6 0xac29e2c065031206e42ca8765231e49a41c352c3a76e1b1630e86fb0d89467e378868b1e711ad635a87b4a2d32c8c603919f22d146766038b42944341048ce92c286f30de45108a34a71722544859236a61b4cac6754a218b2a13443b28761232a10a4136841704fa0e1c1cd8a210ede4e2c3e087bf278a4e0c9868c5ca78b10a420b93c5002e24d49dd839713d227c44f789e30d16150c9e3c6f11fa54f1600b9393126a1dbc6358c951912325c37085430d1648e29c5c27d04da4e2a986d30d2787301c5bd8d4ca783150466153bf86a6273a9ded30d1a9d4e2e1cd938b27060e5c4f389e3064e466a9c5c4290ede0e6c20b8017126a2df46038c59266731f44f480dd2647466c6334b7d98ba32044f680dd233631aa510c5950eca0e1c1cd827d09a21d848ca826d082e28845be87bf168e2d248a786f111b6249c3db87730efa2e025bec4290736105c5be938326fe4c3649a801696fb1db40d28417002e24d45918b4112223cdc46a8b7d180e1b048cfc6f117312df68208b7c9667236c596c9270f6d28862ca8765070e0e6c13e84d10ec2465413687c10f7a2d1c5109383034b2d044e08b3d233606948cf4a21a76a10a420b8c07002e2d0c49ac3e90cb10de61bc8a350f7e1f042128429082e2cb449a839713da27bc4f889db094a01749c5846513d20f4c9864935965a1dbc21287c10f7e10a4136841713b6129402e938b08ca0f4c158933305da4e5429f876f19d62ccc44a89351a96355c34586e1247124d629f84e909c224d406e84b70aba2882599c90b12321b845999323246d2cb63df87c1084a10a4136841713b601749c582b1266614fc59653bb8ede4e528c7c05d231d4ee618193b791ce23629dac7690eda2dda9d9c6f523ed4ec60ea8088a71709f40c7938b002e4ebe1f48464a75b4e44614518f85e20ac2614cc29180e245c8c78d948e9b1d349c8c39713cd1d3663e876f180d0de61bc874c966314fc3d2474da7221094598874d09621d2415853aba22a49da9d4cb2f2706301c48b918f1a99460e8c18648a7231d342129391184e12c29d3ca050d16280a9d2c54d19c54e8e1cb93a193e24e7e1ae89a8a73b29a41ae8c8ca737153461f5399992e4e5e1ae8a6ca72b301c5bd8c8aa7270e5c4f65391884a129c4ed538b93b6309e05882b08e9b1d3423285910852309c9c5875b27264e443e1539385621d1432a53918eb61e7c32a538f92061e729c6c88f11ae13843a986c296f71b645bd538b843a4e26146938785820ac2613cc2707e54e060f78974a6f32cac1c989c0a61b1a2c8c2474d88ca1094214818f04fa4c349bc826d082e4e043a69385a7064dca9c0c26d082e276c15882f127024e0e59d839713c14e069bf876f196e2cbc8af537f96de2dcc9bec76b180d4dee1cb8c06a61b09f40c7846508524c349bcc3e9002d4c3620b930d26ef2cdc9bac39713b94c363b6826d1876301c61b512581ba38ea88ecc8d1e2b0d4c5db4e598a8230c2729c54116a128d610b82c90519271e4e386e11469309e006800b051a020c0c84b3180fe01f41468011032128ae060810693b315342a08cc693af15044c149c78db21b6c51b43798b2205c4212842904da105c027845908ae018c02e837913b6394c598876f13ae1dbc4e38c271456276436d9124984f0e5c8938eb710121b6c4279119184d30a636c86db1b292cc65988b8d13964c345c849d793ae308469f8d430db644724e3ca2f18520e5c78a43798b220de472c89c71ca719643b1875b1ca5271e1368417138e1dbc4eb937398ba301c62c49d7871e0e5c4eb537183be0222597c6d90db635324e3cb6f138e2cbc5b9930d8ed61b6c30c839322bd39660c7827d002d301e36d8c0686f316441bc86590ec61d6c9b88e5385924c3271dce3b1ca617cc72c53718cb2087c0c780168f071bec5cf4379809e0de43c15125871e4472603c61922bd0de63b6817104da105c4ed912526de0de4603536f871e0e5c4e951258f5a301c36d8c031e2a27a2891d1230355301e4f68c071e2b037418291250355276e13c818d01110de64888eb7109e235436187550c320de44ed4eb78eda0e5c06e8eb69d4f325c752c35317752cce6da86e11b552c9e166871a8f071db4153859104da105c3c18011031e0a341668b3316462d1c4e08b2b16920e4c5bd49c38a7e270c2f785f71d4e137c71e49c3964e3c542f88ea48f070a9c4e1936f1646005c10e827d0f861e243c587870f054dbe136841716671ef45cb8b3325bb2d1c36d8b42a26315342a08b80965b2c8c5a58b43165a42363458b489cab2d2c596868f149d2e5e2a68b5a96f744c48a74b338e9619fc596cb4b168e2d0c91b8619222a1b0a3c1c76d168e27045958b3d168a2c841c98307096e1e0a593c4df1caa17c471c4b2396462e5c36c8b9896471b8436d8ba293870b348fc89c30e361c7c3de8017043a1e342b449c3859a1db400b821d04fa1dc438f878d0f1e2c9c59189c3165a2d5c5a883070726186436d908c964f2ccc5938b7b073a16e42a08f0ca52b075410641f5812607d2875c1e521d541be04b906ea0a7052c82951a38d02468a905c77b25b941de04b90769c3f0adc94a43db876e0f6a70ace1f1c29416604e9058a35b1df48d641a3812e068a87ac55b2415023e0e8808e812311e487a40038122000a489c0971225) (ReplayFast.packedGroup 6 0x9e47cc826d082e271c232804f00c6005c51b93df0ede4eb49d493d3144e322a51bcb4718ba4e4c3b78319192a28dc6c98a2f1af61b8425c89111d6e3ecc0b88581070e17041d793a11acd28de9c9876f18ee3ec445589190dc232224e3c7bf082e0f4c4e393df0ede4eb49d493d3144e28dc6c080dd27e9271e5a38c5d27261dbc1e989c71b2628bc6bd93ef1b3d271e1e99393138d4fde30b86810dc2488a4e3d39d18ee1dbc7d884b9114e22ac448891909ce03744e3539d9b164e749facfb109723ed4273526596f649946a253f38d52196a9f8c69d25bd4eb63b793aca7df1b8406e84b927db45dc27353eb9e923ec2932c76f1aa6499c5bd83971429354e7758d531a761dec36285b524c94fa61808386a7cf235c9f2c8ed0e614f6630e915e98532d4c9ec8b8918522e7a5cecb9117462dcc5c38b9d0b6a3ec482193e38ef61bd43da53a396d640a65ba926716d930a67d892790d89289e3b786db0c32301c361839711ba40a45134b27a74635520d0c379033e09e47cc826d082e10f45938013001e0f3c1e081070f7e068422b8c3b0cb24f8c9ef876f27ca4f5c61453e58ede1a8c61453e38562369605882fc83431efc21e8013001e041c1e083cf079a2c9c13e82791f3209b420b8465054e19640d093d71b4a30ea9f0c3a5069906863df826d0f461e7c299876706220df40d082430d4636966d293df96822d249ecd267167d068666b8ceb196e330c9e085b903423c7e78f872b1e514f5e3c3867ca6eb0e5c4f2926713dd36963b78c29a6ea30a43b78c0727862dec6c08da5146e16d437d80dd1cb94f4e9338b7b072e27929dec39713dd4e8e37a8d50a73b28ec06e8d54a71b29bc1a78bbca6474c8c720537b8de21bec67353239cba17cc72b52ff8de21bec6cd4eeb8de21bec6a94d2b8b6a16e469549d78a9e275a3c1c6f10f0506867788ef50f663baa0cfc3790342067a8cec547195944f63b793a3180d44966408c9718ba2f8463b502991563ec625c92569c7b2cfc59d8b4116962f8625c92570a9a3ec491b49c3802e0c6447cc4cd0ecd068624484230942021404087c111f20bbc3de82791f3209b420b820d0342002c59b8be11c7a01243a286550ec21d6c4e14e558a7a14cc08f85709387002c4e1839b075e4e844ee8c3518624c946174e3d8ede4e143a683191caa0e1c0638e3d0a7e4bfc2a6853b18dd39561cd83af27424dea71ec17127a52f8617787bd27312a165c38b91174a12e42a692571f6a13820d0c2a708ca0f4c17787bd04fa3e641368417002e064c1f48031166e1dbc3a2913d03424e141cd876f0e9a4e6c71e86db180e4e341cb892313ca27c42da8fc883431dbc13e827904da105c1c392a70ebe1d8c33e81a12706301c9de8a8506ae2f820d0c74d273a4e6c36d81a1271a27c44d489eb12061a3c93b48f98f7a09f47cc84170e961f04106902908ca018c00b88f90d361a9c9074a2b990a467463f49c386320e1c51580c70a7a449247cc319009e19fc13c826d13861a8472a838707360ebc9d08b3716fa1dbc3a688f926464f3e4f8919d13d54e86266812522c9467637d8fd29cab09b40b893cf166d270e18c827904da46741c3839b075e270c72a80c5017e45945be937b8ede1d349d09323872e4c8c9b94e55a27a1dbc1cd874d27420e5c9b9937b2646133472a53238ede0e5c06e8c0726454dee3b080d1023a04942b493d901ba036c4974e5581a20d243b349c3a792270c06280bf22ca2d048988e54a33b013c136817114564f3c4e1c9c3279140a622c82b0833f0de4814819ea27b467462e4e3d93d231cc89e80dd0b6a38f40ce8e08a05310f41e093d6833f0de421e83c1079e19640cf44a3894609e4044926903ae4b6c1c34ea78ebe0e1a251c4a708c9067e13e8379087a1ef425183cd04f23e6413684170562017404487c1033e07ac93481d7070e4a9c3af853d20523a9c9ee874ca0532d0459f8b4b24062cf20cfc41706f210f4009800f020e128c3de82b104f2017404487c104da4f7c1d2819f1d4e1dbc8148303176e4dec4e7419f84da067a9efc27d04f209b41c392a70602067c75390298ede1d349c2876f034227944f889e909721dcc30c8fad24ad06863b78397180e44720cfd3b5168e2cfc4e08b43168240a42da8c07033e068471e53dd8ede4f74603839713ca27c490189e2a7bb31cc646920318cd395696e8e5516854f6e04e906693874b745a18b41138639529ebc2a70e9211929e9d13d274146764f68c81191231dc53685b501ba08a472244a386f210f40b883c1079e46749e98c3b27ae128a892c16522494f664e18e3a89471ef43b784a304da105c3a693d918b24e0c60353d9a736277489ec76f072e0374603913d18e544962b788f9026e25b4497912512e54f5e32993d58e8611929e9c43d02e20f041e7826d082e2d1c232902927a31d0c32953c9a7064dfa814d2dd27922cea251c4a3205146761bc843d02e20f041e7826d082e013c32c919d0f824f3e9e793d10f5a0e5c3a689e513d2457489f53d18ede301c451cc7d13d231644518c72a79f4e4c9e6c9ed1902317463b88a3a27e228c893519d84da1ef49da8b47233a1eb49c193c9967e2d0c888915d8c324574454519da33a2d1a1bcc379279228d29e5c54d09d144661c79118a79301942128189037216543b2838723ea)))) (q (q (ReplayFast.packedGroup 6 0x3e641368417173a477c25c92c316f6498c1c78c00a58712e43b68c1b060a4b0c6778a2719cd477e3b68c7923be2dea604c76d11fa457c448861527392e763b68c33097230249318b9c9813507c1c78c08a83f1db49ca540b820a0ac400682c1051950160088013051a4e1e043843ca6f3020c0429404a6e7077c1d65147914a451a8efc38f17fd2dbe1368417168e2cfc5b78065270e507a889c013001e04125ccc7950f852a161bc8203033e09b420b8a85167650a43b78bfb071e4dca542c379033e019410187c11f3209b420b876d150a2e6488991df28161a9c34d942b09722e44600937918fd50ae1ae8a64a3bf1db4032826d082e477c5c88b9d98fa2e746005429a81601943a282b0a2271f04542876d1732505c25c826d082e444ca0587bd0d36302c6499379860a4b0a889c26d082e1ef46058c8d173b0e3c6034b9980ca1f0420b8b2f171b2e7459f4b2f8f7a2d2a542c065082e1e7e5c48b8d18ed080e0cf837904da105c13c827d04062e6461d879f22262cbc9bc8a8518530d7c4b64b2f965e317c6148c58a82b0d4c5d751138f3e30ec101827d04f209b420b911326f22a14a0a941f229e509e1af897aa82b0d7c4b85113882e5054a0f914f082e1dbc88954158ede505463c87ad185231caa12c3531765508ea108c728f3f30ec20b879f18be318462a87bf24ce315a3cfcc3b04f209b420b94230f3e31eca0f914f1931508e61d82030ede09e413684171866507c8a79113a72a322c3d69112a7df0d7c4bc4a8580ca08048d78a8501d60384306801707824b22542c1b9150a184a9bcc7c30f3f09f413c80650f7e4de4964847d087a004c00783cd079e4fbc32983830f3e1d9aa0ec4cb002d4e6e27484e1065249825ccc379033e080c13e82791f3209b420b941b173250749cd942318b2019413686db0c321b0c46e88db1156249ca1287c118ad50962da9257227e3cbc9668fc9096a05c462986fb073606ec0dc8c5b254e1e34853853ca847019420b941f172250843e08c7ca7371ef46308417283e4e6ca10c6db22254e6e3de841727361f046cb539b897216d47d888a7114a2244459939b1709507613e941b282e31547cc87c123bf09b420b941d0f5a31c4639854d0c321b0c46c91df096a12dc1a9835f18c62ecc8b38970a83b1dbc1368417180e31caa0bc7bd18f52e661bc819f18ee31743e08065082e2e245c6cb9119012e263de8c96970b17ec27181eb01a646ba101c27d04f209b4101941b168e2cfc59d8417283e2dbe8a78b48950b11f425294168407080c3d6827904da105c5428b47171a2e145c488d7283e23b45b78b7516ee1a2ca0e4b898d8618648a78b98970b2e145c58b8918531a2c8a7941d11aa23aa5c6c4170f7e40a459f941f0d8618645c68c291731507e25c8065082e236446e8891115644440b881bb01a6139c1e992c908fa10f4009800f27dd507637891850e620f4c24992c8a7df06ec0dc8105015e07e40444a8584061eb41368a8516761f043de8065082e2cfc5b98b9d97222d025b9cb9b173a2e52542cb87150a2dca5cfc1ff0209080e13e82791f3209b420b8203283649945ab8b9f0f7e4ed49f7540982e206ea5cfd0290eda50245cf8a270f852e7e3b68b7b165a2e7aa0dc0650f824de4a0cc06525924f5423e865326ff0f3c21e537987c20fa421e8017010202140c281bb03720384107512f9206242c44788b9225d44b625880af0371080e032826d082e4dfc3b693790406301c8b487bd17362e443e08b8c972312e47d888a7114a2244459912e964722ac49487b48407105c136876d26f212e413c8065150a2c8c47e891111223ecc8888fb102e22e440dd81b901a6080c273847d07a64b22542c4170f7a1f045d28b91150a15347d8913b07a6229406988b32259505e0c08088a6f32e1c6038b84a6df4dbc9bc419f833e28d2a0acc0716f63602a09c7890a654b0e30e877b2585504624482cd2809503e1e7940d87821962a05d407051a021c21e83cf0782194aa04cb7b1711501e10f8654a80b0a3400a843c833f4ddc0cf502996d640a45b95403897215347d891df114d50069468b4aa77b4ef45a441a18aba14ca0cfc1a10ede067c1368417187a2dec61d53ff81ba27b29fec54d19ad4fee3429276a7f3153466c53f589d219fc1e9865a965b1dec37d86c527ea236c1cd8b2ca7eb12e430e877b0d8a236446e88e711560c046b391108343105c136819f03424ed45a393ef96f62d229e9c6f50d0a3f4a9e0c1dd018e064a9d4c75709c54e8e1a98bbca73b139c1e98658a51b0e5c4f8526589121c6a8efc891064e138a8aed3eb1b1944ee7d884b90a9a44ea614d26717092e768ae8fb094731dbc60389e8946f477c27149c7a51a10f20d0c19f06f23e64136841703420214211847d09121efc4e38a27146e28e43b78b9d270649925cec76f144e2e749c88b7b19b12e763b793d318f23ec445488db0d8a324251ccc29274528de7cc8a270f7e105c5ce8cb71f32289c3df827d082e28dc23283d307d2005c18c8a39145e35ec6cf8d9901ba12e437a84e7111a3cdc7d991f722223c7e1cd8d6782e20e1a51cd39d18ee16d47d884b9114e22ac448892909ce4f8c06e8a38946f3e643df82a708b2196464a865b0ec21d6c3d18533190231dc9e085b51e3e3bc2513c69d0c3e4f5a4e3c7bf04fa) (q (ReplayFast.packedGroup 6 0x31f462491a50dba45da0d3c7bd0f82105c8b492db04da2d2c9e4876d16722d0c5a089c1168e4b741eb94210a9a301c46c88dd112221fc27481a708a54f7e3c6867ca79f0c448e753c38b7249129ddc3c7090a10da999c5950eca0e1a96dc1890b2a4d8426883cd04fa10dc3e08081010a005c02f81bb037203ac10748a39146067c865c2af08b234b669682aaa03f3e6400993a1087a021c1d74e3d8cfe38f2696c7450cb52df60c990ca91471f043de819f22d23e6420b93cf010a10f41e693ad11464e0c59d876f18ba3eb45be8d331a7e351c5ef8d2d0c321b6c3b9830309763d1a5bec76f16f93eb67d681df03c64b6c1c54fad870a0e243af81dd0a792df662a8c59203e16d436d839b12320e2445581710b09228e0cf93cf22d2021421e83cd0f7a3e6420b876d1f5a2df49e1933311460e6c0ef81e307161d7c29e93baa6671ef499948a3a7860e240b888a2a6674f0c451817107120e2c1cd81e30ebe14f49ef86db26654f7e3b68919122222ac79b8fb1279b410463153c3a7864e425bec19f22d2480c5be53ad86220e941c24b7d810a10f41e68f99275a0e6c0ef81e307161d7c29e8b7ca75b021421e83c1082e0e240b8934908ca013c9e64fada2d24f3c042843d079a067c7cc8fad0736077c0f1838b0ebe14f49d64fad8f7a105c1c28301168e2d043b68b430c322d2c59f877309723eb47d853cf833e4f3c1c4838b06220ebc17482aaa79f1ef40cf91691f3205c40c98013063210f41c2808707360ebc9d093cf27062cec62e93df1a6634fc6a38d2d0db6170481053df8ede407a9eec77d2045407e62a8c5918c216d436d901ea79f1db49d693cf272232049ddcc7118ca31f42e0877d27754f3e20b819f275a2df445193c3872e27c4a0189e491471db4157804f11461b6c48c8eb7115644444f253ada75a2d029ddc6db20454eb63b68b3f167a4b742da877d034a408a9cec1df03254d2622b8749055949ee30c86db23bf3e243245169833e10949b0818d226b41e4155511d8c321b6c93d502984fa506a6acc07d23bd2a1622a847d09e61314261843c8f43067c5429349070650146ac91550f42067a6acc21f079e005a3d0c383082e09b45b7913518750e0e542934904fa1ea40328d53139e4b2423e843d079e196454287a9269209f40328d53139e4b2423e843d079e3ccc27c80ef24b63564814856f0f4212c43b380af070606e2814c7bd0add356654287a9269209f40328d53139e3ccc92d855909461f0a6a9cf3309e613d41e08b9d81ce005a251c06504fa4d2479982791f3244744e792c908fa129c0448181094606e24e7c3c109e2005c0c281ba8f5309f454293491e6609b420b8d530f520f94279853f1ab240a45ce87c10ac645a48aa865b0632185430f867f070e0e6c9ce93ad0ed24ee49dd86d9139e457a9ddd2371fa631e448086fb1e6e35bc2e08fc8a7731e0c7e953ada8022d6c3b7915f0db233ba9cecced261a3f4a5ceca850f5240a46a98b9d0f85495692a911527f54e563b4915f11fa18543a789050ca619fc3ce502984fa4d2479983e509e61e8c32d4d59a6923ccc1f284f909e63e642ad9169017e14f43ad8658973b09f49a48f3307ca13e427982790f7a40a42b780e51ab11ea6136841718761ea43e087bf17394dd62e085808f5309f454293491e661ea461d826d082e4f7c3b793ad26ea4e529bcc77d0b82408a9b4c8e1124641029a4c00f07ce018c961c43d08fa11928b4c01701fe4da288ec4f30a760f9c1e09349002d1ea66a9827d04f22a1413687bd24c630ec8b49029223a1ea42b749cf872e4f3a3d4c27904fa09b48b4902926f21ea413c826d082e0f3c1e0842309f2057c0aa8161258607a41d2837d0ece1dc459b839713d2278c4e789e50c32508425d93b8a23b2a1413c827d1aa6498c13687bd187645a4814911d00260c6421e8387010a0ebc2b7939381ca426288ec41704da4df45a1827d04f2005c2b783c1084613e40af815502c24b0c0f483a5223945a620b84f309ea0f4c22a83c1087a005c24480e522d24e4c36d942111b2230493791e50cfe1d2c1778b37045229729c9cb4318fa4f749c0d38113d14de621e8017010a0c64072838701a204741d752c3811241e402e84a7016540a67cc855b22d240a2931c00f07ce018c21e84a108c940a607f9028a2d33e640098319274210f41c38085075d40a627c83c1002e0c6406893a10e2e0e1a259c5fb09661e726a9c27d150a354c7999028973b4ddc9dd8b9ca13f13cc27a83c1213d40a65428d5304da40a49bb9168a4074e4c5a351df83260204009843ca2d330ec20b9135a6fa30da6adc5b91ab540a613e83e509f203046acc017079e19626a9c00b001e309e0c98085087930863458cec96df2dbc59b4c1f87ce44d2600c8d9118249ba5ced16926fa1da45cd4a85898616545428a3496df0e3c5fb4a85884a10a41bcc18f04fa276c00b805d07ce309c2324203810a04a20cfc3791f3209b420b819f00ca080ca088a8526f250140cc81bb037207aca05820102be054c29d8b6f18ba2e743b78c55180240a46a98c1e980330043b78c2117f6354e1c78b7a984335646a28a271aa530063b78c012785307e6109203183d40a669892031a8930061c78bfa973b105c8144b6f80ca4de4a028199037606e4a05820116de30ec5cc876d2822) (ReplayFast.packedGroup 6 0x1bb433f943900a611441528493251550e63de8cfa9a9f1ef46a754298f7a2baa5bbc7bd16ed4f2e26f8b4f27962aaa5eac35317a94f2e3b48397123221fc3d8882d1882014c228849318b208b488e927b054a1bb49e54a9f86a62a7a9e5c67f25170b543a540519a864d8c02889ed034a350c9b1805113824a2c227876d082e26d41ca86df122e236c6e789eaa51706946a1936300a2270420b936327960e544ef928b13d14f2e9b189b4a5170f5c36e876d123223f4603887f1182114c14c933a80a3350c0d2805116ae2adc9b08c4d02e22cbe37580531d6d29b61e6928a80a3350c9dd81a500a229b4a0784370f7a113c1cb876d082e2cbca1486dd122e236c9e594379b9e2c62a14cadf1a46502e36f9329922e236c6e74b2f889e0e5c3b68b2f0dbe245c46d93cb082e373c6254b2f872e1db420b8aa90dba245c46d8dcf06a612241cb87c1165e19fc54d932915694f661a98a9c94db01446a181a5277629b48c784df0f7a4d840b88eb700a631428c7c7bd157529b626f8a6d231d4f2e9b0805327b14f162a1854d1ac94ede3b6822d24f60cb43ab879b09c529b63b6839706a61e5448b88db082e1f049b081711d6e014c6e78c4b188e29b45d6518f8eda0e5c26f88fd1182246444a80dd0f822cbc5548ab315624cec32193ca965f1db491c854d1561137e36d918e80a3350c0d28051165e2a643b68a8f07321ec448c880f10fe0e643b6841726c205c459c805308a606ac1e984df266748e48e8c67f0cb5373e30e86fb0d792a6636f86dd1521014602881a51a7e2d8c3b68417123221fc3de8b9b16d22a641eb805308a534fe3de8dce80a3069420b8d3f16c60dac5a18b3900a220761cc8a8e80a30f5c30c876d123223f488e887f11820af4229933b25e6014c028821523a21a3c40e4d3f8eda34fa96dc395155520f6181883c9a33346437486e715b5346658786eb1a31463e36f86dd15b1350e0d28fa09a7f2a3c5a38b430732301a13cc3ef0cb106960d2827926c206243e08d3f13b7276c62b4d3f8b4a16b4a054279a5b610940d293c5286e09e44edc5a913c109e6a1b82790f7a50a213cd43725b606948c787a70f8209f413c826d084a10a4191841716da350c3b98089002e276c9998595074a12d43b08bdf126a0c0c69f8619276e5082a1bc1a50b5a169496d8425278a502aa1ad435286e281c2d38a16a86f16a42d78cf2a86b16ac2d285ad14154b6e96d81a5286750b4a175431943e16bc67d542f988216bc4f0542d8b5616b44ef41a58f7a0692a0fd3ff075d505663081a7a82a2cea0d2c1a5034e2ceca0f8c60a8531f046a3541f86ba4aa4530541b84520aac1778a70a8231a0c93b540b8f82279a7d6d25d1f5906963e081a4a80b1b749ccc6db189106960d281a716823214954935586ba299a5b1c6dd0db62d8a7d6cfad0a660ebc9aa41a5834e06949549169a7322d1a0d2c1a722d24b6c2f392a9034a27c49cf89c0a7ff01fc04382e9086e0ab40078068834b069c8b493bb25b630fc954876d0a9a069406e8397147a1b7448c835d06be0d4c44a8a55127246942718a63096a459a0d2d2a9149e06941ab8b20834b2ce436e854d06224ffc1c589250b2224140d292370d122d129ffcb390dba1dcc188838b070a16441cd81a50f6e4fb637d8b44a7b305c475b53858dba1b6c68e5383a5e64c967a09236941b1b7436d8a0c94db4d841cb80dd0b2215343b68311070a0e6c536932518ce310c36d83d707e94b7644a84e8a5530bbc15541a586220e141cd8a6d167a06942dc9020a24f0bbc3a54a6d8f1e14cc893853c8d8b0f3c3628437001a020403482ae8d8b0f3c31841a7a2d2069c3de86c504da4b6c2278c5d2706105c536876f082e326c96e8c5a94db4ed45ae92dd16e11b163628a6d192d45de8b2925d224f048c2b84a6da2d2069c3628b4714da0bbc9cc4a6da5b60d7453686a71c6d43fe1778e3784d643fc15846c5834e45a43628b369b2738dc720819d1c191b1613692db082e1b1436e89dd18131db41cb80dd22be1d4c60446c5889e09b496d841718a24aa43624d0f82e24652362c9df18960e5c3ba86fb0d8a237c46d880f124e1edc1cd933302e2449c02782b0947b0d7452f4a2f968a113e30f869b0ca90c8e268818f0b29069e136916925b6105c0d3876f270a069c136916925b6105c19187ad24060e5c4f489df28420f5c46c88dd118221fc99d84530452013c15882ef13510c8e19184c9034e1dbc13c826d22d24eec96d84171a1e4df46c9853f0a6614ec92e875f0f121c5c1c381710f8245dc1eb86e70f622464407887f089e4f6451e854d145d4f6606e81a90bee32028bbcd270a9a344a6c9d37d189a0f5c37393ff0ede0fd2687c3230992069c136916927764b6c20b8a390a7e14cc3c4878d0f82343c8bb8dab0a9a364a8bbc76f25ba321a687cd1d0a9a343a51ccc4919121dbc36e915f12321d4c44a84e301ba28e2191c1a70ede09b48b492db082e4e140d3876f04da45a496d841722ee480c1cb89e913c6277c3be8619284212dc46c88e711820c8c99d51778f7a45da96ec6dd27b145de0d3876f04da45a496d841722ee4df496e93c9147a349c6ba80dd07ae1b9c25b93eca793150c66152dda6fa1dbc63589ed189a12dc06e86e7227145de0d3916925b6105c3e08c890ede09b451c80dd18ce))) (q (ReplayFast.packedGroup 6 0xe546c94b858972167c3b68773170a1b6c30c901f15620e546a1913186423d1a80fc59f0eda3ec4a018f48970b167c3b68c7d15663ec4a0186df1e912d8e3b68aaf18f631c463983950dbe08b43b985a50c32350c47e88c1064249847a345c396e62cfc5478b4316962d043b98fb10b6a153489d88a91156229446d8929116650842e18fc90bf617e4137814514a3026c7f848a380a229445b18b85190a16940cfc8a3033e2e5e03282ae970b01445c28b971c9f167c6384b97970a228c0cf925305de4d525c6c30107092e1602884170b4a228c0cf806524a62e44177942a96c7105c21c847d09122d8c6428c8d18f63ec445388a91182236ca10826d18a2506c99d4b639cba30d43b6854d16c6500c7d888ab280a24625b1cc730c3231141eb93830cfe1a3c3a582ef14c92946028841714a22dcc4518b6317162e5425c8fb10b6a229c452889111662e5c5c24b738b3e16945c14b6380a2105c4518065171929467cc8417087210ec5b1808708fa12241e68e5d14a22e6c5b48b8b172a12e45b98e4f04da14fc7d691309cbb167c2d585a51a0929465a9854d1686186452884b91c9e2ce2528cb5f07ae4e0c33f868f0e960bbc5284e4f8db60f5c270889310fa236c2299421009e301e13682ae8e9b01443a687bd082e1f045a38ced190203742d6913b18ed28e60b883888e9b16b40cd8a3911462cdc1cb876d00a2105c3a68c070f7a113c3e08abb0dbe24447d988d51b9e36747d88d88980f1d342d6819b1472228c59b80510f82105c1cb80dd0b5a1db43de8e4f0db6301c47e891104da3ea47d98e5d045a0cb4180838b02e2444463d4e5d96063ec45864e4f8eda365c5898d831b271b7c9f54afb845a49ea3a6c5ad033628e44518b37072e037402884171a861d343768489087a503c3e08013072e03742d6819b0eda3c5457d921b22d51d3602885ad166e03741cb8a390336228c6a1876d082e1d34a07843d010e020404284a1089e1f046c986df1222484446a854d1c6b373c66a4d938336083406e8f99156a1bec6c9828916fa0c641c583850182031c80f8e4f1cba38d4991850b15dd364e0cd800d0022041c03381931b25350e3b68d428e9b105c3a6521b84da3026188838b275a064a582c6df15651d361cb80dd0b5a1db43e08f1506222bec36f89111f661d34136838b02e24444639474d8b5a1db41cb891111aa03740cd874d2276508a57dcafb22762c1251cc0510876004c21c8085010e2cdc0cd8b7d04da28e42d684170f821ef490d8c09288b1b74655521b872e16b49be819b0eda34746c1921b0e9928e60cd8439091210ec0098085010e2df40078107010201a40c983c1079e1f0451c4a7f86ba29a251cc26d01ba16b40cd8417041a364c51c8c09089e194c35386dd0df60d7453f4a39872e16b4136937d033628e42a6874ca8870c041c54b7d83262df41c454418a163822a1fc8d91182469a957c0a9255d50f6469886ea5bb4b74462543b801a411aa14c3a523a54f2e2dc87b4a31f0d4c54d4d3f8cb619541f4914080a3014461748df86a62f7a028c7c100a1069646b8dce80a3463c0d2805111be353c69f876d082e279c4f689b50b4a1b7c1ca891711b6373c22789eaa31f237c69f80511382353e191842503124d8c2ca87610eca0e1c32c845907d206e45cf92689a7f1f040d288df1a9e34fc2d68417231e1ef49e553f5867614429e5c76d192e1b7c48b88db1b9e113c649518f834a463a510c5b91441353e0d288df0b5a353c1cb80dd154e30d42a6921126a71b7c61d52118eda246491c889527e9353e0d288df0b5a1db420b8a8f168e207436f8a2f922e236c6e78a2e8b2316443b348df8f82237a5bbc76d2421237e46f8b77034a2e246a7876d082e27749b187bd04da321455d8b4b0b4a0e5460348df96ee069459b88df0f8232244f6818923ce16543b28ab718d632041c383950dd24f2a46fc7c1166e2ddc0288323084a069420b942913ba06248f393630b2a09b425a876528420e1c46c82cb11220a240068b9f24d206e40db804f01a6237c3d7839509c6150c55648dfa842237c41686db26fa16949a98ab0a8730e544da542f8b4a279aa14c9e90312479c2ca8765156631f46338387072a1b7c9e5c5a50b720e6c81053b581461d2a5cfc05b03722e7c0dd4b77834a2cdc5bb93b5171120f641e8bf4a76b322406e83970b5a1db43e08c81156e153411686e911fa3ea444893a9a7520cb275bc791024614da5bbc1a500a22cdc5bb8eb71a9e0e5c3b685ad0db623f47d480dd0f7a463c116832d06062f4a75bc3970b5a1db421284171a9e301c13683970eda16b436d88fd11820c449b0918f275a0e140b8822d07463adc8f2804f07a61194945c4a70111353e3de8c8c96ef069459b841701ba0e5c2d6876d16ee3c5436d88fd1f5222441a993b715352dde06e83970b5a1db45bb8d438db623f47d48891276e2a9a5bbc3970b5a1db455986df122e0d7446d8a691b9e2b9611d8c8690ff0e6c1c2445185e60bac044405180a2350c2289363285d11469b1942c80a3350c9b1805113c2014462e8051034a105c228844f0f7a21fc3b7839715ca1b7c48b88db1b9e316a572cad115ca1b74994487f95262a645b893b507324ca2228c051034a105c9e58b770ede0e5c20b84df2852246443f87b1105a353c116911d24f6) (q (ReplayFast.packedGroup 6 0x4d446bd876f101a2aeca058c92a1ff4d4490d43238d4e196a029c1a900a2130c191935100a643fc21483e509f244f43e0835d06be45242d4892f226a26a28a4c3e514ce25cc89ac6a701e6452287fc05126a21f046034a2f8c4a1952029c1a900a2014c517913526a22cdc6bd83e5098613cc29f8769266528be02986df226a2a9a406c61f0d36194a029c1a900a601449a884c30f82279c4e0880d2776105c22789eb22ba16e44f1944b24ba4efa406c6dd13bd014e02884c326a20c8c2ca8769035205c420b8a2f072e427c87f940f086e11f424489191222113c40688d5289a45d406981ab1b9e312c0298ab4a89b0e5c3b489171056244446a8919101a14fc6e7923918962ad433f80530e9606ac16a8329054943fe1cb87690986105c2278919101a43fc279917507d60f0406981ab002e013ca2450ff8ed2244446a853f1b9e48e433f835d21fe29aaa24c27d055d427e36e8c2c945f014426193510b2a1f049dd87690352105ca248b41145e20742278b4522ba3f842dc839b167a512c29984f30ebe0fac1c2827d213d512e2ad9326945f105c51754498dba2ce2a23c7c11e3d06a661f805126a227743e081a90b5230d2a0fc35f12e944f69a8913c835306a40288b37160a30dc9a88d7b0ed2130c47e88c127fe13cc1e991e5283708b455353ff8ed223f4482853f28222a9c451868f27fd2c1636d8b04a50b13cc8ba83c12509465e3b488fd120a14fca088773232e4ffe1a98a5d18724e4611d8baaa6bf0d64590533b87a6034c27c521ba43616a44f8521b8f8232120d4c1a9226b10942148051098616541bcc18d06f244d289ec7c1172327042d48b40835301443e084c326a2105c59b876f03524e1478f8c8d13e218641cb915f11fa44741368fa911821beca0d8c9323ca2e441e98bbf09f20c0c90d4f1f9e3e284c2d38a329e3f16bc2d48d169723130c78f41a9966e01443e093510352301c02893511e2a130c2ca818d277e105c3b793bb072e44749be86ed0df609b49ff941f070a1d7c3b183170e9a2e420d4c7c126a206a4603c6c5188e16bc4f346c58b4e16a44ef41a9882e4d443b787c10986301c0d49391223a4df437d826d1e3e31fa0d4d351082e4eec60384c303521b1499d89eb279e10dc040935f05620abc177826d22791b1629f854724ba278a0d4d351180e1dcca0283110ede4eec261859502e2105c1cb88fd1232244488e937d120a203479b86fb04da0e141cd9021208206a48cb86c504760d148b28a628d8b1b1493a8c68835314fc2f8917501a606a2603d40506221dbc261841713d20e5c48888d51b9e321c3c793cf0ece10dc30a808122be4d7c60354398f1e4c6aa11c8d9119b233433349c5938a2d842d789ca938b169c2d489c49e3f4f3c21b808126be0aba0d2cf1f1f9101460d2805118b9500e69b85a119e93f8637d8dcf1fc247da028c7bd00a14fb6188878b0ecd4fae5f08288a6471b7c50bc5b522b9067e0cf859d0b46285a0cfcd330b522852028c1a500a2105c99187c118aa315c2ce85b527d6067c2278aab18b61b7c8ae53eb882e310436e844f22ba316a9e8c47d1eaa10f41e793d0a7071b748ae53238f8206949918051082e4e0c36d8c5518c2315c2da915d27d6316a45ac8b5246d4fae0d2835306ba2ebc11d8a60a75b021c0428423002e0ebc18c8384a7570bbc1585383834a316299dc6db1b9e1a0c9d55323834a2cea8aecdcf1fc22cb289dc6e911c1364e1168229147d207640e89c09af70e5ca1c4bd78b5a364a19cc3390a212e461a98bb896af0d4c5eb479fa79e0ebc1c2875f0e9b19f43508242834b1ef40d2464187ae329a0d2c7c1034a1d3402886410f3e503c21d8d7b13da31dc5ab8b9117112f863128658972332043b984b90eda105c7d88be122762e44453867f0642116447386150ca51e7e20b879e8c6f18dc7a3479f9af6322463b8b4719021e7c892c6e9156d3b1e1eb8f8a8f3f1db480f8b1d072a4572320c051034a35ec20b8641033e10ec1e783c10ca619fc892464180a206946bd8c890f3e19026bdc59f0b4a35ea3cfc051082e06943a689ed00ca1e7a320c41708760f0463b8c81168e16d48928641203e325a320c63f0c823b1a90dc0d3065906963de81a49b27167c2d28a248b87248c59641a58f8201442e181a5089e364c71ec59f0b4a31c26c9c4171c7a31ec6c98c849c7b105c71e876d23622ac41ca86df1c6b245c46d8e34a42305c4136838aa3631db435a8d43955e0e5436f891711b6350a814c39b236138f659f8b411f6216d471e88ab17423eb64948b2c9c7b3ec42da88ab12524fb49664b8d92323d1c44a832109c506962e18b8d034a32140288417089e33446c9cfb10b6a22ac4948c93165b1bec3bd87b4834b1d340288d93034a167c72e8a2520522e5a0d2cd930eda01447cc8417033e10e421d8087079a0f3c22786550cfe31c462386dd034a14fc2a18cd5197a2cb41368fac834b48dc48181a518fd364e02884170b4a153435a819f08760f3c22786550cfe48dc48188d7188a1b746a1cdcf18e92e362e18051082e2dcc0cf843b079e38f432a4b8589722dda550c35315412d8e1eb91728d6b12e42cf87730eda3ec42da913b203e22ac19089290d6a1d6257dc39b171a239a451c39515f5170e451874d0eda014420b85c316c6167c5c28abb190a) (ReplayFast.packedGroup 6 0x14c1c1843b07820f3c1e680150872122404381a91f32105c3cf8b8b16d22e5436e85b522ba2e8440693cf0e9a2e6c594875f0f1a2e0479788a91156236c4949421236a3f0a3cfc05303520e0c21d83c1079e0f340078015087212240438f9900a2105c3cf8d5309f203bc46e938518f6465c3d048dda88a23724e7c9cf0b42167468b49cf9afe169c68648dd882e113c63d87a1990a285c649479f80a60e0c21c876f0876004c04280870352105c9c38b7d04da4a343cf937d270a31ec68e8d97272a16d47a6479f80a60e0c2f5d40f087516267d484a38eaa0cb21c1c1a9169601440d48053082e0e0c2c492630bd6128c3b284c51e6610f413e8087010a0e141d7823f0736338c67486db1fc1128e1c1858900ca0144029926309464b24a2489ce894701442f58f55150a4d2427c84a301de15ba2c4c38300a21dbc0d48053082e369c3cf84b50eca1314260843d010e021425089e71e661e8452683af1f560e140b8826d284223744558c7b27221622526c6db0eca12d420b823f224e0e6c6c18a4d24224df23d0c765096a06a43d0844f19191e86028805303521e8420b8d2d07ca45241c2838b073605c452686df159d2936488934f1ab11e8620b87ab0f420f94227914910fe360a3cfcda70ede105c3cf8c8d0db6186452688fd12223ecc63d8c85184e43fc81bc22d1575293663d859d19091e7e9e8879f062e29326d3c3951575360e6ac859d1fc236726accfe11b1134b66c18d9716264c8c6d34c098f1e18ac3b34a4d87ca452427c846503620e2a3d0cd830b3a365a1c1c0510352014c20b938721961b6c3d08383251a4e1c3b789111f6631ec64285b524ae44fc3a881712652408a3d0d387082e35ec9be826d0f42105c9c38d7b26fa09b43b786db122e236c47e88c111c222cc5268c0907a60f9c1e091e5087a08b40438085286e34b49d64c09a70e13cc27c8c7b190a3024232802d206e019c03f8d591fa30ebc7d54c098a7e124c7e84a4d882e4e1c6bd937d04da1dbc36d891711b623f44608c0907a647941168229286e08ec5264c09981213e289ec02d0146019a865c05303524e1c028913d0706432c64653918b8216d46b55387a70e35fc2d18a32a70f16742d48a28a27b01440d48053227a32325c1cb610b422e0a8cbd3cf0e9a1e342b751279f420e12604c311181203041c549e780c20f9c2324975983e005c1e08465036213e23d4c38b070e0b2c144479f87ca4f44a0791490f3e119421e831100c24eb23cfc3e527a2503c8a48465071601840c28016835306a459b457586a60d7c4ae41a98f82014c2ba843b07820f3c1e6800f002a10e4244847d010a021c3d48f9900a2105c4ba86db13ce354c27c853f01de4ccc8cb83951d4e06a41ae879f120648dc1af867f224e24e23cfc01511ae5084136879f18713a9e1af894493cf1b6c0098015032623640d489eb279e0ebc753874c92eb014c2ba843b07820f3c1e687a900a2279c27c80ef06ba0d7c4ba89390d4e194a999d029188e168463850298b3a350e2d38c44984f1d5c92b49e7882e279c4f489e513be113c2da86dd22ba27aa2bac57500a6309c36d841706a606a461c835d27222972613c7c1177330d457dc59d186529fe7a0879c8f431d942638c27273a0e2a2bac7c100a21ea402985750f422bec1c185eb24a60bbc53f4afb8ed2105c57d8c7318fa2acc58285b5072a24448108fb3073644fc92b81710ea64ccc1c44afb8ed2105c1f2844f2292350c1a9835d06be2bec2da9029072a1b7c5dc502987ca28fc4a286a71e4703bc9714bb9a2ba40848148bb895f72ac463f8bb5072a40a490447a18aea01444f4913d0f424aa49cf457580a215d446c85eb18e6167463e48d993ca16744f345eb87ca50622bac7ab082e15d42ce8c7327a2503c227843d18ea122437d915d0b7217ac2f48c6328963c8a2bac7ab0ed2105c63e8c7107ca113c8a4877318fe18746e7915d1fc223642ba8afaa293503c9c393ea939f273c6a94d2d80220c5c98d83850f1e0eba3d4c76900a6105c0cd83970f521b6c30c9149087210ec04380851a5a004c9cacb7d266709b48af51498f8201443d480530c321b6c1cb8769082e486c8af891904da22ac8a482ab05de0d745338a650b6a44fc810817126530e6c1c45149872e105c3b4921b223a1bb436d88e11246246445588fd118218648af826d033630d48a4933326520f4ca0d864ca6534ca42325333882e12d42608c2724ae0e6c9e653298ed213cc27c853f005a48e4033867f2769452636d839727fe2a12613c765098a131c613838c8f53014c02887a9087210ec3e0819b010a021c0098b7d04da34b41e083cd072e1da420b914918fa31cc62494050b6a457c7a6c7531e9945261368d2d072e105c279853f213e4e52696c5a30b5e16a43e08d048f53066c02891490f82486c3d48d2d26520d7c78a89751812131c07284f89acb17046b2532988b20aba942c763070934b61f28d2ca437168c2d48c70a29301440cd8c37227b0f949e8940f08ca10f40438081010a4fac033800b16f944d647e90ff9f522304196933b0c9906a63b486fb03520c9488e437989864a120d4c683287e373a029c05126a206a40298379288e2d2c4f8844f0ede105c1cb8c510dba4ca4649437980a62d2c02884c30b2a1094214805303520de487f841707ca))))) (q (q (q (ReplayFast.packedGroup 6 0x246481192451e6e22e41a9835f038a4b342fc82bf01360e840f9885510212c2e61d8b0b1865342e30e86fb236e47da585cb0b193b0e545534b0b8ede2fac20c8c2c9603151c2a98c9d1f7225fa50bc553142e3ee44c548b7835245b445b8d0b1616350a57fcaff1b161b7c5804aff8db21b9457f4b0ba32203e458586589a87356c36f86d9163d342e3de8aed134b269436e86df15bd269658e86eb1a4d22de45b915d116e45b42bd876f282e26946858d850de2361c2dc877d0f6a248c6a188e09b0f31ec6ae8c629b0b36345c08d5d1222357c79b85b927c64fc46c24d0b8ede342c6c58d8f0b4e35744888d611e6e16e459693f11b0d26960d4846300c22c2c8aa48b7a2da15ec0d4859d0b6a348c4d18395150a22dc566926708322aa245bc86126ea124c45988b71162235c3e88f3715721bc43da87bb0e621d3c1cd867f0d7e194c13692849347348c2da859d0ede245c488891911b63cdc7d988b926ea268c5f58b2d0832269437887b50f761d3c9bec75107361afc79d8a3984da28e24d2cd2927e234824d1c59d0ede246445c89111f663cdc47e889b0b6a26949f1937d092e17f42fc853f029e13cc27d875d01de269c4d193838d3a1e929becd2727e2347a4d2c5b51b6a35746b984bb209a41040b8839b1aa20e1c5f987651f4a13cc2b289a4a6eb218424985f90a7e13cc9a6c76122a9348e2da859d0ede20343de8aed1b4e244479b8b8917d62cb420c8d22a2db06a42bd8b99173b2bb45ce91419e3a1b7436f8aa89a132bfc3758d089e3b2adc3758c4c973b2bb44068b9d1e3a40a48a0915d872a2aba8a0c76f12223cdc1af897118ea3ee45968f438b72318a78ec5b51e3a0e545548ab50832457278ec5b50b3a1dbc5f5891108323cdc67fcb2d18952e7619193968af715ec6384b0b8ec218943118b9d09f115ee454857b07ca320489f8b5723661dbc64186f11e3a245c48888db1e6e3ecc7468d17161633fa78ec3e526652c2e1f583e3098215648ac80e722821e24577c017062e1d9a2bdcc81227e2d5c0d4857b1ad61ebc1ca8b0b161a2b5c6ae841915dd35ae8d9876f1ad61bc499989171222236c79b8fb31d1a345c6ae8cff99fe17049a64e8d8de210647a1934f0d7a09b41cd8753071205c479f4da38f1615943d24d6b9a2a368c20c85a11aba24446b48fb326e915ee3b788a910c2118c0528e91092646cc9be86f10af606c48b691911d1a1df46b5457b8af6245c3e891d10e613a4624184b09d1b13e48b687612722194c33f8f9c8af715ec78e85791d1915ee2bb857b1d214df66d18d5d27e235a438a92ff1b3617048ae8b2d124623842bd8e910362464627d84f90f4646425bdc4190b422dec48b891104da236c79b9395070946ce36c86df161544fe5ab8b989c6b1bc4481890111ae3cdc8a7857725993576260855909e5309e37a86850e612d5e63881a916ae32045588c270832311a6accc8506a62ed2613c6df072a1dbc2278c2699fb12342064c27a66638d25abc3e515db2184513c7430cb506a60d48487260617844bac08303ce3eaa0d4c31b0351161e1cd8d5087070a4439941a99876014c20b93511f32161c5ab8c27070625d421c8489144e2fa45808aed15fa1b640d44be98b6a499c56e9383162d2d5e2c393511f3230ec3b78053082e0e5436f91b316ae0e0c4ba84390912289c5f58cfd0b4e245c48888db1e6e373c6c38be91aba1bc43bf93ca99fb33f40d48d0692eb0f944ba86530f46354c2794beb8b3a44fa5abc0531876161c8d993510dbe0e543b7841716ae245c3d888db0fa220fc89f8beb0de22dec6ac86bd087618543aa83cd078213e4069832d0522195c994c67f0e6544fe4888fb3122e236c2da913f24ae05c43a987510d86408c136932896af169c2ce8d5916ae273a6acc3e51ab149962dc85471e712fae5f583531b1d46ce36f839526a23e643b784170f860e0c6a8839b0746499451391b3122e244446d8f371fc241049a78d6ea36716747cc8a270dbe105c7f08c748b0f30ec029858695df2bbc25d85c1236616024bac76112e9161e55893510ede105c1ca86df26fa245c48888db1e6e3ecc6418c710de2453c9a786bd04da0e6c3a9838902e2161a9bac4bb26e94e561cd934ea6fb1b7c9a88f99082e1f0c1c18c71266631941f285c127e2457463f535d87ca29362b28a4ca69f1bc435e874f0f6d4d260dd81b726ba10948875323973e0222919c76f11fa245c7d4882b065a0a8c0279232a637157c946c6a31eed498e06981eb036d48463c491ab8cfe1e928cbc6a90f4945267d09362a03b0e5480e4d5b9b6a1b9458e4d518622449a69ccd391ab6354289ac5a50b3a34e2865c017062e4c6a692c22d1f152c6e30b91ed117a230c79b88c912124f8c90584ff27f52b6e56d8d250dd62c6a7a6c6e515953cbe1e0843a9b2f24446c1c77b0dea16e48d54adb8dc61b9456d4d5b8b6a4f8a1c1c4c1070535666a9897522a9354e3b086589a5b33ac3458cde961f34b437286e1161d34b66d486e9163525d61f284f90ec618941e787a9087a0304042847d12ea064a613c0530f852e6e094853c9703169c2ce8d08950b0e5455b4a4d81de13ea50bc5471985014e61d87bd00a523761ca8ab491530e5455847a1872a08b489a479f8b6a356a3a6c04902d90e0e2ac9412835316e48ae40538f82) (q (ReplayFast.packedGroup 6 0x26943b783111b4e336c8ad917923631ea4006801505060fbc9f540a1836e06ec050806aa2f324644558fb4a2b726943b7891911560c441c58fb582e2344c6684f63934a1dbc69e8d471aae2bac67d83951aa53426006801507dd2e165c285a70b3a33c25c2ccf30b4234ca35ac76f026e3d8c1e9915b1cba1ad48bc867f0f3619440b891b1170a34249758fb51a252e165c28c32a36339745848b8518e145e672e8c350a9a48dc91c890323aa34228aec75116ed456e3b7813703524b6c62b8c5d18aa2aac62084190dbe2faa89fcc9b0b4e32c27b1c311026e44fc8e88f630d6a267c8ad854d1cba1dbc91c4f6386ba39744068323272e29945338f6314bd1ad61ca88a9150a2aa455784190d69342668486dd0dbe2b52689c4b924312c2658486dd0dbe2b5a584cd130dd62c2289fc76f03524b6c8ae899f227d45760d483231ffd456e3b78c811906311c5bd8c70a27f317c62e8c5516f631027b1c41923613d3e1f086589d971a7c32a4e939b4e2d2a515ca2b131d38ee99b86d90dbe2ba26e6c7690eea187496c93fa9b9701849d74d39801e01841f4857a9457153c66d4a279a7235520a4c6250c462d5a09bc1370292194632a83498ec618943d4414986921f0c51383e107d204dc48586510292479c26485d914561d7c3c8918d0715242e1c3831716ad05263e186a70d3619fc09b8349144e0f4c0d48dcb0ebe1e441c582cb075e1c5c04281e703b2177c29d81b70a7e034c0a48b3b16e6242c2744dcb8f86289c328813707d20f848ce8a2a921722544859237169528ae56d87668a3b041469141378f86289c1f083e9026e14747b1875b0ca9147609b915a8a2b4c9c61f414982922efc1a78a7082930d741a98a54826f0d243e18a2707d20f840d486510e861a9c0a4930308c206c40d7827715b614543b3851d0f2214bc0b789d91b9604da28ac5270a2a3d3c6e68dcb1455373609b895312fa0dfe1ae893882931f0c3538743035201442308277035e06c41bf853f02de28ac0a48151029e3732515d13f12f92766430895286ff1f0c3538349144e1d0c0d4805108c209dc0d781b10d361ce4328867f03020fa41f08a2b06fe3d8c3af8791070a2d5c14189d90a4214c40b7813722b928ae13b81af03621d94961816f16ae45e429481371f420e141cd8953145638ec1948e931da217cc765515da2ba254a8bcc185030214ec8bc8128a58715c428c8164a2f3060411e89d8a27f30d42a6898086ff06041bf87670f220b3c1d74a27944e196c9ea874300c21174a07913f22f20e2a513c1a90312060451385e12606120422e434983520d246a7818912ea178c2128599233b1d948c8cfa1071545b6240842508b9353e6a79364923f247c91b4fff86ba2982515ca2b19013e0624385e293b3016c8bd845b092202223c9c79313b2467465d4f219e423ab42f98f268f2732c466d854319790d261a481a90f863e041f483e10f253df61f08d3e8f272b6c5ab80110c4a134c3b3844f0f250d261a485db03521f0c0288f8107d20f845ab8011020a1f0c1888d23030200441f083e909a650e420885db047a34fc3a187390922118402d80888693176c0d487c300a23e042b483e122da3df41f080e11a7e0c441f483e10e861a9c32884610ece09dc7ff81b1069205b28b6c31107d20f845ab80110c4a134c3b386250caa1d0c353846104ee05bc0b581af06930d245c4515d826e15d44be4f818bb63e043e1513fa7d60a0c5ab4f818352289e0288a2708b93d8e3818b56835336140d48b369e3b2d6c2a38b509b1f187437786be9b171de43bb8b249b0f19f411c871a9b0b0c2c8944d6b8b7216d45bc4a9995323c726adc13b0a21354e20c8bea9a8741045bf4d23916e0e1c0ec81b697d31bc479c4b9d9aa613e25afc5a70b3a2d7a5c4cadb070d2e062a9854713052d5e56d8017161706143d4454b930a152c65e4b0196023c242fb8e9e960317c42f78e9a95df3a7478385f31e192b6e18b8319002d2b0e561835106b62952561c95d069e24e24d1cbbb06a225e2101cf990872080c29e48618aea21845df48b7836e06ec050820e90c30d444be457ba586118a0d4c1a9098606242cc9351090e15ec4ba85e309e6147438191790f5115ee1f283c1086d0b6637892cc835306a42bd886105b2450458542d98af60b6445b913f19b522de1f583e30bb613047c0855909ea039c00b8703862e18943b342d9835215ec43085db098213f41b58d5d09e6146c28e88b715862b6c4cf870305b2361a381c99f0e06268c1ca8adf163e2bb620c92668e0713e407c80e70e060e5455e841917d2187c1e88aee95b72b0c2bd85db1aba06a44308b9d134a348ca0b4ac3916e15ec2ed8d5d035221846388b57227e35ac1ca8b0c916f15ec2ed8d5d035221841b58c81116e267c5c08d8d163a0e544d148b7973a2e22430c3e510c22bb47b1457b916e0f948a0857a933f2b6c36e86df0db22b722dfc497199d16f624b8cea8af722dc1f28b0b0af50b6664f915d0b4e1dbc4888f3705b24b343788cce85b316e42df85bd0ede169c4888f37122e1f443b9835306be267c37884970e6a1edc56182d92209267e4cf8fb91ac11c0e2da859d0ee61dbc0cd8beb12222464811841908363cdc45c8b01259a17e42fd835f0e0629425c0c19b1702285c66687730ede16d456583951222) (ReplayFast.packedGroup 6 0x3eb636d8b0e9ee73e2493748c7872a08b496282a3105a231a7b1c0eb00c206ea79fc1890b32450c21289750bc534ee2d2859d1a7534d62d2859d1a692fce2d28bf29deb245c30c92209ddf07fc0594e8d891229b421e4af989722be257fcaff1e752be679d88a71122275c25c8af88ca319448ad4e5d96a208b45604d1998b22cec555876b1145137e26f8d189c771ea41c580111c75393e87084149c770054269821c9b371dac93d4d7d8a6e14e424585e09aaf06dc0dc802d0209353e6568549130134f665e8545130934e604085e299ff0d5c4ae4cf3882e3f3a57fcaff114d2fc616b8a648d6f167435b4439890e10e25f6c2d70e652e7e265876696632cc46894b858b6a12e42d2830b0a9a2bfc45389251a263f24598c17107364d1a57fc89115f31a542714a2791ae3cdc68545bd8b7a329a485cf8f166d04de7c78137166d22a67d985828d2b034c1984137863604da328c8a711224baa26ec5b927c508960508149805e06ea09bc225026e06243284137844a137409b8149072a2a145578f631552106493383498f7a2ae20a4c22525aa05220d4c8d30d2905265f6834909ba05243b7899f0352237c470892318662fac2da841919fd05265f68349044a13740d48d390ca205c4679814912160f844548adb0ede244446a8aa092171dbc2ce88e11232248c455859d0b6a344c5968c5a829334e40a48652915306a4352c5a518a90d2611284dd026e4b543de876f0d4a06a43288171069244d471d8aff0b6a344c8218bf08d4b1ef40d4876f0d4a267c69e817106911a9632881711a721e2c0d49135069238ec57f8d13114e0524448865307a62cc49754349a26a238448c8923115622a45134225993a0894352818922922e141a4897510521d942cc8487281a10da352c1370d4a089461d86a90cfe13740d488df15f21dbc4cf88e111da4e3437887310a3b125c6164225987604dc35284dd035214740c48d4f069225d4485865907c22b6c4148225150f1b644d2c6df1599242e0308dcb1ee606e2414c38b231a0e1a112c18912ea16c41a486a50d3a1aa40d4831127da0e2c1c384b50992162c136839b0cb2178c1e9848108c2013c3b782250b4a2ddc81185410e9b1dec6604225957e3bac3dd89231052235c15186bf044a1874543451d826e1a9461d869d09ba06a469c8af90a3a05c44d287630cb20f8456d451d9a7204dc3d186a903520d2432c83e112162b6c1c587a9059600441d78717173e14740ec874c95f304dc61d869d0d4a13740d48311134a05c457c49a5934a33ce3d58e3b15fe1b6436f8d130b6a2c5c4558fac934b26943b785a51222235448c88ab1a262a824d2c76f17e62aac48888d5134a316a5f9c59d18a92e160c481a906222e125f8cbf10efe4c343da4bf197e64f8c5f84af986224642454cd131999137626e88a919e61dbc09b8c810f7a2be43284d3d86920c443d48d090cad34ce2d58d1495f32c2409b867f0d521a7469988e11232244447689231156235457c91490b622cb463f4af9a5fe34f43998f3f15ae3a3457c4d3d9afa34546cd84191b9d34ce0d481370d521a7497f8cb10cfe2c2446f91490b6216ac56b8d151a223cfc7ea8b2c97db1ef409b44dd915204dc3b78cf309ba32043de91b311c2248c0d48d331a9e16c472e8b2d0ca23bd434e87b50efe2fb2699ccf30ca234e409b8cf30ede22a426e8c810f7a46cc470892306921a7497f865907c2242c1cd91f718fd137609b8cf30352320469e8e4f1a9e16c43288e4f1dea1ef43d58e5d0d524e3426e8f3f156113763de869d0e2a1aa417b87ab1a66355c3b284dd0b323bbc21483e915b53cfe16b8a669deb1ef497f869d0ca13976188838b070e1944136839b0d3a4bfc3dd892311ae1afc30e8cd49a671bc43288be5265133ce0c481710ede06a44548e5d1612237c47089191222248c45588d5190233cc4548c710ede246445584b91e7e311a679cd3319e610647468dcf1a8a113c6a04e5d831204dc3de8e5d1a7a32048d98c830de23bd40c48f639a72052432a4ef591521dbc48c88ab11fa224447088ed02e231c425c9111082e19fc35487a30e62124c22e846107a606c40d7827709ce05bc06d89729cbb06247278d3c9aaf1aa434e87a305ee1c5477a4d3d8352315a5f2c8ed11d6235c79b87b50f761d3c8db4bdb91da23ac46b8f37229e46d49a74b5d8b4e16945ae4bd58de21dfc3da46b591c2248c3da4137826e06a45ea86b497b3238449187ba97ab06248a48b850eca1664a078bb3890e10da5c2d1b107150b662d882d895d7309c8f093fa95972bb459c4aa381b648aa550caaf134a31d254fc26d2885269690486fb0c3a46da46fce5d17091ad635a8b368d6f451c92b46b58d6a04dc0d488df1cba356435b8395159e0e5455089a5072a1eb480f8419159526961ca93d88d6f2a7c4d28cd10ede244479b89191156344c35b8f6319d91ade3b78d2717b62fac3bf85b5060615fc35b87b4953f2a7c54ec353153a1bac36e8aa2953b2f6436f8a9c953f0d4c5d9835317822f3c20c901e91bf237c54f8bdd06a634f254fcfb117aa0e5454f8aea97ab1dbc5ea8d571aa633ea5eac76f17aa0d4c6a98be49f633ec437586dd15cd3ec667b86df15a1237e46f8d468d6b1ad459b4f6388323ec235ac1370d6a3d8a8adc4b91e753d8e0d48f63139e))) (q (ReplayFast.packedGroup 6 0x31245768c728693157c3d2426f826e02e413785bd0ed6137c1a485fd1aa630ea1a4c26f1f1e20b41ca8348905b1ef45a4457f8b3a24447d988e112461df4820904d0afe0e6c0b893e88bfb1ef462745bd8fca09bc3de8c7884df04dc05c87e51f1e09ba151c5b50b3a0e141c5839b02e2408c3a88f3a84df137c814826f18660a8c2da87890e421dac4168c4d168e16f41ca822d11c217f445985f90a7e053c4bc8fb923563b1c62e426fa0521dac7a1826f054620b461d426f84de2aba416c83f072a2b2a17fc4970bfd0a8e5548aed156d02e605c8137186d07b62da876d11c224a449182fe817304dc3de81f103da1f9405c8c791f1e229c7dc859d0ed61ef45a48c951572317c1ca822d0c3224a43d8891717d61ae441688c3082e0a8c8f2804f07a6118a453cf8f0fca1ef409b81f103da02e463c859d0ed625ec5a48c9515720e54116891711fa230c44891e507a635745518c5e907f16743b588e11222248c7d988d50b6a186437887bb26fa1ed205cc1370f7a07c40f687890fca229c7e0855f1f72268c55385b50b3a157c7e0876b0f121ef40f8819b118e28dc5a38395045a1ec44888917107e3ecc4618d1302e246ac324874f0eaa186c811832d01723b6251bc5b50ed618643788929072a46ac14d88eb17ca3cdc1888bd51641268e3b58aaf18ee2cfc62a8395045a16948d5927a914f2a9c453876b026e1ef40f881ed0fca30cc2ce88c713462d1c4bc839501b6490a4d1c1370fca1ef40f881ed114e30cc2ce88c70ed618643788929072a2cda494c5b50b3a238448889231f6623543dd8d130d7e0e6c51c48c798761dac3c48c2f098215646ae915901ce03e41ef90cb166e30e434088a2914f2a9c61d81370f7a07c40f68fbf0fca30cc2da8c2f0b3a1dac37888a711c224444918fb316621eea453c7e5026e1ef40f88c330b6a0c2c3788be5114e231c14dc6190e660a4c14d91832221231e09b87bd03e248440f648a78de21f9409b87bd03e207b47df8c330b6a30bc25c859d06161e2429f88a702e22bfa453cfab0716407c069826d096a28dc88841f1961e1b6436f86db162107b63de813703da322c0f681370fca1ef4463817103e23f043cf8ab318e62d0c57c876f153d07c63cf8c6703e231ca0f6c8c702e21ef43f281ed1f821dac4538b4918da2ae463c83951345229e7a18929155a2abc4538ab692533d0c3b58afb0b4a167462a8c7712522cfc5268923045a0f4c45f91e495f73d0c1378af912223ecc8268f3b1a2612d47428c5295f30e5459e8b47114f1df482686f1164509be494901d167d07b646381710f7a1f940f68d43155a2ae40f88aae83db231c0b887e515f61ef44538f430ed607b4470891112463ecc49481f11e7631ac3a8826e9253318c63b877d04df1bc43da41ed8f7a229c7a1839503da09bc0f88b3c914f3d0c6368c7912f612ec82688a71156226c4948fa52082161c5de426f86163d0c0f681f115f20cc407d8c5283e31df425d904d114e22ac44d892920821ed41cd86f11aa22eec7d2897883db3d0c6318c7712e21df42a486190de21ed44918929117e235c45c91110d7a17ec2fc829704de07b40f8849523ca1fa443a9310934716747a4904c918f1ef409b88c71f9e04dc3f287bd118e268c7e08b430ede3cfc54fc79f1912319c6458c730efa1bc42ce86b4918f1ef409b8fad13461f9454f8b2506221e2c1c58e3b04da03bc526856503760f4c3d2804f0cfe231c5534b258fca176c4d18a9f0f7a2c941cd838707121d94180831704da0a241668e851a753b6611692329a771dac7a18d3b15362ab455c8aaf156e1dfc7944d3b872a08b49198ed9226a1bc469d4b258fca268c54f87bd1649410e2d290229a8716d48504b258ed63d0c8b68b25150a31dc5dd859d0efe408a592cf430ed6186437887bb1246249446b911104da0e2c3b28301164a2a6c5568aaf0efe12ec4734b258ed60e5411688e121fe2fca54fcfc10f7a35ac54f83110f16354471d839b149a15945a383d30f4a19fc93788bd1e6e350c37887ba953f3f046b587bd153e0e6c1c38301164a1dac59f8b4716422d2459e8f298c322f5425d9214953f3f046b587bd153e2d1a592c77d0efe2c9254fc6190ed62cfc5908b49167a1dfc7e186f10976248c46b88f7153e4442742c0ef1587159427a49a38f7a04dc4d18fcf026e268c3f2919106162b0c82149a38f7a04dc7d689a315870e6c8a749a3a2921dac3f291910ebe0c4418c812d0bb61ef48ad8f4322da2b0c4d187a50de21a8c38a8f291d0a050c4b4515ba29246443b28311062e1ef42b58c1f22b6020c03e82fb008e2b0c8bcd24704d526662da85b9133145b67a18c6d157231e43be83952581456e7e882cf229f3e841c44f438b6a3d0a8a4d191228f0c2c59b4fab836e22dc04181d91f55410e5a1876f1e7e31cc3cf859d20852cce59991118c321afa821d3dd18cd3cfe1ca8ab28fcb06243f28f3f0f12479c26485d90bae166480f93bb086e0c2c1888319001e0f047e880a11aba01fc082806b0abe06e40a9c1530a713cfe0c4919d1fa91f960c48f3f0f12479c26485d90b3210a480f831115b601847e88f630fca06e280fd2050f513cfe0c481371e7e1d9426184cf0f5200341f9914912ea45b42f14fd58312450c2cc89751f013f3e58786d90dbe2c427d8d3691a5d) (q (ReplayFast.packedGroup 6 0x10942e7936486730f5c64f41ed8d021bbc14b4137894a127c04440b98b8222aa028c13700a231f405c8051026e32220a9c8e10b8502e605c8051026e07b402881370836054c2ce851100a204dc21c8d3482a7106c05c8051026e054c7dc8339283e2d0a19cd12902a7106c05c8051026e10e419c8153160a1da45598b4318e60e543b985b50b0e408a21cc1890992242a20dc051026e106c2ce84390a231f94639443980a204dc5928d34883704dc582841b0fca02e43b48051026e10e4894841b8172014409b841b160a1da419c843996863cfc6338c731e8622aa20dc13700a202e420d8189070e0e6c21c86df15c62bc48cd9263144110e60c48439070e0e941d1839b1faa12d41c5813700a202e420d87691f1e2d0c79f89191f62225427180d3036e4d240f58c4926c910e609b805101723e3c0a9441ba78a151c697433998b22e1463941ed86220c2c0a9cf15168502e602880b9026e3232028caf302a6014418880b91ab1054e05c815303da0ce450b8cec867301440a9833908360c44752441b867207b40a9805106220c043b2876b01722c8c5fa8b1d072a1dfc20d8d8d0b3a16d481187a111fa0cec1a887531136269c288882c8837054c05c8b1d072a08b459181ed00a20c4418c83170eca1dac0c48fd5228616642eb8ae701a603e441e80170b4e10a469341ed8672014418881ed02a63a9219cc05102a60c2c5a342038872080a0a9c051156e0c44579918f15e6014419c8153156e0c44185876b08360a6a579d14700a1054e1858bbb02a5106e2ce841a86732adc028831106162bcc5f58b2900a20c2c1888ab715e635ac6c5861906021dac05c829b1e3a2cf459084bb11ee0ce444c93f51f851e863b587a097d7167414d4b2995e62adc028831106160a6c8c7876b0837228c1af879b0835161635e92790b092ade0f68b291f72014418880b910c22ada5eac72f20492eee7dc831106320c5c3b29351031216642ec8fab1fa203e403f8017041e10a45d8c06b03712ca605c8abb01722adc6d381ed0c321b6c02883010eca1dac11690ff11fa167463d8af380a21d947ea4ae789f206ec22c936a956f01441858bd4929f1e343b38629263122ae25d891926f222ac1cd8d670b0501460288c348fcb130c0c487e51217407c3c88b28913b167c57f42a387be13e20d2c89d0a21014615180510b3a242c0d285470aa6153455b85b517622bcc4a78fb915cd2ec63b9876b0dd208b41ca902311fa24641cd88c111560e1c0b885830ea61e6c3244ab7854606942a68553121601442ce85f9156e251c7dc8aaa956f151c5604aa18eae160a2fcc76b154115fe0698c00834b242c02882a3017206942bf85b50b3a2adc54286e906a62ec48108bbb0736454a2bfc76b150a44942da859d20422464635839b1156359c82641a59216014415180b90afe1b6c1ae859d0b6a3a9c0998fb9083628fc55584b9231e0694a08823b1569106e2ce86db0b6a467c3b5819b072a23845f58d5320424914459841b038a17e404d81f30936206644588189d4f16742da8ea7176340842c388608aff2a9c36d861906ba16743b5839506a6228c5f586830afe31a4531823b17613a9e1ca8ea695ff1bc457f41a5920624044528f37034a160a76cc26d11ae4442576c6db044e2bb2763c09b20cd2cc69af895295431e6c45146a5856e02747ee43399246249447b889b067101460288b310f221a94260901f031230ca352cb3100a20a8c7c78ec7167e2abc1ca86e90ed61a9448b88db06ba31dc550823b14c93b1e49481890992479c1c387a90b3217642eb83a3001a0054991843696632cc43f28c3296630a8c3b98b31164a2abc35286e9072a1dac47e8fa91232225462a8c7718c64edc30c84b7226138ee2d28c2e9a77473c6048b5696633e3c5928b3e80a30a8c7c78d3b05463e3c59880509a770a6c594c1891652479a028c2a31f1e0a6c05c8189105225d42cb80510f852cc63f2829a85472cc42ce80b916463e3c3b58b4b1b4e24644558fa10545344e4308b4a989316c49224c0187a613ea5eac0b916952cc60f680b917aa300426087911662407a600c1ed01721f9463d4bd581722cc40f680b9105225d49a88c7a9663062463d4b298bb220a2587c6db153d268e63789a30736449a416cfb91ae907b609b80b9191a07b405c8c8483db02e455d882d01722c3c7c78b2316620c041888c970b4a31ec3b58e9312223ecc6898171097218647a38beb03da1dfc35c8ed916512cc605c8b0f16463e3c4168e930ed616944888fb31f6a4642416cf8f164a054e0c487650ebe0c4418c8fd5228616642eb85d91fa201fc416883f086e4eec00780a100d606e40af8152964b06248c84b238dd21b6c58e4b0f81723182585d18f151d2bfe34582968537509459f42978dd21dac14b88e1122249ec47688d50e660a448884297853623b445f88d7245e0a5c8884afb98024442139c2b504e52be604e872b05724092576c68f153d2b2e96c879c95474a242324a9f8f3a3d049174a3987ae32a251bc3d7194123ae92088ea93471df425d85c123ba1ee205cc0b9186924a60088b0a918f15ac3d248a780c206f241fc18908523d8c56d482d841e355a3f2c4c31fa917f637a8ed48b7b15648ac426f8de21a343da9001245d02e609b826f01721ef464540b984de02e43f281371912) (ReplayFast.packedGroup 6 0x266a4bac9d71a9d24a67a18c34914700c41f781050612248244ec5c3166d20b65a58a7106b625f2414cd2b19611ade2be91fe8c0f060c2cc45fd824e45922fccbff0b822ff22ebc081010a083a2e1c35d14b90dfe1af837e8b7f0d745374545a6aa3212288c5b50d6d0e26268859486571754093853c8633188414086d1063206249b0838905a6079c866431986560c6220dc5bf193d0cae1408b968633188414086d10daa1224a06843483f70e5469240b980a21f0461d8319017207c441681fb154e0c442e18773166e08b491788bd1e6e235461e86f10a22464a0fdc311225102e661d831903e202e44168aa70a7e07ec20d832b0aa214fc0fd8fc7131a1544303441b8a8a317c3458b3b045a1dcc91788bd1aa23cdc1cd919285071efc61f41fb862201440c481fb1f4e0e2c1c3849f285107ee0c4838b0f5207ec141841a8a8b0c44197431980a21f0405c882d06323614028853f0bfa14fc2eb8b30863320b44148b0b105220b405c8a170a7e01442a282010632069c195c32b15fe15d62cf8c3286572d642fc8cce863301440c481b906560c622a2c5450aea2d3a2fcc59f0bf120a6185882d01724664305cc2f0aa225a2303c89d12e115de2bb8c2f0aa2260a2bbc543185d15163ca855113b113b69e48cb6863301440c481fb10521d948a1860b063107ee028897503f6184a195c60708ae4d9210fccbb131e151461840b9865602e42bb87650622087c27a80ef09d920fe29c90d30a6520f66188bab021e25a22bbc0510f82228c05c832b043e20f42bb81f1107e13ec1e99237120622fc93786470c9e4b1430b8229162a08ec525483f8656228c05c857703e220fc19580ef0aee4fbc05c483f81de0d7c41f89449147170c05c483d8aee087c05c832b00a217f62ba85d79f7203bc1008b25237e06da2bbc21f03e202e454f832b0ed615dc45185d7150a2e8c5c38b650d16168491c45d796921a2c57391268aef2d1c30c908d0aee130427983d3264a191a2e1c68b187915de2e18b3f156e170459e44ed953e15d4598421f81721e5419580510ac62a7c28a40b980a21f0405c41ad8312166205cc21f153e0cac02881f10aee3a4c5828311125202e491884c1107a1e4493a80f909e6407c49090cb0c6206040d681b10e2a08741c283a309da10ec2eb8b1d174a36d46d8822d0bf9175e3b58af316462bc41168b0316f62c7a276c1370bad02e65828311153e15dc74981f106561dac59488a301720cac58283111652228c2bb8a9f1d2607c410f876b164613b44d184fb07a64794461891718f6168462849a38aee2ca458283110656228c10f805101f22ccc5ab817113452d5e188838703720e948be806b094a184a599c311035a4642451c051098606243d4801511452ca62bb8c9706562c142bb821f00a22ca4077820109ea13ec0de84b5098a0f9c22d805b16ae184c2d8823f166608cc0244b3382ce042c663937b03492ca654f85770a29170e028818926a20e1c1c58fa70b86173c8e94b23974e2e2c5bd8b68960b0cac54f821f0aee2c147dc8d12960b2c8c58291bf1a262c960778168960b2c140db4b2380a208046894a85950a2d1a10fc0510f82087a4f3c77b1ae1228e9a8918b0b3113b674984ec843f0cac0288561153e158c10f83111a25087e10f91268c1b01fc03e83ae843f2a7c10f832b00a215841888b24843f0cac028860d0c061844594821f166601440de88a326a2155c10f81710ac2268a451c05107460e942ab89e700b602244518d3b09f21c541ef845908221242451c9e700a215841cd8b2309d63ccc22e8417047e228c6764b3382e20144195860326a22e1459940b99b1a35d405c8d2696670cac02885610aae268a276c76b15e208b457b8b030173168405c421f873601442b08b230f520e2c0db821f04da13b43b38c090ee22ccc6764b8589da13c40d8925a96672ccc37886fb1b652ca619580510ac22a7c592c5631a252c8681b8b4a960b03bc6894af39d663b2435c8ed495e32b7c1168b6895970efc2084a9f9b0a0caa4d1cc5118f616844d14a218832340a451cfe119d1226e25c84b71ac120fe1168773153d0cae416832b06160c4450b80510f822884195831106160c043b2882d0f2a228c8a185b1156e226c41f4ab7a33e2d22451cb0b0ed60a6c2cf84b9156e228c34593a2956f18643b58b4916421a2c3bc8aca944320b4195830b0622069a50bcea5168d0cae19587c100a10cae41681f1065e2c94195876b1692317c50b8c9515720e542cf84b90ee618645c6432b964a20b4197832a8a2346d4888432b8d1607c43b58a170a22167c25c8ab70d161dac57f8a8f0ee648e491b8a9f0656485a288c1f118ba2aac2888a2095cf0e6c9e34ab7968e2a1491c4a2198be31743458d18942f31dc63c86f10d163f4c91b839b12063b641c249c78972242e25b8c6291571bc48f192368a23315462f85110d161dcc3789237153e1ccc1488e3491530f5c655483f80a20c443b28189228616642e885cf0c1610dc0dc8fd1001e01fc035431986160c643b281890b3220fc6ab489b86221d940c48599107e218241ec5cd23cd20b62bb8c3e8fcb22fc9f245d78c26174c4e384608b8706044ba4587915224420d2c77d034a1ed22bbc7bf00a114463788be50aee2f6a252c0810bc910e649187b6883701440c48fa70112)))) (q (q (ReplayFast.packedGroup 6 0x17349fe8cb685370a6c6da86e31a4d0a6e36c86dd1a5106be2da8fc28143020c042871a80ab0d643538b8d06b2015405081a780ca4eaa050c7c1014214520d2d3730699047e09285391a5614da08dcb7b1745028602a83590d4e02841f28f2281430d6402a81470d4e28bc0d286530ec21d8c311811b06b21a9c0d286530c461d8c3b080a1145e37b41458055028e005c0708a9d034e034408e811f0bb615a41d488611e863b9c7478f0d06e62fda0d3c0e106b21a9c32986230af6051c0bf80c7035e069c2b48168834f188c3ad8761101a2bcc22e84a11eb2178468141a586b201540a386a7145e0f8448d87610ec6069408dc01701c20e240c380d10b32047c08d84250bc5069648d861f0ec61d8402a83e107a602841ac86a71bda34fc0708a9d034e0344085811d023e21847a181a4834f1d6c3b180c714aa05c45c081a710c2194414d4af39f323e0c29e4a9d81c21d6c3b187610a7e1e4c08f8d7d02fe034252ac34d046e4dca48dc3590bb31a9c32a45d782463adc3b2916285d71d743af80d0828f0fa419140a186b23564028405586b21a9c517805505de4aa432d865505621d8c3ad86230c4200bc02c87c121be31245798b1c80ab1f041ac86a700aa38bc7d38a2f1bda17641ac86a700aa37b45178fa71c5e051c0288017156e039c29f80a1018e033417585d70ade3e945d2916285d701447dc82eb03d608ec61f88611e862dbc3b48a9d26664912175c1bd02ca027e04f806a828f0d6435380551bda28bc7d38e2f028e3ccc00b8ab701ce14fc48d8fb90822246c02882eb1e9206f40f58a551d26311252acb6f14a92d7e5af8b8294ab4ccc8a0876911c222cc52a8c349c5f188c1f186529237246c1798fa48e933dd40de42eb85e60bac3a44ded86b23566353911e80ab113c02a4d139b0a1662622cec915752cc676c8c450b56315254eca9d153101561ac86a700aa17aa430cd59168117ae32d86550c460fba2ebcd1310c22cc20a3c5d90bd501563e083590d4e28bc191802b04d60b0c12582f30caa18847d08763006200bc12680511f52175c0998f2902d6042c83a876300a23ea439f819b0f26051c02a85b1034b30bc61881a51a4b30e437d8c3a80ab394c69280550f6637b202ace2d00aa37aa6f6cded1c5e015614c80549f5315c4794856892373d240de891b00fe3e927d3c3eb06452c2e3b1875b06991d263a4873f16153e9603580a1037a3d8e0ea820e9e9301ac8be8ea493cf1dcc4f34f418cee1d9a79fc1e707593ca6091916321b605922ebcf290bae06f2794c089209606ea76ad13f0b4a3afe2d58ca098932b6c6244e539d7e394c76a4c499e6631220d2c4b703492d5e0ea81989237175c48d8b569e3b00c40824d7f862a0662591d391164635fa2ecc5d9002d09e631282789713005c0c28b88973f1e445cf4f1581c2426267fc2af05620ba41464a559e8617ea1b0c5b912390d6661f85c321ae170c4ec836114aa0d6449c436186c233fa51eca3d16713bc6a158b3e9dd31a2461c4ee1985e150c6184edd8b9a465276cc59f0b423102764cc971696324c6058c5118f609c43b786fb083216848b54eb381de4942594c0fb173a0fac5944ea787c6131427c4d178e161b4247cc78d11f133ee68b8d470b4e33ea68bc5a50b56345a752d29d0e95388e01883349c37079c1c34d038c4a340a70bce171dba388c14c8eb89c2f385c148829d1c35385e70b82951d6539567688e2d053a3bc2729c7b31da139363118e3587c2194a1c4c1870711389e26492729b4f0b0416386d09b1b0b041434d8b83ba04aa6c4cbab06b225a26bac1dd018e04a26b1c1df033128866b18a211ae936161e08016828f393475f8e271bca3b840a3829920a1305660a854d181d09e6006801504f109d635c82749ae30f3421a4d6b81f613e46b3c7650661129603e84a49ac31bb43684d5785222a9a4f3c77d13cd354e31086589a9f048c8b18d3b859e0912416c82d06ff0dfc4a98361149d34d67c085989a5f0b4c38f4d2b8916103a692cee90f663b9a68cc17f036e075c0684d038eb61d8472a801698ef10a422e4b8197022aea639cf5921b21d2a2ecc4d1030e1764631cbb30b3117662ca8187002d060e2ec81830b29170e59b85c3187d312600b8ab701ce061406881b702b2348a600cbc3179215345e9418183020e940fc812103d12ffe3c78bf596f61d9a5c0cb8118c12fae1df8016977f0efc5c34b81977e3214605921d192d152e5c0854a97cb2cf41ae8a6297b73ffc59d4bbb81961d9a5d2c07f00fa0eb259acb3504e22e925d1c79111f12e3691a8654970f0c34187801696530f8c5944b7b86262dea5c2c59303312dee18a801696cb12042564b578e3e1d2a599c2d10489154e59989810aa632c2599c5510a9a2612594c0fb16092c76a038b1d0e952c96605839d177d2c8e2dc8d62945728ac65d4b1da19e0a32585c017163a2c2c2484b1d802e02240fc817f036d2c2e2ed81870b312c1692c833316070c3400b45458a8a2d0257fc18303f206da579c2cd051a1ce4a03421f8aee087a578c791099a0c543b34ae79ca62d3a55bcf33002e039c27a4a9f82463adc29d84cb081d29c63dd91f71b1216d46ce46518b6a194250bc06508c12766076833493af15c48b38568934730fc4cecc2f0a9a30d24cdcd6b16a526664cc899d0b82) (q (ReplayFast.packedGroup 6 0x11ac6db86dd08a621ec43e88d5122e1b0c14982e08123024412e8ee68123198415c872b013a11ac419882f1072405c439888b238e10040489037093a0ecc1dc85b90d6610fc7018bb31c11501e85a8dfaa7ff21bc3ee91c7000a00ea85ac2b9013a09343958df7003a42d401d53fd8c02178a903ce0d1ea614b4704920727eb1ecc6fe520783c602ac23f82cf01110b1639387291c0a37ec1629090a2c71ecc704502f88de025c12d872b21aa00fa515c0590379154e2a98a2a9cdb17dc2f78e949ccb25ac59c835f18a129c63db877314e1384e1c88307240d2cbe728839116552a6e5db839d1805251629085170ecd14ae54d839d15491496292852b1f991b164a2896b12a625cc497896d0d8a2cba6eec26b049137466e88ddd027e39926e8c1511ba119a630b86689c1f024c8174a9395260a641488e129527383c14a8e6c937331844f880dd169526ce5bd91629293049c3c88536927f24fc4a489b901b626ca4a4c0d701b22a4a49fc949125a037449f53f18cf247c2728c395071e2a92223d3e91ca2111c70253e98896110470153e7856e418a830c09720c244429f2c139022d4f762468f290cf2005420a53d98386140c08b53d588d617dc24e53d1801e103a9e6c1230ad14f260168106a78b110488886b9110621d420f53bf8062041a888c44122214eee0158048a76f483c15753b588f6243a95bd00310d6001c1fe43858716077c1c241fd83fa184a4d6c5a50b5226b28cfca4f1b2629a23a6c77d0e9938ce719919f256d159e2b3855f0bb50bfe2d382fea75f12dc2a184e2a45b187c91653ad89720364271511d8ed644729d1c75f0ec619f29cfc78b0f494e760b9817500114e5e6fb86431bfd4e5680b83fea10323fc8409292a72713242cd52e187ca4b848aa53918dba16bc4705371855e41ec158521b8026133c8d5c5992356164a53fc9ef276627aa519ca7f1db10a9e15382c526e20e2a50fca1f0b4a28ca8c2c46508c20f4c20b918491b3486c46c538d85024bf49bec2af26eb028c034536b873216a4470536984ce05929b0c3d71db14d7e2f981c703ed4d5e24490b0a6ab123484e53518b1e3de222bc457014a11f42574fe59fca191a9a7d08500794d2622d910ca447185c9114f738db63dca9a3ccb30d1632e299bc1290022092a994c0a303793f6e205853a8b0b02747ed44198dba10642d08584a64b1dfc1ce8393243d4c8e31386d0a63b0bb4158531980b20ac27d4c2d51f514b661e6858b08794b5e180832ea587130c27a92bd8b324c742c952b9a2e64e3a85bc00d216d4a8e186832ea5130f94279411b8236005a276c48f09d949ee2169364a4f3123c24391069c37078470d4d71899235c2939c09504be1cbc8c6526fa36e094482b526389860c440c79392a4b7130492bc791024614e204fc56309f5009e013809ea28b13048a25255a462155c921c03109e549061ce830706e948d6091816a8d7f1bc435f52338b220e2a4abc76d0ede255a68bc2f3048a189c68b522f818203142ca52218d021bd43bd8f9ca43310a41e84c1384e2303420c8c12a42f071404d87f0a42b0b34146521188fe104a902c76d0b5a23828dbc01d236d47fe12f803ea3cf007401c51e5902a20d26eac13b0296053c6ea51e3843a0a1a8f0c1df070243928eec487253147563378244a39f0f141f851cb843a3e8a82bd05705b539860e28e60a36f094401b51b3882e164a8c8c00b232146c61838376a35707840c851a383ca04ba8cfc14503d638cc95c4fdb85723f6c773519d842a0a448e54f2d9bf637dc7968df8a323004c1f85049838641228c7c1c30276412682481109fbb0ad41488fdca31b0ad41714f5b8156013213bc0ab096209dc255847d08c52c060f28f5a95df2c04577518ba016002c81e469d8c3e1a7432a5183842e0b24121517d81520b0c17e48b7916e075c0db4d8b818e362a8b6c0a7041d45ae24283c70829456e2dc914f92de07bc4f15149a5f61962850d0a10b32165432b83c117653b2e30f8eca8cd31a0c3345147817e04b289dc2d1049144d65d683531671449e091816ca22311a424d51058b524912880c7630ca943fe11c8088a19f2e1c00b80e30661432e3b590450e9e477a859ca2f0cb6195419983c50062038c00b50a18ec216542cc83cf176542363b2875f0a6d422637887e525ad2c6e3428b1a99e733cc92a50778866164a82cc5a320a30e4c470504d813a11b47ee4fa991b63ea2825d3e70d793bd63b58ef49a4f1b9c69340af83aa02bc8045037813a422280ec6710bbd400622093049fff11dc8624fe188d6140c8624fd58156079c8434fd1859202227e7c47107720ff27e5c1d121652d96055860116c93f0631086d09f7f189c890401b811a006c4114fb78b4e4d5a7dac6b30e313e267c492f29f6316b42744fad8dda3f4a7d5c30511c93ea65eb826d05553e9644792ba9e930b3410e92a69e5319e45994f238ef6468a773c2b920b135ee032846297af1b6c888419f97ae067a40ecd7b10393b6636d926e9d930f349514e538ed64af270fc1c5220937b615b87ef0f9a387a681c01f0071311609c90770ff623d4003800122012e963b5913a97070bbc1354b1d8ed62382579c5a111f92a7601883ee94ab0c3c198491b815e40ea406c56309e919462d184b901b2138c7db8fca89db0b1c8f9435989da) (ReplayFast.packedGroup 6 0x37da888c1bf038607046f88df302b6147c063812a8de71bcc9568dfaa18f381c0ad90548de7026c23490ef088a4ac437981c5038607046fe8df11be6056c70390c7110a405c7e784fd255d1bce9728e0921de11146ff809b077211a497b83ff10d2405c43a88850f96107c88882b30d661c843798e0d0e37123c38d52f7815209a432e8049001a4be2972d0ef088a026c23485f30932221480b8fcf0a1613fc6f88e0702b64ac2957c345237d4ab66fb8267049e29728eac2b3056a0ae46fc8e0d042e099c8ea51c1826607da884cdfb013a094400e803b0fbe222c3ee87cd0faa3fd423391090cba44dc706848f091238247018fcf09fa142c27f8df11c0e056499b8d8b068a37cc6fe81cb27cd44de6fd8251013a0ae4a03872b241e0b7c1488df8a213119c04e906b1c061224706872b05270a4c24e50b5803a1f82833c1311be140066fb8a47238129266fc8df71bf60aa41488a48948f003400a821b0432400410b8081014e02ac0548dfb0552291a524c2531491291e10b8df90522381c7028df50bee0054206840f0a4a19c43098e0b04a6291a800c945081a02040244f9d9be237e416787170092022c05380a91bea37ec0e1824f1fb93dae85e944080df093c037471788ee1c5c704406f828601bc7b58079056a0adc15c8df91bfa38347e784011c06197436584891a5d01be43688710ff61f7c9ec8115022e37d4000806f039e074401b8dfd1c12372416780a714863f5485e8e0b0aaa38127b5c1431ed6372404a91b70faa1fd408a8117000e01dc1fe4f6b82863dac235809d200e37d452184ed1c153dae0a18e0514a601dc23c8477022e383470487fd05a21c5c3e6884d026a37f46fa890710420d9c48a87730dca3e72529c53f218a37fc0158fcf07fa380c1d992e494870b542298e0d014e0fdc168866f04ce483c122824926ce37e400683131bee0aa47038045207a0a446f8824f0a06290c29d90bd22a5114e13384531ed637c48008dfb14a604cc23c80a7277637fc862886d202e1fec4429067066e0cec6fe82cf2559419e08b81bf039e07446fe8e09059e3f540448e05090e4fa481b500188a611e48778dff218a21b480b87fb110a400409990ef1bfe09a40539067066e3fe2833c0a7022e06fc03781d120e23824243848122fa380c702872122214006134930a94a7029c5294f7f8d6647246fc4f6b814e055c529c267009922869588dfa88a713f445084531be12286281850b1142381c7048163256212046fd90b51c09114e05381d702ae04ac0058f57008a381422982691bf5228627e85030a16381c7048163215a18147bc91710ad506a61da846b0aaa06a46fd809d0e5e0b4445083fd14a612247019111226e4002529c0a7213a02246f881db288122863218025076a21a443190011c0621c43ef886f11a624ec6e48555035212246fd872f11421a4a49dc097007522863308e0d05a221c43ef901708d602748848dc9014e02240df81d90f960adc6fe489fa0ce0ffa0d4c55509da381c8568dff076a058c33f80a708d637dc9cb825704c64abc0228fc5001a2ccc32e92df07fe294c49d886f06be06a22aac4ed1c0e42b46ff83b51c1a1c9c44f8df689db029c2aa8dff076a3dac6fd8df709da3834393889f84ae4772276d3971bee37fc1da83f70a7e19fc23582c709da382427f83fd10d2218c80093051c0610fc244927f213a195c29d8cbe8aab029c235802b1efe0ee47019411113e1224a0583f905a242740448df1037e076c0ec8e091bfa17bc97b8dfb281e1ffc3cd814311421552a05c0a708d61004281940aa82300ac2358e0d012219846fd94110802140c6f8826320795046393866128213dfe7bf8e0d0cc2471c393941190de234c873940d84ae37da7bfc0a708d6227c1fe850309fe37c470482d103ae3dfa44fc0a708d621b480b87fb110a227ca078dfb281a3f82a07c0a7058e13b48fa8089213a38246fe81d51be202dc19d8fca913f405c442886d113e029c235848f1c1213fc2f78fe11bf61e6c2aa813304c601127f0c09d0e5e12727b5c0911c1a1cbc04e8fe1091e12247048e0309fe44447b58fce9fc30244706872f014e02742358fe1202e221424e940d8bde38240ed92d89fc3029c7f0940b9be2075c96cc2d1011142d60488e0b08a64d9a2ddce07215a37fa229c267216a3722149c47911e641ac20082931c0616ec2298e08a55b4ab402451dd8cc24e5c8e39067a87a1a4a7fcc263287601225d9c261007921de1dc905d10ee405c8e348e38502014c24392d890f704ec7fb48738a3e178a38bc46b1faa3812361c709087e1acc21b445388d61b0c4718873202e22041ff903707660ed421f84531bfd1b0e15c872b013a11ac38486b30d860ffc80b8885093a179c9818df3039607246fe8df1059e0d1438b46c3837e0ecc7c1858f1be6072c0e48dfd1be20b3c1a283ae88a7121c8ee8bb30b1e1acc6f981cb038207246fb8dfd1bea37c40df872b013a0b3c1a28089014e372412d90b51ffa460c6fc42938772380c1da8dff000e001415c872b013a11ac3f8807b0fde419c445885d1ff2209c21f849d0bce0a4c384865d08a638248ee93030ae637cc0be8df706d647246fc8f45241e0a3c1268af888a70274395849d057217bc4868e071bea42b46e49063077b09446fb42938b4e0ee41da83bd013a))) (q (ReplayFast.packedGroup 6 0x438a229c02b0fd90be605385011c02114c7068a431bf609a417c866f276d140605382672849027605385010092140416781d9014e093413182671bee37ec705809d011238042aa84831c0a06a60d484ed0b75155670685550cc21ca47028135042211f47048e071c061e6c27f8fcf287a1a5a280c2cf03b200ac6fb8dff0a02093413182671bf6382c04e8e01076a06a47028a219236383439491dc8a03003416782450a02382c338866f1c02114c7064501859e0034122802b1bee19fc9cb825725be29da04ec0a703b20b3c044847f1c0a12347068727090a380c2458e0908ce19fc2808dfb0e96097404e8a211c0e42b422f8445195128863cd85ef093a2214468869921ce18cc32e9397077e00ac1f9841124623362280c0a703b20b3c04484851c06122c704848d08fe098c8be90d11f5e058c0ab87c10f7a4edc7038df108c2083486d8fdb220e1e6c28081bb07024d8c51050d9839e0adc86c8dc9012a04fc12d8fed0f9a0b8c390900f08ce1bdc70682d10cf21c7286cc0a702c645b4023804d1c12003c86c80850f664cbc20750d98f66383424690ff21b1513e2818143022d438e94890e309fa381c7ba800f19f943066f8900b02ae43029edc08701061ecc70485e30bce18243008df51c0e04f40fb485d859237e41618dfb05a23834159808701060274237872b0fe21fa442e88030e121ae43d98e031c1217942b9858f1be602dc1b9817c8e031cac9ed43599c1a01fc237847908f611d47028e011c12380c28d8e072646146c7cc91590b9a3dc43de870106b233b2a26c4b11c094abe0e181c508ab507c6f842318cf238043378e0b0116020403e807f0462372405580a7283238146fa8dfb08d61cbc15a829104a6409416f81c710723824445911127aa381a118c2150cf238043378e0b0cba022c040801d04b200ec3f087d50fae1f747019035255e206c3e68dfb056a0a448e4823105be1acc9cb872f0782381422a8436a55f02c470292af08d611bc700932f8cf23832957c0ad1bea02c4702808b010201f400e865d265e38040d1893b09fa1f6c40a92af00ea0aec15e8dfd1c1a19cc33b8bbb1be204e42858e090bc6179c0fb4bbb868a04c40648bbaa55f243c45d8df1038207146f992af1bf94cbe0568df5016238140458081003a19e470682bd121e22ec49d8df1038e4cbc32e87dd11a619e43388e0d1c1609643938693201a4e5a8f3c0b11c0a11a4235846d08de380c7008e091c1a0f1c2968cfca0db02a46e4801d015a37d40588e05011601fc0e1813920da11a4235944b1c063804122824b22d6093419b84fd006e3f9c9f2506d811602a46e480ad1bea04e40e1801d010201fc8368e01289a0914125824d066e00dc48787d505761fd46fe811706820d1c27e8e4ea0db02b46fa80a91b9204e40e180b11c0a022c040807d188a142c8f384fd1c121f543ef90311176222c98b82bd1bfa383485f872120da178aa26c0150102103aa25c46908d611b47018e011c1214948b55449826604e40948df0a88f0ad4148926ea88b122423e8e0d1c0a1984705826504ce501c6e4506789fa142c833529d83a207340e38df11be637d487e91091b91345e1678011019a345c3b38ba30f1a092a68bc0b50026004408581df09fa0b3c3ad8673048a092c1268337288a37e4a2381150ffa1f3486c93a1217a42fc94e808b0e42345c8c68dfaa88f37c40a1813b027e381c6fa8dc922da029c809853ca88b077c1a082cf042e0e0414686c91c4e2e8c0cc54419fea1fd4a208337068a37c4a21c13f022d510679e8f311c0250fe32e8400a8770cdc1a292911be150e633986c9253950de703867f0f4a054449ec79b12794cbe2968e088b1b11bc70242cb870216340f382cb07620d041a3932ea8571acc1465429849a5096024800f284319c48e2840ea83302a4044487b866e0d1443d8df08fb33824a0c84ff1c0e05646fa87d9283f0d146fe47d9838e0904099808b1d1a37ec0588e050be607dc40994170fb1506e1b5819b032150660918c30a82f09546fb541181164ff2a05c035015a05941208123026602c4702808b010242148068e0120d621c43ef93fda3ce37da842c0b11c0a02b46fa808b010201f46ff84451a061f543ef885f11164c4424c85730bce17cc2ee8e089d1b071415b88ba8b2309841ff9085007d104e1a28dfd05a20d0c1a58241023a048409983370912022404584131c0e05646fa8ff11bf2085c36593e91d1a4a9c33985909fe3071415d807b1fe221640cd90af074237cc1b58190a7d31b2c94e531785761f2a209c08b091200d416881330a7e05bc0568dfb056e096c97c87db0fba212c3e6891505c6382c390866f26861c643598f2c8483048423393fd28164c5c09184670826048c9f393fd02de4fa470286791c1a11ec704824102694ff6091941108ce048c09090e11c0211dc9fe8e08a1c34844206878f068643829f3c15b27cd504e24193fca7cf055ca0993e71c09504e09193e8a817048ca05816f015650469f48e04a81f3e14701540ba3b64fa6235846908de38047018e0d0cf245aa9f3d3e7015605ba9f3c16f024604842338e0709ee4c5e700847925b2383227bcf53262e484400784f700923b849468c3ea7b3096c1308dfb25f6382a97cd1b71bed4bde099815120aa381a8b6c1630c0a076c8b652e5849e) (q (ReplayFast.packedGroup 6 0x1e403882b30cfe02c48389091090611f47008e0d1c0619841dc86631b921a148c1824d216a37da342c3451be204fc2c84663842e107231cc2b7057e18e232fc2b5057a18e66fd8e0d0c1f02c4221c48320e110760548263058609140248e0b00564b7c01593971bee098c12b8a6886e30dc40a18e0486e343bc6ff806f1bea0d146fe92af01360dc413182c3212609121b8c65d0ce219bc7008e0d08d60ed415f901886db02b484e417b88d6007449d87df11161f547fa809702f638343938661093a068c8358e03090e16e4704417b810a11ac00e893b0fbe222c3ea885f10023fd404b82c30912123c7018e09077241ac7e784ff0a16141432e86630cbe13f47038df106da126c48684431bea05640bd436d8cba021400e893b0fb620543ea885f10020b0c396817b02b218246fa417b9b6e04ac99b8d8b016a0d146f992931bfa072c2be836d06e205ec83f841c8c13025c304450d849a0b44249826704ca19bc6e48dfb1c4237dc00e850d1c0224ec3ed88150bea0214884848f1bea3824304c14b26bd17d6168871c8a1b00743378493091a177c2868dff0d6624ec3ea903510be47246fc93431c06111c23483b7083d17b6393872b0aab382c1328dfa8a1b0b4424687188a0f37fc1da91dc853f098c1338dfb0122382a05ec2f91bfa11ac167865d053e02f470686611c16099c8e140bd8cba042c05e8dfb04c62ccc907800d1f3902f6235829f0cba01bc6fa809b03863f7405e8df9110e483c85e82671c12140670585f31fc10a7e32e806f1bea026c09d81c31b6e02a46fd8fdd017a37e44438835241e3cc4773826700860d047e283471c1a382ca1c86630cbe1cbc3b38fe112aa0b9425a85f5063e0c9414f43bb89da0be46fe806f1bea04ec0e18db7059e12b413182671bf6382c04c8fd51c12142c08b87fd0ffe40143e6884d10e2204c1b3836303ee1e5c18f83250bda100432f868507fa0b941dd829e895b0b3c055806f1bea070c7af80491faa37fc0068e09076a0914285865d095913b617c8dfd00de37d409d81c3049a095c1278e0b1bf643bc16780a91ff201246ff8717066e00341da82450cba0f747028fd51c12142c256d2ed022d0f768778dff076a0cdc1678717015201bc6fa813b03861bcc70183ff10da1fec08b81110a1602dc8be82f51c120784243907885f301bc6fa81571c0a11ac108824d04ae093c7058dfb21de02a416180491bfe00341da82450cba19bc1ff8e0d10e20afc90b421180de37d40e1813b08d6026c19d839b07ee02f443682110ffa401442d884d10264c5c1b3836303ee07cc6fc83250be617d410b82c9035605c403d82b7057e37ec7068263208e2ccc33b92a70cba19bc95590691c0506ae0d588091e6e213c88c83a1057e4b32108c06f1bea070c08b81110a1602dc704807b03c20adc15f8dfb1c1a02a484d40bd80de37d404d846b0276070c6db87fb102a212c08b81111fee07dc0f983630a16143428380b5000e02f405b85f503360e5c70492ef0356380c405880f0de6239c3d88e0b0cbe18e4396889e82af01bc6fa81571bfe3d7c126826304ce37ec10882dd81320adc19d813b03860a3c154882104da20cc4178835200a212442a88151fee0d8c1d081f703e60c9488c85a922450846705833b1756093419d813b0476355c6fc8f4506d6442c42b8859109220d41b3890703531a1461c4157867601bc6fa839b0386042c1e98bab1f8a2c2c04e8267028637ec15b86591bf6093c527919f14d208b41548fe3241e11e43378e0c8287099c1618746813b0f4c70586570c8630da037c2f91c1602746fe81431c020b746fb81a91c0a0f74037939702ae381c108800b0cb6402c5e58453867637c20abcdf700de37fc0a18e0107ba0b7417c8e0b0352381404e8dfd014e430419d850080df13b41318dfb1bee050c700809d1bfa42b42298e0702ae37c419d850300dd0f760a18e0105ba0be470584ed1bee06a4702809d046e04d470483dd215a114c703939f0bae1e6c27f8cc687bb13b411b81431c020b7417c8e0b1bee06a470282631bf637fc1da83dd1be2075c51043dd89da37dc6ff8025028638041da82f91c164e5c16e81a91c0a08dc09a8e0908ee02746fe8337014e14042858e0707fa183c434886307ba10fc3d984ad09063832276c2dd013a37f4276918b1be20cec52b44ed85f2382c16e93671c0e1e6c0a18e0109da38147af8dff013a37f419b8df7272e14046f8903d069600343d28a8b25be2ccc54686611c1914060e78503289e01bc3ff8dfb10e20b0c7ff81351c11050e0a182dd85f2503470541438286075c0ab82dd1bf6098c16190d085bb029c17c8e0b02861554706815708a602746fe87290c120b7428046099c1a0adc6ff8467091611fc2428e091c0a111c0e9870085bb37dc04e8dfd056e075c05380891fa208dc6fc90fd052208546f982dd100e413a2aac2d126a914060a181572615050e04e8dfd05f2382c6f885011c1245b42458e0702860cec2aa4143814e076c04482d11c1a41c46fd916d1c0e02746fe8849106621143fa81db039e0cec0a18ee7022e381427e86090bc5140604e8dfd1be214042ddc7b31c19140628087fd109a16ec3f6d0011e5116ee04e8dfd05f2382c1318dfb06764364703855582862452280c09d1bfa029c168848d011207546f980b70676) (ReplayFast.packedGroup 6 0x78c2fb87271ed10e36a0c8dfa844313f420641e3812e026c39641578e8212c2093c21d05190276093809d1bea01bc0eb8a571b91027609388a1037e0e346e4826704c604ec7058dfb1be202640f181e51bfa382404e8e0508da1cbc6f6409d824e22841c68dc9027637c41318dfb04ce382c099815700fa425c023800f013a38343948507240e380204ec8a1071a37241338e0b024e04cc84b93971bfe053c703813b1be20794704826303c637f46fd80991bee06fc04280830442380423b809d1bda19cc61b8721223e1c621c6c14b024d088633c85232421049e45081bf07f21fd441a8dfb04ca098c7058dc9024e0e341108dfd1c121f6c8188815109a37d404981f70c12179c70288590e8238342aa847b0f952166042807d096121360eb845312a520d641a880781320254396cdf500de3722093c3f90fea049c45081bf03c6077c4268df1016e380440381131c1a1cb48eb483587f21fd445081bf10b220cc41a9031102a08846e4806f04ce37d470581f7113e218c700489f8bce01bc6fa81bf010a01f44268dfd151a38242f9889f1c0a1c842584a8d83ca07846f880b721e5227e23b8dec90c72284093889f0cf238344038862913f0214041824b002a103a42cc2d5024e22840ab8859113e38046fb826b0ce23cc46fc82b520b52a2e705822b1c19227e42c83f90fea055c4268dfd056e0b6c6e482d507f2215409388a1037e37dc13582dd05220cec6fc8df11e62079433785bb8b76382242cc3f90fea049c4508157010601bc1338df51c1637dc1158e0d0d6e37e410b8f3d1c0221346fe8821051e0a243658e0308e23a32426c1bf03c6077c0f38df1016e4b9c70443f9824e22840ab81bf0faa204441782211b9201bc1318df51bf637dc04c81f70bce0fe47988df90d6f0ad4148881e87f3055c45082671c16098c6fd806f1bea02641158e0d0106197411a86790cee38041fc890705ca46346fe828f1bf2078c0ef81e705124aac6f88df31c121acc701850b0d6d0fe6042807d0e421cbca26422b85722132110c1571bee007401e41278442372419b81571bee007401e87d50fea0fe411088a11bee227c6fd82651c16372400e833702ae06fc3fa89531bea024c42c93091be21f6c0938121102a212c0fb891506ce179c115495383ae07546f88ff71be5227e1108dc9003a0cdc0ab81bf012a00dc3ea88550fea0fe416e8dfc87f307640f181df1bea227c6f842dd812a0adc93783a1051e0a444a94221914208ec19b81bf00de098c1108df51bee37c44038e0d05ba1ff47fb81171be613f40ef91f11bfa0be470042dd9142201c7068dfb013237dc11d8233066e055c42d87cd07f237f416e910b268a254e6fc836b1e890fe66fd8085074a42c469787210d660b94796828f1f4508ae3ca856f1c0d08864508fc504760cdc0378df504c637ec04c8df702ae06fc04281e303ba0d0c1a58127024237f46f981b512a625bc4978e4f12ee0adc70083fb07f23f8c70f822104564e72510c671048924f609f8dc891cf04ec6fa48a182ae2972256c823049300746fb415780fa020c12681571be2078c0f28dfd1c1212b44aa88a104860034022815b049216ea450c95502ae37c46fb8257049e382c1b88dfa895b04cc2568dc91bee095c12788a11c1512b65108157895a055c4aa44ad849a020c121800d00fa01244aa4157927a1974126807d151619bc3388e0d1c02055c099804c82af11e403e93bb1bfe0cdc0378df511ce38146fb84ad02ae37f2473c479076a026c47383ff1bfa21b40ef81e70ff602dc7e58e08951708fc705841d14b709746fd493d849a01f404191c290c737c40f181e510c50e360f281e703b637c442c8df484930e6c703808303ba37cc49e81210492090c8c18df70cde08646fc838d1c163ddc1b982570f36296a49ece0700fa020c022800d048a37dc3378e0b1eee095c49e4a57827e37c2510cdf103ae052c6fa48878a161002403c24d110e07644038df4910f09346fe82bf144201bc13382631bea382c6fd813b0e52026419d82e3106640147fb8df30f66221a510cdc9027e37f45108df503b6458a510cdc91bfa0afc126810b03d605946fb890f14421c144bb480783ce38244058dc90aaa201c6fb480b88f6099c1318e0b1bf60ae4394809921064a3a2aac2b910161552521c33b1bf928866e48859121e382c23c86711c012556a0b8dc891cf06fc15f8479200e142c70481e1016e20da42ccdc904c237f419d88591c1a372404981bf1bee007441180371be61f540f087f51c124f9427e850b27e2380244fc1791be5221e0f08e0890b3372404988591be60784431d1631bf921666fe8dc91bee007412c833b1045213639482e2908b2e8c206480f83d6042c6fe816506762572405c08500fa020c33f8dc900e20af415f8df91bfa085c93481e303be079c6fa8df11be602dc70481391bee007412c803710461f5419b87f5049623d497484fd1c02059433a900d0cae4e5c4c348098cc24d3c200480783b2079c6fa93b51c111cb610b8df91bee1cb433c82311ed63802396c2171bf237dc27e80150d0a380428585031c12381c24790bd03ce41b48fe941301651c5e10b8df91bee13f400a82bd1c1a198c85e8e090a1633f47004685891a1052331c2bd1c1a0ad46fd823120d9197e85e8e088c7318e46fe865f1bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc43a83bb07e6107c2228e048d9b04fc25646c7813a098c1328df71b92382c00386391c090ebe1d58e01046201e403882b300221bb415f82b91bfa37ec1d78e03077218341a28df1220e091413182651b92382c09f86610b211836700824b0486197412682631bee42d46e443af857e37f4159809d075e08c415e8df90d9a0ae46fd82bf1bfa1bb41d58e0100ea01c415980b500220cdc18a8345068e1d9c6f880cf1be6183432e823b0cfa1b1c6e4814307ba3812363c13f02221fec3ed93fc8c1b091412682631bee372400e813f10450eae11883ab1c06180c70682bf0c1a37f2301c0130022475c33c86c7062a180a306c2b3013a0eac7018485011218341d58e03090a08c415e8df90d9a004c18a8844875708c403a8071056602d4008841707560cdc18a88011bfa0d146f888051c1a0ae46fd8df70d9e441c97d8245083a09346e4813f003a3fa2402cdf1002619e434284cd1a2e0342400c3150462004c15f82bb1c1a37e433c86c90c072e8c34245c58156423a1d5c41704620acc008824b23ae441a118c2b3016a004404e82311c1a0afc15e82b91bfa37e46fd8a351f420e041b58df31bee0eac121824d04ca0bb41318e0b0112372431c801d1c0a05ec49d8e010faa122c2428801087b38249498e02875708c470682bd1bf228d415f8dfd070237cc009800b15b60dac05a809d066e0d146f880d109a210f470083ab1f3238247019293100a40147fb887b027e1cb221ec013001608c470682bd1bf228d456d82bf1bfa0e041a280d1099a13446f882b91bf63e8419982b30b8a380c21e88e31f06020423e82fd1c12381411d85ed288a142c6b745c58026002c1188e0d057a37e451a8adb057e37f41c0834501a213342688df1066e37cc03a80b50b8a38242ed86ff0a06180c70346ff9e5204622e2c57d0a16023c37f8d5e84630acc05a80110462123424784891c02382470185c504960cdc7108df10a163f2c794cf911f9d388600882b30b8a092c06380cb06960d146fe8f491e59333618a80c7068a0e1a2e2c231091a38042448e030772123c7048079016a004c005865d07fe21a440185c506d62b6c9498945019e37ca2e2c2310cba1224701848f1c12123470082b3016a004404e828d1bf20aec6fe83b120ea0cdc0478df084630acc008809d011217141468df9056a37ec38f82311bed1c7e38c82f304891716159801300162b6c2e2871f128b19cc7a045c580260dac15980b5013a032c26880cf099a37c421e8df31c061c7c32e86791c0242042f28e088437054470342199c4214947048219043625147038217002a103c7068df9057a078c2428e030dae1ae42f7846f19ae43b49958ccd093a17143e74e21802a1042439c011013a21cc6f8813125061e347e6487388de078c32e801510e6085c3388df91c160af439387ef117622bc44087090d661ae47018485086e10fc24d487383a2070c0e78e091bea37f424591f486c711bc23c8e0521223802003c2d1003a09340f1809d04ca382c1b1803b20e21f543ed80ad05e63fd43fa88151bea052c4398df106ce001c794871c90e737d40a581e3013a38846fe81c50c1241bc0fb8e091c0e179c4394f2d857637e2710c3450c190d9e6fa81c321e604446fe83370c1902ee0e7903103c64c5c6fc87d51fea02740038001017622ec15b8dfb1c423724794920f1e6209341328df71c160d8c19b9071035602b46fa4363891a05ec70041ab8fb6212c40a87d510aa073c09c90530c120d9c1b181f70b520c940d54f298cba19e44798e009c43085c131920f0cde10726b1c1cf03c604e412480390faa40c47fa87f527ca044427e800719fa38349ee8e0108d623cc98b865d1aaf483c6fc403983c600e267ec46f057e1f2a223c1e30926380c2238469093132860378df51c0e17dc24985b10c26328433c91869943124c2468e030cf2103c1df845f088a32825b2c48d013a2a3616394189493024c0a6803892a7382c0bd8df6914337dc00e94170075227e0f1806f21de37d46ff81c7203509d690782451bf2084c15e8274910702740378df50de6380c432c48720e1213614890248e8302ac240838d013a1d04044884d05a237ec7058e011c1a1ca44328f5f1bee094c28348659c16380470686611bf602ac04e80891fa208e46fc82a91bee0a44564484d890202ac41ac09d20e11d060558481013a4ab42aad0711bf50fe616a8df7059a37e41548d56871b01bc1c6800f077e0f1c2aa8e0b0fd602ac7ab83f902d21d0470347eb801e1fac6fd91d500de37d404c83c71c060efc6ff83c900260274702844708d220d470385f70932220c440887511763a3498881c3038237f42b98df11be640cc2968131279e358a41ac671237915561c683c71c060efc6ff83b3091601bc6fa809d0aaa381422f844708d225fc41a9111109a218e0549070909b38140f1867f1bf61cbc12e8ded195229cc6fe874b008642f241ace0503c601bc6fa8e070bee12644428865260a37da2aac38d078e0efc05583f91c0e15546f887418a5a13da2aac38d077e0f1c1fc80ab001e011c037810b02d10fe62318b64871b122c0378df5013a34ac206851b0a5a381c6f886790ce23834705838d07f2381405590ff0aa90fe623783f8871b027415982b907191556705809d01563d7c7e8907125be4e5c52443f98386) (q (ReplayFast.packedGroup 6 0x2546f881c900e20274170872b0bc618047024363812a37c40e4807122050d6604a8df1039201c41fd42d3839221749ed8e04858b37f40b8813d1c0202546f8809d0cfe086c16880c9058a119c23580891c0a476c1dd80ab1bea1f546e487f502f204e419b880e858b025409e81710cfe086c16880c91be207247008071016a01ec3fd83a104433f2c704848f0231086e17593a30cfa1d84068413d827a086c1d08dfc843702546f8822106c60d646f981c900e215543f788af0fd2200c3388e0b0cf2383416982390cf619d432e813d066e02d4009800b0022027416283b106d62b6c4e181cd09a205f4384821b0d663e642f2843c8aab0b4c1b18239013a022c0f1808908a711fc7024359819a033c0e642d385a637241108363027a0cdc04a8df1002219e433890472306090c7068e0b1bf637e41678729100e097c6fe81cf24021f348c642d3812a37c40378df5038608841b1809d05a6093411c85c51c0a19e41318e0d0b0a37ea169c13d066e002c008804900fe090a110c13d012a37c42298a43044237242338363002602742aa808923a60b4c1ac8e0d1ea616322aac0ab071a38142368e0888a708846e4806f1bea025409d8df0844302546f88453027e0882229c46706c604f419b8011013a114c03f86711c16097c2aa4453849a090a110c22100e600fa110c01308ce02d403b80951be21f543fa822102250d8e0098363081d1086390872b217e3832206c01f03c6418424d8e03087e4a1a1b1c13d066e0044043824a827b04f42458e09012a37c423381d108fe38140f180b500e220dc09980810016011c49e413d8026002c04e840f027a38141b18dc90b8a02ac11c804886c70d8c6fd8013081a133427e840f012a37c4210851b1c1204fc40380951be201c40e68679019a38346f9847b23f510861b18dfb100e004c207840d099a3e4c04a85370282114c3fd87db0ce247fc705413d8026103404a8df10842382428d8e07027a37242be83631bf504f6037838d027a37d22bec013081a1084704851b012a114c3fd81410fb60eaa210c1e30026103427e80951be201c405a81d108da40b21d5c8071a0647fc6ff901d1c150d8e008809d08420b0c838909106c60eac7024453812a37c405a84fd0a36050408a4421858602546f88071016a02740449419011602b46e48df50272070c41b43ab88d2383470186790c061c7a1d0c09508a5086e24584851c1215f470140c78496105419b84fd2521025604a80c701970b0c6fd40c78436372412d80c71be602541678dfd059237e41b980ca8437031c6f98095059e37f41648df906e601fc00587f90197201c8ce8df68193027404581e30112120c7024095818e37cc06580c900e2025419b834b023a0d143b38dfd0396086c70083a1047625143138e0d199a28d423c8df906e60eac1fdc7ef10b642ba1d5ca351bf2002c04e808b03c602240228e0508fa372470193d90d7229621d0c095068a37f404e83a10116078c0448e05090612042dd43a18022091410d8e01018e37cc04a83451bfa072c06480cb06961d9c19b8071075638341fd8e0508d61fbc42d81cb00e2004485783a11bf20dac364921487f7031c6f98095066e0d146fe821b1c02004412283ab1c1a09340e5811d024a01c404e891b090637d404480ab1b92052c4bb896f07f63f621d5c24d039601c4008809d08f21fbc42d87cd046238141d5808923b602c46fa8dfb103e442c14790af06d60a1c6fc43ab9c0a12048b1423188f2093414f8dc9280e09943e386611c15086e04a83451bfa0324065834b0ece049400986750d0a1054706848b22c5025606580c90022092c04a8e01039b19d433d8766812b032c064801104962514706865d0486031c6f9807107ee08c42c58dc9012a086c0e68e09090e12047018e050c1a501a04ac479016a00440f180951c0a37ec23e848104ca380c7048e0b077215f41ff887710d237e44018875252610841b5942a843725142c58dc91c1a11e4126821b0755162e7068479049a01bc13182671bea37ec70581c101321fbc1d7c7cd045508c606580c90022092c4a28e0d0486027404482311b920a7c0558e0484630274044808b01960324008824b128a383423c8243049a031c6f98071043608c41d5c2491ff508c604e8089039a07047048df523b647cca03421b928a383423c865d013a04cc09787c7039a382428f821a80e3004415983af1c1a01c412582311be20324065894484630acc04e8231075e3834008807104961c44044866f1c161c2c12183ab1c0201d405a858b0d8e372409f86cd813a4ba40898e0909fa140c2f18e070c0a0d9a363c06f04c602ac0218df51bf6381409d872f1319046604e8fcb0222046470484fd0a06178c703860511cd162e159809d04620ebc706801100e2092c388866f0cba0eac70080790026002c3ff887107fe221c20083b9076a382427e8e031bfe17942c5858f22ae4b541f843bb9c0a476c05880ab1bea37ec6e4813923fd01c61d78e0d075638041188079016a027419b831500e219743398711128a2e8c06584d11be217947048fcb0ffe21c44434071862a0cdc1d78e0d0756380411886b300f201c4159801300160044122824d0d8e37ec15a82b71bf237f436486cb068a0d1c3b38e031be23ccc06783b91be61b346e4806f04ce37d46fb911f10f6) (ReplayFast.packedGroup 6 0x23c38e40719bea3724233809d05a2042c03885e3268201ec9818e0308e2380433c851b2162023e703816722ea1ef42a9407b813a119c2f184fd027201cc05b88f50ff61f6c97c40719bea372409c810b08ce027430081370952381c0b390bf0cf219dc70084710a06260c7018d710a71001604e8013027a380410d8df3000a119c23c847708e211ac7068e091c0638142c7843526060b4409b4005811e382409e8e01012a37c4038809d000a021c16482cf05860b446fc8dfd1bf638340e788070fe221e405780c91bea01ec27e85030bba1814703407b80f6197404a8df1000a0b0c6fd880700e20b3c6fe81cf0f96405c09e84011c010326002807b0472023c70482c91bf20b447068071058637ec40380951be20b3c6fe81cf0fe221e405787cb200a021c05a800b013a032480188f50266012c6e4407b811e382400282c91bf20b447068071058637ec40380951be20b3c6fe81cf0fe221e40578087016a027403d8df5058a032627e85e4815f086c6f9813d1c0215cc2c7905d1c0501ee00282c91bf201c41618dfb100e02546f882cf1bfa073c3f8887905a23834043808f1c12086c6f9813d1c0201ec27e85031c0e181409a8f791c0615cc82e407b80de372400282c31bf6201c04a8df1059e37f40e782d11c1a01fc0478e09043637cc03880b5002240b48018337026605041238209280e061c7ae8e04800b023c704821b1be6033c06680951be201c405a8011013a02bc002807b1c1a2514247824b01120cdc81681cf1bfa345c17084a480f70014064808f1c1202bc09e8e01012a37c405a801105d637246228df500f61974200886d10e21fec3ef811904860cdc09f8114823302546f8824d021b04fc01f407b85d6372409e8e0100220914126940704ca254c8f940058192023c70480af043637cc09e8e01012a37c4038801109fa140c7038005021a01ec70682eb1b9204e46fa8605026a380c48982310cba091203dc0951be20014086810f011e3824057813d1c0201c405a848f00f61fec08c40058192023c70480af043637cc06780cd012a37c403880b5002200146e4806f1bea070c1758e0d128a092c19b883685d7086c6f980cf027a3804009800b00220a7c121824517fe19ac705841d012237ea002c13d1c0202546f885031c0e13f4064808f1c1202bc10d8df300e202d4008809d000a070c0e78df51bfa18142ed82e1831e0eb2169c48f23f904d62439350800b20dc3f887e7066e21c4002824b0cba23ca064c08f1c1202bc04a8df100e202d4008809d1c0a04d42408df50112070c0558dc9027209243f340af813a022c0f1808909023812047c21b1be6033c066813d1c0202546f880110a160b4c167808f066e092c1218945049a383405788071bf609941318df71c16372400e813f101102be10d8df305a6023c19b8011059e092c06780cd128a383432e8243012a37c40e8813d1c02142c03880b520061fc411888711c0a23fc701813b015e37d2047c2d3059e02546f881d1027a38042858071016a40b409e8e010022201c064808f1bf60b8470642d3827a3804008809d1bfa0e84169808b03c6201c7028dfb08860b0c706808f05c3198432e8e0b04ca0912169cdfd027a380405a80951be20e840e8850b00e240b2162c13b200508863659214811f04f470080951be202d404e808b03c60224702848108fa38240478e02843704f470080951be202d4008809d0436088404581e3100e38146fd82c320e2110c845824b048a11f47068e09066e09947018e0b0cc2023a110c17104360b1404a8df104420b241678df91bfa0cec1ac42218442383404a8df1039201c40b8821b058a01ec3fd813d1c0202d4008809d0496091419b8315046240b47e580d11c0a13f42818e0909a2381c24086010bb9088604a8df1039201c40b8821b058a01ec3fd813d1c0202d400882d104960cdc11042c5827a380404a8011013a119c23c84771c1a3824168824b01120c5406884d1099a129210dc171027a380404a8011013a0b1416782d3043637ec1708243066e0c5406884d1099a0bac23384770112129470442eb812a37c40e48071016a20dc807813b0e590b8610d8dfb02e20b1416782d3012a37c40e4813d1c0201c41708e0d0b1611e46e488bb1bee1f5409f91b685c30b847028171058a0b3c16980951be2072409e8e01016a027433784831236382c0448df5077602ac3ea8dc90fea04e436642e1849a086c6fd8171058a0b3c16980951be2072409e8e0100e211ac11887ef1c1a1f343378e0b0e5e0b8a10dc171058a0b3c16980951be2072409e8e0100e2004410d8e0505c2411c11882631bee38340038dc885c302546f881c900e205c416282cf05a604f4700821b1c0a11ac03d87fb016a027419b943b10f620dc7e585031bea04cc7048e07015a1814107421b82e20b14167813d012a02740588443043609943a342d38cba04f470080951be202d4008809d0116078c40380c9011238146fd821b090211f413290471c12380c19b808e858b02540b882eb00220b1470582d3100e0b82169c2c51c1602540b882eb00220b4c170cdfb04ca411c18a834c85a702546f8865d1bfa0b14705866f1c1a0e8409e8e0108f2072403888bb102202d481684fd05a6140c703850b1c1200441ac8df906c60dac1438a35051e49e409e8e0108f2))) (q (ReplayFast.packedGroup 6 0x4ac1b18e0506b238049568dfb0152220a1b1c3591c02001404e813127ce056c703813300de37d43a08e09038e17c427f83711bf6201c0fb8813202e294a1acc15b1c0e3e1417a8e05015613da19dc1431bf50bd67018493255a37ec13490ef0152117c222942914e50b866fa81e3000a027409585230a5a381c704814f08da1f2213ac06f1bea00142f985f7218e382205ec3f705ea056c6f88275202e02f46fd92e505c10a7e2359026817b11ac87780a91ff237fc6fb8337076a13b405e83fe84eb0bd40ad8df1053e027413a833b1bf650640548ff9238a37dc32e82f907ba37f219dc06f1bea056c6f881c308d6078c15c87ca85eb0a7c0378df50de6380c23592b1009a012c0578dfb00fe0204006800f10de405c15c872b048a22bc44290370cba1b0a170ce0100de37d415c846b03c60a7c77388330f9a405c057815b1be2070c3f740af88d60134950804b00fe37fc00683b5015e0912139c06f1bea11ac244848f1c063824379850084270b5470684891c06123c70483b90426078c2338005013a36dc10b8df71bf20ad414882e1109a1fbc3e582730e5e209c80b91c907fa0ffc35d90670a12141428588fb1be20dbca0f42e1810e02740f9929c84b337ec3978807091a12147068e0304b2085c6fb8df904a6476212cc48b1c121234706846704960914126858503e707440e9845482830ae4233870120c6111400c8bea826f031c704846d03c637dc00e81ab091a12147068e03026e382c12c8727007641843ea87df1bfe1fd444583bf093a17bc703841109fa148c28b85211be23f340e8824b066e510a09bc26504322882063c48b035646f4703848b013a37ec09b841509fa14b42928df102820eac3ea87df20621fd444581f3049a09d412580c7066e37cc08b8077039e02246fe82090842382c206901d1bfd09d60f182cf05a237f470681cf19f907ce1238245066e0b3c08b81cf1bf904de0f1801507660efc1e38dff1c0611a409b824d241e2ccc6fc8e0d0e564f1209bc3bf1bfe007c1e38e030916078c01d90610e5638341688136835702740039070806b37e46fd82f51bfa0b846fd82f51bfa052c95781eb066e201c01a8005013a3fc40d5896306e637cc0c8819b03e6205c3e6827485eb0ad40a592af066e201c1a28df1201e4be42338337013a1f543ed87f5102a045c0fb84fd0bce16dc175c5e31c110b166fd8233046e052c40382c51bfa0adc1708287051e49bc6fb42e182960cdc403836b2216215c81892f8858b096c0a592af066e201c00283451be23fb43e682751bf24be43ea87db0fea20547fb8e0f25e237ca13ac6b71bed06ae1208164800f02b46fa814b1bee00740568df50162381401a808b000a06ac9a58f31049a001c6fc80371c1a41b43ef85ed1be2222c48690eb1c1106ae6fb801d015a37d40588e05011601fc95781ab04aa382c01b826520620914907944b1bf24c5c8368454835702c470280ad1bea4abc19b8df70116001412c803f0fb640c440a884b035637c41a28dfd122a18247038e0919fa41547068241000e4c5c6ab41ab811602c47028df704b200fc3ea87f5015a37d419b801d20da3fdc6fc8df30356483c10b8dfd05da46e210dd4471bf108266fd825f02fa1f6c425867f006a01fc0a88ddd066e24520bec2091bed05366fb82090faa3fd46fb82090fba1f3401a808b010205340b3817d1bfa37ec15b825120ca17d20a6ce0b1bee08243ef888b0fb620543ea903501963814235808b1f9e0ff470183b304364c1c0568df5029a17dc118d2af03ed086e6fb808100fe37ec10d871926863dfa10dcdfb1bee022c0408721093610fc21b93e91efd082600e808b149200ec6fa8251015a37ea0bec2d10a7e001404e84fd0a0613fc6f88e090256123c8f9816e82cf001404e84fd0a0637c41a28130827b0efc4038fe1093a382c395930f1c1904de3ef888b0faa217c23485df1bfe111400f9061076e40dc20f87211f6a383209ac3cb0d9d032e0658e0b0e76120c09a807f023104d66fd8483013a0fe404441198cde1c72065c09d0c1d024e1a293f480e7024c6fa88071bf6078c70280730116027406584432122422c7068e011c120464130824910110466002809d09fa13fc09581591c0d04564038dfb03c6381404e80cb022a422c704411594ae37c44038dfb03c6381404e80cb2122380408a886d10e21fec3ef92e900022eca065c8070195045604e808b03c638144038dfb0886383484880891c0211f48e383b91c0502564038dfb03c63814045809d0586110c84585ba811f40d4376809d059e02546fc86b9011e38043388df7239237ec132824504324244702409588ea04546fd8265012a483a08ac21705aa201c04a8f31068a37c445d81c91be6032615891b8812b3fd432e867120d23802047d0350d72023c23a83b91fea37ec04a80af8cba0ffa04ac265059e40d49a582751bee0d141478df120da0bd2047d1c91bed01ee0e3847280e3027403882c7211501c66fa8dc91bf604e4039807700e237f4047833700f6179c300904903ee381c00088132062292203dc3371bea3724168810b00ee119c04e85e30bc201ec27e87910ae6132405b8df327ca1fdc3fe880310b61f340be90af06d637e48f1828f04b62082047cdc90272203a03dc467013a178c2f093031c0611c470086790a36) (q (ReplayFast.packedGroup 6 0x1be7e68244809b01146e4801d0fc2380c23e804b82f63812024c0451b92027430782c71c0a02242448e03091a380483588710fbe078c450404580921974025804d008a37ea026c0490cba050c02580490cba053c700804d1c1a027423582d1011212241398e03110a0ee49ca404b8096382c0548dfb04ba01240268e0d0cee19cc0258e0b015237ec0558e050e5e053c700846b0cba01bc6fa809d015e37c413a8fe1110a222480b87cd0802241c27e8bbb1bf902be0258e0b015237ec0558e050e5e053c700846b0116012432e806f1bea00140e180af1fc222144448881202e1f341ff829f0802241c1dc8dff1bfa22ec701802b0e2e3612057c049009a383433980ab1c0a02a46fd808b0102053c70080af0096382c0378df5013a179c2f98e0904220ad415b8df91bfa460c9a083411c4e178a108c1c308d622ec397902a808b053c700804d1c1a02bc0378df5013a183c16383631c0a022470181e308d6123c1dc8e0907fe071c2f9886d202e205444281f7093204cc222802b008901260268e0d015e01bc6fa913b241e2ccc9578df9001a37dc024814f1c02012c705808b015202ac6fd8e05056a0a44129846b17a9053e0268e0d015e1fb2026cdf70096382c02686611c021974057814f00fe291c122414f8096382c057804d0cba19840a78e0082b70a4416f414f809247149e8404d809a050e70280af1ebe012c7058df7272e095c53b92df14f101360268e010096382c0488dfb01521c9c05793bb1bee095c283404d815e012c705804d010211fc2428e051c06050c9dd845f088a4b7c9cb8ca28287013405791c4809b012c705804d14b60274431404d813a01344318dfa809b02bc800806f1bea053c704815b1bfa07140268e0508de050a026c0af01560134099874082b702bc0378df5059e3f541218e05255e11bc2c2414f80de37d404e847b038e1ecc6fe82cf011202ac0a1c5851c0902be05782631bf502be0258e0b029e383439481431c0a02ac04e80af08fe0224159880705aa09346fb8fd1047237e4154836b05223ff481286fd1569053e0a18e0501560274057847f25b102be0a18e0501560274108814f1c02050c702824d0096382c0378df50e520ae4283909702661d0470481c7015e47941b8414f828638147008807049a012c70585e7029e04cc84b8dff076a056c706822b10ce471a0adc0ab013a056a108ce0d02b70b4481d414f9c02053c6f881431c0a09340ad84770e8238220adc06f1bea056c6fe82b70156201c0258e0b1d1a20bc057822b0e423a44706415b8156201c0258e0b00de37d404e90ab1c1a1ca415c8479015e20c441788751176071c0e08e091be62c0424093030ae6474c701905d1bf1053e0a78dfd05f237da0a7c1431c0a0274055824d00de37d41678fd501123824241880b1c19050e403824d0096382c0378df51bee050c6f881c3027609a470080910422053c0ad8e0d1bfa17cc021865e84d3012c705872f100e01bc6fa826903ee204c40b90050f9a463448382e5045637e46fe828f1c1a085c79e91b910f637ca134c06f1bea17cc1c68e0882b701bc6fa81431be204ec4b4414f88d607dc40c8fe0828701bc6fa804b1c161cbc1268005013a09d40a18129255e0d146fe82b7120e0b8441c8e01111611ac7f0414380de37d46fb804b1c161cbc403824d0266056c703879b028638049ea88851112212446887cd06d21a6411682e4828701bc6fa838d1c1211b40e38ca10b0a383205ec523025502be40382e28097099c0a78e0503c601bc6fa81431be2070c1348dfb23aa02f470680af1c0219b49879187001e1fac701804b1c1211cc2f98811238102be0378df5028637c409d806f1bea050c6f8814f1c0a078c1348dfb23aa11ac0e187cb202e02bc1348dfb23aa050c6f8806f1bea070c0a78e0503c611ac45d881105ea142c70484fd017a38343798e03091202748e085e70bc50bd60378df5028637c40a78e0503c609a46fd91d508d6070c95b40bd84d237ec8ea814f1c0a078c0378df5028637c40e1846f0e560bd470080bd1c0e1f3c9ea40bd817a380217ac14f1c0a11bc1348dfb23aa078c0378df5028637c40e1813b071a38242f98fef06e109a60378143015209a47068049009a003c0b480bd2842380205ec14f017a3812134c14f1c0a01bc6fa809d16ca0d8c70086f31c05053e19d814f04ce02aca12414fa3aa201c33f80cb1c1a050c6f8806f1bea04ec3a08e0908f6070c700836f0a160034015886b1bfe0ed420182670cba401c19b8246828709a470281431c0e056c1338f5a828719fc1348e05019638341ac80ab05ea38241b58df700de37d404e814f0be20dcc23f81431bf6093c1b888170f9a1adc6fc87b323a637f21b9c06f1bea0d641348e0505ea38242f8814f0cfe032c706847b06d613f4700836f005637fc862886d102a0cec1b8c80703ed0dbe055826700910bd60378df50e82147c17a436b80de37d40e38e0922221d0417ac14f1c0d09a604e92ad1bf602a417a826910ca382217ac06f1bea380c37982f51c0109a69568dfb04d202741b18e0d06d60f1ca10436b88da4ab46fd90ef1bfe09d40f1835909fa38041da83fd202e221424e86f50df2227a1b1c48915190d660378005013a04ac0ad8e0706b20d8c7008e0504ea0dac704861309fe32f21b5c005013a) (ReplayFast.packedGroup 6 0x22ec3e58811200a001c01d8df1039e000404580451b92001404e8e0523b602c46fa8dfb02f2387c6f9941b1c1d001e01d8df1039e01146e48337000e403c6fd4007800201146e4803b1be20cdc05680071bea08ec6b1403b800201146e4803b015a37d40a580451b92000401d804b000e08ec02481231bee095449c404b8076012400080451b92001c3c6809d000a04a40258ff5000200ec02484fd00fe01146e480070cba37dc00e8073252e14a470091e7080101ce00080451b9200ec003865d01623814056804909fa09340d1816f0a463802025c001007602b46fa8049011601146e48005013a1f54003878d0096381c28c8fcd00e6411ca24824d007d01ce000803b016238140568df50092012c703851f1c1217cc408808b008a37240a58230809700040228dc90faa05f201dcdfb009213f4000808b008a3724002809d009604a41a28dfd056e096c0398e0100761f5497c92f71c1211dc0f98f96807701cc70080451b9237ec04e8005009604a412d83451bfa0adc000808b0076382c04782091c0e4154704847703e622ea047c09d000a04a4024879109fa01146e4865d04760244a1b90551c1100ee04e800502520d0c024879109fa00ec32e866b01221d9c2938e08807719fc42a80451b920274002812904b60d146fe82b70002022c6fb803b1c0e4154704847703e63f742398df91c061ecc9f48e0c807701146e4801d04b60cdc0008151029a0b7470692af0076476c6fa4073813a00140258129068601243c88001010214a4996404b9bf60124000808b00fe01146e48005024601cc70085230a5214c42968e071f9a4a5c704824b23ae093420486711c1a005c705847b00321ca4025808e80e704cc6fd8001011601146e480730faa4be2039cff50092048c09984fd00e638240228dc91bf6000404580910cba3cc410d8df6812311dc7fa840080e7012427e800100fe011400285270a5e43ac7e691db049611aca1f40498002022c0228dc9000a0274098812b0266012470080731bf60d146fe92f90faa21543ec8df702660cdc0008081008a372404e82dd255e37d410285e280e7001404e8131283e00040568df5038a01146e480b11c0a001404e8131025604cc04580070cba502c7019411082640c467e8e0c8093001404e8131025609040998001010201146e480730092403404880b3210a503a048c005013a04c4000808121c101ce002809d025600040228073011f476c0b74073800a02740958001008a01cc0488dfa80e7023c70680451b92381c2498005013a04c4095824102660004045808105aa02cc102825b007e1f7c4458073012502be2a3854d18a5024e7f0813d1c1637fc336916b088d023e7038093011e37ea049c045000a02740958001012302b40b7408f808a37242498005013a04ac099800101020b540598205205e01ce2f782ea809b070c6fa404982b204aa01dc045009a3722000c00100920b246fc82b3100e01146e4803b1bed013649d87dd0f9a3b9a01dc01d04a20a4482b803a800301240228dc9013a000470290091c0601cc700825b009901ce0008e05013a423a026c0011c0a027402690871c11013623880011c0a012440380451b92013470580cb1c1a0ae4039824920c501ce0228dc9000a02740f981d303a237f46f8808f02521f54099803e809b012440380451b92027404484831c1a0ebc9ff40018092201c16a80451b9202740398e0b04be1cbc0448467009a096470080911c1a084c247848904963824701833703e600046f883451bda37f2000c50b0dfe3f3c00088710fbe24ea026c0451b92382c024872f04be124c40382d5000a02740498e010cf2122c242840b1c1a1d2c7048e0314f608ec11a8131009a0502049c65d008a3724024872f04be201c0488e0d09121c44701906b10de1f3493982e51bf20a3c7d04073809201146e480731c02024c32e866f1c1a02bc12d80451b92092449d40af8e5611ac40387d50fbe3fd44458292812701cc700804905aa01146e4809d1bee0074128893b0fba1f3489b8093048a084c044409380e6380402482d51bee01146e48251003a24ec3ee87cd226e3834403850d0e4202546fc80931e61025615a815a8127012416a80451b9202747e882c5221237d2039c049100e01146e48005013a19c40638df71c120074128846d0126383410c82b90e56092c025833703e6381c80780731ff5024e04e9012809b07446f840499bf620d40248093010e0134705409384ca382a039c133017a37c2026c74505f9012e2f790d5127501260228dc9013a012432e940d035637dc0268e010cc23834307804a809b0b0c0228dc9026e114a024c0451b92098403980491c1a01146e48005013a41c423380951c0202bc702847d090218e47018e090772471c43887df012637dc00e804d007a04540998128812701146e481f30f8e024c08a40af83c601346fb409588ce0b0c002809d2122122c2428407081638147048e03012a006400b823f10e502560228dc9058602748488e050e4e078c49d90610fba1f7c8188dff11a6222c34b8693121a127424d87950c6637d42f385ef087e0fb470384eb0ade07340ac8df103a2418c67e82bd1bfa37e41a0837d074d01ce0228dc9013a06ac1618df700e601347009091026e3812039c0451b92027408a807302664cdc1a280951bf9)))) (q (q (ReplayFast.packedGroup 6 0x4c92066c0cd032d103607280f3002d0bd637382f48817167c9d644038efa4f2a200c42924350ffe36c86be87fb1dd433443fb8dc2488205cc63301710fe623892c682af02c40ab41378f1a04da1fac28f165d0f76131917c877b156c92d43bb898249520eec1dd1fbd0ee63548b8c876f02949a443b58dd21e821d8cf9b11450ebe3c88ec887571db491f426f8db609ba1d3c46f15f10e863b4923886571e44195438d8db62bea189c31318110df636786d5091a4d621bac2c323e50dce4bc81ef13d90dc62d383d70a9a4ae21b7c68319c90dae2d2915d26250da616a84930e6d0d9e1ce93d286c716e41ce902286b3130c04541598dc605621aac76d22710d2610081b6868703bc0b7433b8ac63e1a17cc5a302ee161a17ac5ab16c50bae18390b885cb157429d42e38db222aa170c0dd1f610b7e3b283110626064468942dd845a469a169c2d31b661bec6da42d38de21bd46d842d188520f8423141578906055a0e3c6db224907160e381c5123d0b2e3b5876d19650b26227911f212a4aa2163c6eb26d5040621692bd09a20404018802d24bd0b1637086f10fca3b6215fc6d50d9e0b3438e42bd91d61cc215cc9751a7a32c2120c4f1048108d611a8a931c210ad629c80bf107d0a7e3c48348820b00c42788f9b02090a560c487a880df0d34167806e85270b3c1254291873616c42eb427589ae3d1a139c30711ed09a62f793e284c31ba411688bf1076128c324425f80ea1d848ab425d84e2446212cd0a50da9095e51c8cb884ab147c8d142539f92248c42888a515420dda128c9b50722274a124c76d07e9090e0c8819703c2164a120c03122260fca11ac04f152639ac14e8e70846325a41aa8baa801b0034008810083eb070c0fa422b8896190c651421b927611ac95f421984e2027210bc0c52839084e2e9861308fe14ea108c0f50413359c27a41f3a26619620f1c0c103250746016806883571b5415784892535068e5de8bb511d22eb20beca790d0229da0bdc015050e0a2c166930082f319842874167a266195a0adc281055d056624b873082a31b6c77a414f82420c449f0414d8e1e430a0a1cb870665050632b8763066504f61eb92f282730f9c27c41378c52102433e41318b5a27e206dc013001e03fa06bc0d701b2036c4e640d7943a035c5ba412b822e285406b8b6a822f036406d89c8822b2c7c586849715bd00ee01d8e251c320a4470e4111862235fa086c10d1cce04fc6ef410d829604ec6eb40cb8eba1d941a640c99b9e1874a1140c7a29a473c36740bd81623dc205dcdd51ba102de26092888167156c8ac409d8db2363a045c3110115025688f90a0812709c4183839d07220dd2048c0e1235d023e25b83d70b561382045d143035a386c7c0407985021b5203bc0170c5e0a1403ac42d0da901ce07e833280e3287c2d685a91a8d013600b8f330545012e052806680932c8c3da404588b23cba01fc95d073a258a01dc03b1dbe0a6475e403b853a0a5475a4039a3d647bc9908cee806f00bc6c240358e2a1c7424486d4800f01845c4400588b24832000c03b1be201245218039007637c40228dc9006a37d409c80070002022c0028df7003a198c01b8df90faa085c3fa803f016e0d9a024c03b1be201146e480351bea04e40038001011600140248dfb01660ae415a82b71c1a37e46fe80cb042e47fc01f87d50fc637ca024c007007637c400080491bf2198c6fb4049809237f401c803b1be201146e480351bea04e4000808b000a085c01f84ad1be5012600080b11c0a00e401d8df1008a372401a8df50272001c03c807501160afc1248e0d006e1f5405d92ce807f47e451591b8807301144aa4035800201146e480ad1bf60ef40038001015a37ec15b8dfd056a37e415c8e0d00f201d401d8df1008a372401a8e0100721f54a2084fd02ce142c70382d31c1100e600080451b9200ec6f8808b021900d600382b71bfa0ad46fc82b91c1a01e403a803b1be200040458081008a372433c8f3d06820d1c727813f09fa4be4a2087d4800f0004003804b006a00fc8ed40359bea37dc01d8df1008a372409c80491bf6000404591b704361f743e680491bf600d400380391c0200040458f311e7a19c4545404b80924b946fd4049800e0004058803f1c0900d600383370072380403b803b1be2000404580451b9237dc01f8e0523b602c46fa8dfb027209448db80491fda00d43ea80b70f9a1fd408b84fd132a382c02593f11c19012e000803f1c0a02c46fd91db1bea00e4700872908f6241c70482cb1bf900fe01c8e01008a3724236846f1c12383433c80c6807300ec6f88001008a11ac23c84771c0a476c70680711c11001e0228dc9282e00ec6f880451b9204fc01d8df10072013401c803f0fba1f343ea9035007637c40e48df3000e012c6fd800123b637dc0398df9042e0322039c0010116472404a86b30e421cac8e68e0c807300e4000403f8002022c022803f1b91012e01d8df1000202b46fa81c30073022c0228fd91b91001e01d8df1008a3724000804b1bf602b46fa80071bfa37dc48780451b9237dc00e8001007637c40568df5027202c470281cf011609348c18df9262e40c401c404b808a37241de80451b92092401d8df11bfa073c0228dc90002022c8084007800e37f2024c1111fce46da003c337007637c40e780010116) (q (ReplayFast.packedGroup 6 0x5c41368741140632a4902825f0d6d1d061ce8fd30dda48dc4808f3712061dcc370836723260e8490289ff14021434a16444790a232cc6708bcb13fa40fc920920502e209b412c825f088d18265e8860913a10d2660b8c0f1836275437085ad074103b607683488e272f3c5e6850d17810dee1bd863e87231bc433b437b987e1cc4175871306f614fc77089a30eae1d021bdc391246e240c42887850f422f0c65c8abf060e0e741b393c71fa6247c65a837b196d1e865d58c3d073a3f4c37687730d260d9c9e38c2d1872143461d4785a46e240c4288ce117962b1c183839d06ce4f1c7e9891f19ba337c1bdc6ed0b624c8c0e1838904da197c1bd805f01ee5022389cc17181e1c4c29f85510a8630544b28c110eaf080407685cd21da06f422b86128e272ea43bc8c1b0f5e1eb491b8693120630348b983d30e52129c9e3806524be3062175c72d02621ca431f82cb186e2eac61e8bf718660bac4ee413182621c4c4fa42eb8dc20baa3a3cbd10e121b841d047458cea2f2a0eec201036e07740b44741985e25a42a88c3e8e772f1c9bc8bc48d7f1afc4fa47378d2e30da389c5ad0b4632ba388c7110e260222398c673186d1ca63948baa8e5b276438541f5803a07d2394c39d17ed087610e828a8e4f2cdc52e871f86b625a2344c68919b91c662d185af193d1c5e2d089f28e1f03d47e2470b9b1230fa384c9d10b462f1a31fc63f17ed1c064ee8bf720b230ca223c6b7088d1bfe03f8f6e8dfb1b4c61f420781020214103425984b21ae465146f3a2ea13d42638425884a06ea0a4d17509ea13ec26384c507e20524017842486d30da4964414982920fc2369cbab0d9b0d4c59b46cb959208b45aa46c786f244aa17ec2ab055e028c17e46c39b1622da253c4a717ed19e633c8c1c86730ce4665468f8d1e1a0c53c46bf940a150c4fb46bd9b160d3235dd0a522411ae637386e119511ade36d86e119d51a664ee8399154d1a5e37486e1159918fe1c989dc8b2f43942cb46358eee12dc18386970c07180c31a863f07551a5e3bb84b7208a1e74481888f04e618ec95d469385ea4e3a342d3a519a504c62cf81308cf3305c3458c1a8cef1f443708fa90e6519d65e8868b17a519ce61e868b187d129e1c88aa684b31b8c3738ce080ef0f7c1f3807680af455c0c7914b085a0e0412c86d3217a129c02b84608cdb0a0494280788cd719ac1c091568cd710b403a86d30c4e42fa334d14b24f61d84216807523c2165a331ccbb1152338a32fc4d120ee005a03bc3f122ae063c03b465187820fc231cd0a50ecd14861eb8c2e8a37148428d44a1a6c6450c13e84d0884b2d5c0de42f187be13ca174c065055e45fc17482f1235e06ec9d884a1142e109c24384250c7233fc7de80528c73004413e8b56815b02b416082fc8c6f37640a58e688c1f04fc09d8de08c1b12dc1aa46098dc248122f8c5f1225106d603581b48c0b173493543718dce0dc2301c63716ed180637386171f1117f636c86ef0e6117de30b86810c8d052601881488beb1dac9fb43638f0a0d8a20dc5b5083517c63b284f48bdf1b3c36a82cd23c517b6606849718351796250928a8bbb0f9497145c58abe1e248cb45bb814e058c9dd84fa88931bbc22487308b6f1c0c4e145b385623e820fec55d03f9163e6968dab184236d2010ce831d5e38c40108e5a8b1b31e464185b318d9162e79a838680f717cc03d40998132463a29cc7910a724b4c3b285848b0f3ccc27c4585973e046a2bec4bb18a9134626884cf002d15565db8c8d06ae29a22a5ca3b0dba28420ecc1d904190b6e31082db057d073e9df8658839713dc260831321e9072603c84892241070e317827f0da107060e081c90386073c74441c18a9607040e58e628a97398472f42ad85020ab229bd2ff1b3d11ce2398a110b523452234c4d101a101ee234809b00f63fca29ac62d0c5e1032224c44908821af204ed3fb222a0272298c053225512062408f7a8a5f16bc2d589f485270d14149452d899214da294d4310b5a16ac509452781ae24dc06e895a8a4b02c4258452189fa152c66d8549131d0fe61fc907d1f9d04f62d583d725ba04f228dc54b198d146623092f508b9145e28b8d1d0dd62c4a28bc6e90dce2b7a287c6e90dce2aa2286c42d220d142e9a692888a130c5484c45078ef616d43dc45058dc24922281c1ef0a9e1942067c197032a4f040678013010a103c29e45018ed63dca1bbc851114a0ddc3ab8f3a88eb11d448144f7898202cc2ad83bd081a0efc27942779ebe09da066c0cd032a077c8a944ed96f6005c3179274895b103c2fe44a99aaa1b7467c44a589c20f4c6a944a38b6a094a24ecf550d9d126e2ea894889331b6436e8b66891b09b499141078026003c083448b8ec61d8409280d0890b1a3c61b44819a564b4a16dc713220d094e0bb85a304a507de04c82db23ca07da23ccf9b277d11de16789b2825704ac4c980dd12b111d6447922888e7169c2d78a3082b31bd40ac44718b4a272a237c76d0ede2cea236c9db08d716b4a17445f99ee1b6467c4455938224bc1af89f088a729bc5a4835b12f5112e6ce8b2d1b41111e36c8c88888b18843548654882b132420a8592888740fc2d88d0e887b099451a82a8884344d4628441f85ce0bb4044441d86e6320220ac4c9232a43dc29a44138a3e43dc8ca44118dc2) (ReplayFast.packedGroup 6 0x2da3a2c44716091d06206880c8e7705343a547318c422bc20bcc3b702f1006e7168deb1cfe006c7474709a41e2ccc3684179a21a028c75240af815e31942a18c56816f121405b81790cfe28bc184865b0caa0ccc3118447153905e60bc9326823f1e4408f443982d205ac021929482f3121438480b70e621e5402a87410cfe28bc0bc8e2f1f4e005c08e8f33081a2dec068873b103a1dcc21c473b8bb20bbc155862116160e0451a4439890a1da433f843882f3121438480b70f2a01543b984850e821da433f873b13ba30bc61a8c39166e048c0bc8c308e8319fc18490b28e774ddc21ccc2d13ba19543108b0b1a4a30ec1cd939108711cc63848ee914b91c5e3b187168e330fac89940b7890a19fc5c680b7264d1c5e3ad87188e27005c8998e348b6f3df432d42a987ca196a0eccf4318fd02de242871307d20f8433f8717145e005c08e8795016e16dc2b4870900aa195458587310086098c15481d902d10aa61cd87950cfe447c1e985b700aa034c154874b0dda42f4917819f0f2a1e4c5388923111e16ce2748c2e85531e543c9856908b616cc1548e17154d1cc6135816d0e470bcc0ec4717890a1c4c1f083e916f61c2433f86551a7e1d843ad87168e330d345178d3a8e2f047403745b78cfe38bc1f285dd0ca6079e312840c816f12140f3855b016d079e242870902461e5402a867f03ce121c32983e107d216dc51787230a7116de5bd87170909121e311848083cf121438487910f2a015433f871307c20fa45bd8719145e005c11b9153099a1c8c4eb8f3f03ce1794243848f1a5e18842db44878cfe1d2c179845105de121c28c4723a30e3d8463982f305de146238cc4850e260f841f48b7b0e121c5e33f8a2f1a9d1c4e8e884848e13113c24247018102021410646bf8b4a169c67a46bd872e03741aa468f85de4bf2345c3c1081905e62dc8178890b30dc242868318711a26140887e84a309441c9839915491a166b68d91234a352233cc4c10a7919d66b28d768ce74c7c243862a830713240c146358d1e1a2453b462b89864af2304c7610b25180e03e8d388be300bc0de45cd89861d9a2e5cf3317fd163e7d289228af309f4155455187460e94044444781fa111a296c52d0a5f13d427983df081914b62628f33081a0f9c27d450d8c561d84314840d09e90e1e18886bd070d121611d848489474e445798a1488f70eec23d448da48613d2242c48514b911ee1f890dc88e316b4238434384020d0a234c0c1032d111e074801688871b8c5794415830e11a217fc6e305fd05e63cb879b01ba12dc8d2888d1e6e225c0bc92cc873b464c644437b97560d5c52e437793ba16bc6164367993a2cda1a4c4cb129d0c1e38c871713f10bae37e8f8f02e9097e7df8c3a82ef0e4c1ce81af0b6a05dc1bb892282eb30fc047c1730e521bf461b870b011e2eac91e89dd17ee30d412f8c330b5218fc3b48c2f134618d461884c905d630b40ba86db06ce30ea0bac769122205d481042eb8dce0f5c9278248811f1f0404742118ac60842139c55721b9097e1c984a284a7173429641738e5a1bf2089c4330d9d03b62da92c0811f30fc37e8731011e03b412f853f041103b639480ed0ef205cc5fb8113011e1e744818851236205c461b891f0b624c7c1298a0302ee333a129c7690dc21c02076c17317ee044c0478bcb17a21b8433a872901da14fc129825f81ea1c2a129c9d10ed245d45e3870904a616d439d9231179103b65e886e10ee627443a390450b5e03b20b9cc370ce62eac047811317ee30dc07d872902e614fc2f841738ef21e744818851236205c461e891f0dc216c41d0931f0af230ca089c63f02262dba0a4c14900ca1bca089d117011f023c37e40eda78e4f4c7e986ed0e25023e16582eb06f6044c65d8ce319de2f4c60e86e10efe0e740b98853248209b40478a050b5a4c9437686f50de233a49918cec811f32ec370877f073a05cc429903f02e2023c0768edd232a336c2d8904281db1e4c076821e82e724ac3d887b72766464c2d586ed19d233b42868caa811f0e743bf903f248205c4136808f0b4a16ac66d8cab1dba097c6638ced096e464c30c82731245023e3709023122224642d88f37112a46542ca9193198e1d84676808f00ea32aa089c37b05d61cb408980390cf24d1c3b981730d160c1c9fc853f0a8633143c68edd0b9a43dc296430782264d1c39682eb06f619e43b98173274e16b43458745060e0b2c31a8603198a12d41a482590d6e0d9e21692bd06690d261ce8911204605d6427844282e71d141ce8039059633844fe84470b5a248c3db91930dda1c8c2c78911109e12349204113985e0bac396837b069214bc3b9853f0596150c20a860902264fe41b38cc482270e743b986e10226214c49587b10f6e4ecc8c9942d0b5a1bb44ff850d1401044e1ce83070a8615442a687730ae640fc0b886850b5a4814992817302ea408c420847b0b9622b48028113067d1a1635f8edd13f5182629f8c0106ce2f1220ac53f06f60bac6708bcb0d0a111c65f839d124617348768415232610cc66f452f8a7e303c60a854318220d9e76e85cd21da105487b83c70a750d2616583490ee648dc481890110a23cdc2238609178632e44fa839d24821b841b3919320a209b465a8cb70a5e189c03a8c9a8c1348dc48188510ee61a4c304903f2482))) (q (ReplayFast.packedGroup 6 0x1b34180839d0c3214047a384d71882112462d45558aaa29849b08a5e82e705cc3e68f8f0c7d1ffe3e080728f9b05cc9bb46cd98be322c9b08c4e884301cc0da8d890ffe1b32039c6d300e61e5444289a281eb4114401913e80e7362407a842100e61f346038779011e220a210c7cd180e1de4047879508421f349bb48038ed2238498a8ebe8843411436e84208f9b03d43ca831686e341e498c8088862f01543e140f58ef2023c1b88c0710660dc40da80f51b12023c18b8f8f10050c5e3bc879d12060c5c7c78848862f156c18b437181ea27646c440f5811e03d43bc879510c21f34a0a8371226903d60da87791b12023c7dc8c0701ea20ce3b4879d208a240c4408a0c81eb36240da8fb926ed01ce07a8072862f1da407a92d7062d20162d58ad682f33b2c353817884eb03bc13e840c836b1de443f8805036a1b4c4438d891dc2023c3b4879d04ea240a40bd20513b909d619a832f256620cc0788b8707c250ca0dac7950d9a22240da8c670aaa316425b8543104e321c4458c8b25ae37320dac8890d9a21fc3bc86190db6023c3b48c2f036a240c3ce854313c63e3c19785ad10960c0413a8500836b1b6c0da84b7102e3e3c425488b8f8220120dac619036915f64e3857c91131b34402888784223622402c87f0ef2362404786d3110e20142368f2b11071da43ce89031067223c9598f8f065e0cd41e9830f061a034c078801709d20f844f0933f27223102402c08f1e561e744818c31111e11b444183351066034c36d8804910f1b4c442d23d1b1101ce03983331d4e0fac5c34883866a3e3c06993af267d2206470939127310c5e30c88bf11ee3b6425a924c84fb0c5c13e81e387160e140f1457985de15e243fcd8913b21b3240cc201037a017c8d7833b0ac649c427d42f598860bd4629433190320cc243dc4c318c64c7a43cc3e118ed1ac6358865a90ef15c441f4875a2fe02b45cb4873a7120aba438c6dd148121be07c80e7226521b69648d85142d149e6c9919f044e2a3a1b4c36922fd141e5ef8be30a0e2f7206bc52701ae265a435caab18be316c10c8bfa90d31b64433c6dd189d2196161824a8ddf1bbc33b41b5a5ae23da097c12f237e451c03e81d703690fe61fc866490c73cc415547f58fea2822039d25903e619643b1807290bf4e0463e48198eca2062403c8071039121e30f848690bb1dbc7d543438ac60d0a130c39504c117de37085f683fb17540fe42a3898a0a8a2a6c5a5225d0dae2a6836a835706ac368485b8ed623f21d7c013075d0b7e18a82de81931bec06448578db2412a42ac6e12111213e01890c8909b1a7c96f41738f2a05ca425d33d17f921264248693267d21265fc839313bd211602e931c908300b421e4839866a0cbc18688372192018c339c2b10ce60aba41bcb9722fe19ce173828c821318ac21b8085021219ca413cecb104d13be3b3892109de2a7241ac99d074120ce795904480c3018401948318b623ce2049c09317cd20be2d28c5e904f08ec175c79505d520862238334903f102431a4819861a111c09c8b86902f314c90289e28afb15f4629439d95360e7240ac23905f5204e3b980af208920462118d86901f293c1ca8a3e901723745a24809a5b62cea403c05107e9200e4018c028e37028438d8b9a900b319c9d78c5890070e4c4f44801971e16945b847ff81ea48c2049cd5515d2024c61247fd89d213942d584b71a010be625d85c105f11fee5c3832e8ff3168c67847f78fee16942d68a2c8fef35042d48a188feb167450547f18fe2286c2d58a0e8fe316b42d78cf68fdf03749d747ed8fda28742d48d448fdb16942d68a30872f2d141cb89ea817f05bc05f816c8fd70ea410581e88fb3017c9d5418d831a16623eac7d513511f2e4d586dd13611f2608483308de713ec90686f28d072d745b685ab16c103de4ec8635066603dc10b82b48c6b1d94187883e8c230cbc19a80f7170d0fd672883f5151d0e662d485a713550dbe5558bfb012631720e3c6df150106a63ec89ad1505023e3e581a9011e1e5405b8172811f1f2430887c9016e1e54047830b0f960dbc31a81c70ed21f0461c868313fa2b1c66983990b524dac488892311aa342a31ac0b70cfe1f945c686348fd31f24308c67f171906ee0c28b8903760e2c0db80d100b2184494f926886df1f2c1b78cde8fcf16842d38d7882f30bbc191817905611f9679892a8838f071c56386df19bd1f8e55c839516911f8619787df87c60c3422340b38ab61304178840d01651f765598c8904e2300a3edc7db134a33aa3edc6d91e991af62d686bc8f9748b43e547d98b5a16944d747d5873228fa3e7c2b1215209aa3e5c7cb0f911f361a98b428f9702dc3ca8f8f011d1f2605b86d28f8f2d042d38b388f53009c0de478d85da010c13544a9a41e1e3224cc499168d117e22f86e309511e163d4878480df1d8c03747a18f4236bc36e8d2085cb048c17246c1899a047a12ec27104ba49f436047b989a2164a3d9c3111a151ea636c86e516291e8636c86e31a3d1afe35f8d110b563502348c6911a8a169c67c46918b4a34ca242c67f223d02de3488485016e3b2c0d4479b877e14e20d4c1a918791d0679987408f2f16c48d94691816e1a423c6c24505860aaa3c2cdaf0dbe2c5a08dc3e102351a4652e869118791d5e8e68e908e8f30a459d40b78f82) (q (ReplayFast.packedGroup 6 0xbac0878c37185a30e44ee8c3d01b230ba175d4350ad6148c28f8d750ae21a8c9ef92ab0dda4e4c165841102ef27741758bf7186a05dc61942eb9792140c5d442358fca1a845c1408d80060cbc1858765061a0cd407e874501861d7c19e830f0ec6082c11a82eb025a023494687a504ca218a19ec885215202a415842eb856a0f1c2028409057d08d6001832f061e0c2c3b2830d066a03f43a280c3032e1f0c2ac87a3025a176c3f587cf061a0b9c176842f049507d63de8570839b1e2415a41a3970e05ec45b419d8ed6477a08cc07f115504364b885b512e503b6009812d0ade02ec17540c3802622a2046c3a90a3615bc05d803f011900d6041807d05f5000e7c780030fce354c0118003066a43240148f8f0752082c01a91470ad60ae405d803f011a040425581671e0d02362ed89991e1900d600187e71aa60cd48648029001e3e3c128832f061a1d8c3af8765018600d403f807d01020a1c16c8129011a04043cf94351aa63e3c36891950dda16c439482cb17b102362f086d123ae14f201acd5304a2082c01a8101286a0234086817501da043e1658710821b354c3cf80bb0ae203b41258087081e14f42d887290596244479b8fc3175503b6351881504d502366ba90d3232900d601a81291afa15c4046808705f645e2046c5e1011214f46d38881081d00d60418085050e0bec368811904d5000e197833500061f7c6a9400380063e3c011c7bd02e9000e197833501863e3c18684470c56065c07e83a90ec61d94011807f00fa020414381290bc222dc036808d00062664444803f1c523b8c14c8ec080073e3c143800302ea4a3401a40039f1e0a1c07e84470c5617842b784f10006092a01dc03b027608d47398e7d074e39d201dce991d461cac74d400380da3e3c359820b049a1a8c0e6841701da0f7400189291cde04ec74a400389560ea410580030e5200ec086885f0c8624a477d410d9d321cbc74d403b9cf604ec75040038752163401d8e8b1c523a7c7718eed033a000a01dc4730f3e09446368a9b0a561dac01d8235122e190c087887d034503b6494810c811b1d8c3af8679078e102438e86d680470cbc19a80c31f1e0c34223862b032e03f412883a90416093442580670726222401f88870cea451c2ed89991b863a2c7148de71d8239e474f8023033a0234411833d03ea03b44994675866a03f4197875f0eca030c3e18559107e2efc6ae4393866a0cbc186844711a2212c197833501863e3c18684470c56065c10591470bb602ec08687eb0ade163421786750f460e4a468c32f0ec61d7c3b28f8f11a20f1c2f748d1865e1d7c31a85590f8522ee35584568c5710cc31548b78ec6228c5c348af8802005a456c6750b1922ae1438034915310cc8d548a388561b52450cd350b29141e6a692291b0106be2838d41035e34da3cfc79f0dca1b8c3708ad88f3f1e7c58886eb1a351e7e37386e915b919d633a81d90d021e7a33ac1d90d0219d244fc6e50dd236b2445d2ab07a122264a0892d128625340bb894a910f1b9437489a0910b011c0148334910728dc658447b9622365423d8bee9007200c675447b9a9a36a490e8c2a84e7155c13983bf08f5140e5e18503178d2206338826a90ff2f4443f8bc08a6714f40aa853290cb007c10d4849a14e295409442038406004c21d434991f20d2400b467ba5320afa23fc1c92161118e3578654866321246b540fb81f60cc222bc86504d5108e2558f8508fe118c02d84b08333216425580130852115c21181992259125e6778cab092e336a0b3c98d12fe125c4c24141828203f40b341cd8c4e0f440e6867b27e20c2c8f186d690ff125c5e441ed930a262c4c68931130e26244a385a903d921ee9bd930c85d70bac4c7486990b2055c80491068e2326344c486f5082110be3888239220e10bc044441192ca261c4af898d082224c201ac0350da10b36166828690c34294368463780620fca307d1f107a10e4e307863685f30e4c17c485ba5762bd2427c3e12565149623f85249033336440c8a029097011c07e8334909313c4198c3df066120ce66c898d140633146708c1b03de16e43b583932209209e3b183d084e3308c1388ae29033306c5e88177199d200e65c8bd118364874566429b82860a6a3ffccc3196e466c66b47f9a5661f9e427833482fb1a340be40d981b21a0430b813c8f9b1e442ae812304a51f263f38d070b3a3442332c5a70b4216bc51244439972326c2218cae811f1ebc04787f9140d187630e86fb165a13fc33247798ef216bc2d089bc8ef326dc2d18ad48dbb03bc40c46d3898621ec1e085988d9b168c2d08a0a8aab29f42d789ae85830c442008b7a824f45fc5cb82c1024d15363ba877718d1135e3bb85472089128e46b821888934b848aa80e501e644ca039c07317551086482885a80e701cc61d439d8a861a4a1abc4b70a990cce2d689dc80e7362403986d305d6050e0a180f101c607cc1f087fa82870ccc0a187631e9d050e19981430ec624d216cd0f10f9106d61e98368834307fc51541738f2a0152047c6dd094501ce21081b51b1201cc3b481730da6023c4ec94330ffe21a4470892325663d441978335187a2a743af83bf05b20682047c6d302e6108403987791b12023c3ca8769280a2764a19883311c223f448b835711da248c46088db0aaa209c7c787c1065e) (ReplayFast.packedGroup 6 0x1fec19a832f061a05d407e8469108a1d8c1d488a31e624a34217815f02aa159c0f44093800600a4197830d066a3aa4049803d051a01fc041808703a24dc2049c0031d5200a401e832f0eca1d7c3b1923d02ea1fec0498f3081530c3419a816101d1024e351931b07da222c7c28f3d0d9d01b6337826a807f1b843738d28807b4df4155401d803a00f43eb881b045e08547988ee4805300fc3e080031d5201b4014884f0ff501b6001803f042209441d48ea900da00a41dc8335065e038c3b2875f0ec60c3405d807305360a2c2948b251d961c541698dc51c563b94762891105323cdc8fb8b18805300a401fc0bd0f7a000c75480a9017a024c08a803f07720944058928d028200fc05e80031d5202a4049811501624a3438a83b903e209441d4876b122e1f44394887b066a0cbc5538ec501c61d943af830d115e08743d288191dca19fc1c14115833e10043fd40b1800602a405e803f012602c41dc8251022a050654d82cb19ba337c9048ac6827b1db46df82711a9504b6494887b1e21045605e83b9007e07c4128876b0f62214c47e8891000602a4049855f0a7e0cd419780d301c603c418688af022a0d54914890a822b0dbc5d740b18d461e1c058410f8c523e6440840b1866a0cbc07881610ec609ac89e82c305f602040588d87177e1192049c0bd007e0ea40018335065e03c43b2875f00da08743de8093251a1ca4080c71510f62a9c7628ee5053238aa049c0bd065e0c3419a800302c2024c074c7a308ad024e19a800302c202f42af853f065e1ef401f876501a60ee426f80a904a20ea4351826b006a0b0c16c88a105f647343948c370bb650d43b588fd0f62224442980930ffe24a491340938126095c3fe403f800600fc19a832f01e2068a01fc00302020ea4394800f0c5a004c00a8003017a00fc08783b90f7a12ac94680a907da0cbc3b280e91156176c37f8aef19a6176c49488831df5043e94687bd0f12040400a8013001e18b426588ab01d217bc0418087078e405201fc00302020ea4394800f017a0ee405487bd0f3e004c001855f0a7e094419a832f01a605843b280e90bb600fc08781150eda20a46e14115a86a23f448888911e6e1a149d98506821f0ee43cf83ed286a094408788ed0596238201fc5db07520ee43cf83ed286a09443b589170fa2043c01f88ad025a3b0201fc03f0ed6244479b88fd11820452096c5db0c8622b477d41158c8e095c9d981af027a3292087c5db07721e7c007806d002600541d486a304d60b546c688610dda206449487350e663b04714822b1df5040619a832f01c603c458140fd8802433a076c6d5059a1b3a05ec32f061a1d8c3af876500060cd407880e3015202f40ba80bb170103a68d584330ff502f603981750177354c6c285ee815348f4001403f8ed61d4c30b88e106aa248c0d7403b83de3212001cf8f000500360eb8848800700343df8002801b00343fc8174801b00341048003001a3d4427987e100531efc0ba400d866a13c407e80e903e6000c2b081748007000c006832f066a1d7c18580290ff2432401d817510821e9201dc00d066a00a4864802d001e0cbc3b2830b067a08d400188390ff200ec08a94351aea09547f58085086e166c0bb810e80770cbc185830d047200fa014c00d065e1d94185833d046a0c3419a8003041603f4223802902820bc401d928d10c60b9c9ba803f851a0aba01dc30d117603b43af881e80530034197830b067a08d418787c30ab204b408040238b523412006cf8f0046000c01d833500520ea4039800d0f7a154c05d803f015102ee1d4820b164a37940a58e9c801b0ea4039820b001a02ec01f80a907720452054c55300e225444b38961134e3704709400d801a0cbc8a38feb0ebe023431a403b866a008c01d80298052432201dc02303ea15c41dc803b001a15ac3c4832f0fce43243b2800f005a02a423280bd0a7a3d642928880817b02f47b8826b00fe491a08ac3a904161ca423682cb05d610444c686f1131502a60fa820b0725023604180351102092a01dc00d1fd6020c01a917880473e3c19a803b00461ef4197814102e9008e01d833509e20c8c011403b9f1e0ea4001820b049a0cd4197925901fa1d943af830d1042087401d8141022a023444290a9015602a403e8081239a04a487881c109e636141ef83bf0da6209441f872907b9023604680ba82831d943ef84f2822b045494681ec822b01cc4be408da28e3fac15a80830812092a01dc32f0eca000c3af821d061a49644108763066a0ea403984f1011a221485480ab015201f48e68129007645540a0884d0d520b4c5928f0b1dca385408a403ba1521d943af821d00fa43c41d4820b0382473405480ab0a7e0c3412681f108e60e9c4198729007625a2239c07f04950f7601d858d1cf204ec74f43a784ce04da046c33509e20cbc3b18659066a0234080c3a904161ca4175896881b31a8c3e1408da28e15640ba40038416000c19783350eca1d7c3b1830b067a08d404690c90fce1fe4007802d055e0ac413d82ed01b2040405d817508da0b2c94687108203451c7f582b5010a103c946817481b30ea410580d9072604040cf83a70e520b2c1758710874f21a4232439389560ea439482eb12fe26040b3898707ae3bda175c2eb029604ec6e942eb9cc604fc6ed40d99fd62164232853f286a))))) (q (q (q (ReplayFast.packedGroup 6 0xec4f840b181060a241c240a18ba619ea049c36907a617da046d18720be1b3a02dc89f163e1b8458940358d4e17aa00ecda705f5003600e8eb08007000c4ec800d0f7e1c2a006cf8f0019007e0c484cf0866166200ec13b1d0d003600186110006024c006400f804e1d22006c015001a000c0079301003a20dc00f8e4d006a03ec394887b07523c4c02d8c36806b00340078003003e007439483a91c9a005498088371ad605ec046847b006a1f74772408da60221ec1d493011ad6005441b8f1300b7016c03dc6811871016e4018cd8803f003400793010006007c00e80fb0e520ea443d805b13b215ac15c8f0e80b74c040878789077e00543d180f6806b1bc4644401f803e0f240018035001a007400793010e520ea402d91bb0b2604b202dc729003e003400793010006005441b801d02f610141d48003006a003443d8f05106e10fc19a89d90202016c85481b30362023412584b11d4620941598f0b00f63c42039ceeb164d007e0948003001a00740079301021e35ac39483b3075209341e68429033201cc27e8789003e21ec6f48f031dfa21947854073801a0ea42ed812c803f004c00a800301fa03da00ec00d01b204dc0078ecb000605d431480e9006a0efc211845c801f01cc00e83cb077e007c32b80031ad600d41e48015001a02843948115267212ac1d4828b001e3b5443d84a7017a1ec477e8f0b186e1664429888310fe05c48d885ec814300741e58003006a00343674073803a0f2c1df801f0cae000c0588174803f000c00e800d006a007c09a807313b20cd439483a9067a12ac00a8673036621ec7858de91d46052c0b340738006003400e8035077e007c09a83c9002a0a2c001800d021e0ee43948d6b066a0ea405e81010362166200fc6a3017500761d48003003a01cc006801f078a04bc0508b290772276459282d301c5028600180a1003d04be07487c2803f007c094c32f02331d9441340bd875212ac43d80bd1e163bf47728c2f186e19042208c131579043e03983a9164a1aac1698b2913b2038e2b885531e1d007e00683cf003e03a41dc8003078235ac00e801501c6043c08ac9d9067a115a087c4170179038e00683cf003e03a41dc8003078235ac00e83a901c60cbc19a89d90ebe0cf408782b90ad61ca443d8f0e821f0f341e0820303063fac21e81b30725038e00683cf003e03a41dc8003078235ac20b801d017b1ca41d48ed5094e21ec6178c37223a190477e401f879e00740068073164a0ea425580bd05a6125c785401d801a18b4367801f01c6000c1e08d6b003a14fc3d2875f0f12466415c401d803e003431680e301d2000c1e08d6b0866043c00e89d9067900766a988df0026009c253801d01a61092087c01508ad007e006862d01c603a41e08433079a0ecc00a8003021e007c4ec8885067a046200fc4ab000635ac1d4824d0e52007c19a89d9039a0ae200fcf071bca3bfc77c801f043613f42ed89291e19043e3d180e2803b09641658c2f1232225400e40fd80062764442856b00fa3e545cd40e98d464f5a071c3c11aa605d205ec0bb235219f205dc69f02e90036001800d0c21024e3de809281630efc6b58409251a27642b5400d801a00548eb4035878e1842006c003001a00d43de87390c2239340ba40a9922e09245bb88c324c100d601a800d00061f0c1dc80a90e2a1a8c3c3928d066202c471183f30006003401a87c301521c54351878701624a34198801307860f146c3808713b21c6c2b540b18e2a117430884830c52361a054c3b90152388c07d83f3002a004c1e280ed10da055c8bf40a99af61844316817b114500d600680350f7a000c0068035012701540ba40358006184421584290e2a1f0c3518787021d003604983b9001a000c19780350143445c1f6409780fe020438e40358eca1d8c01a40938e5a000a036c02702c606f201ac3d10c21003600189d9000618441e08d6b065e1d7c01a86350572003201ac53f001b00340018611002a08849548489006a3d9c4314035801a000c308801504424aa4197875f067a00d419a80d306020f049598d6b091249fc20b86ed0d46361c157843303660e4c085806d0ea21dfc5e4887f0a222f1a036c7290f6e24940368843067e257a036c923124a223c421833f17922f0c9158bc6806b000c30883c1256605d2006c00d065d003e3b5813c801b000c308800f0ebe003431a812f078235ac1d482b90e5220f473b400d800618441e08d6b24fe003401a84890ada178c2ed87bd0866028201ac75f000618441e08d6b079a004c244887703ea00d438e8715010610cc81c40358ebe184424486a31b0e10cc81c8f95006a2214036400d800618441e08d6b0ad61d7c0018611079a003c009853d1aea0034094807d176100a6021820502d900763168355049248a425a83d108660ce2001cf8f00063aa4014801d1d96050c798803c803b000c014832f0ebe0a3c1d48133063609340ba87bd0162024c38a80970f4a1ca443d8ec5003a099c6f44097865e05d404980a90005024e05880031d5200a404987fb07660cd4197830d02ea1efc07e8469247a04543af87bd01a61d8c3b283a902661974351928d2636043c51a815f02c205542b382ab055e07a48398467080e4e8c1e8875707a61ca43ff863f186e24a42808de71e023c2404b85908163000c75480290126) (q (ReplayFast.packedGroup 6 0x4e44627420789320b0ca13409da4060e5c9de809d236a4f1a0e3c76911c2240c8ae879c832f09e40bc8d4f105906460f8803504124dbc6a983d328661fa410f81911dc2065c0e383a0832f15343ce8903111e1da495d820711c106463ca821f1aa60f4c01a8209043a07c43f487310f860644047819702621d1c29f87730f3a1f4c08b42098442354a103cc6d0dc6310a0e3cc5f0dc631020d5c2590cb2195423c82eb0d5d065e6a9862104421cc404781910cf6081c2e98613090612720c8d0ed1dba13248c3832b032104ae37d841c822f13a49758117025624ca065c7ad24064dbc3d98396811f18846a981230f22157412981ab04f6023417292571e7e032a01ac035010707c4993407d89c62cdc06e89dc806b020c0f8881d0fd2023ca1a899d05661fa40f88083011e267403e82790ee61e74481821106460a4c0f887e907a611e401a8197246e071c4814035806a1a9c015828b0e460592047c07d0736020c0f8881d043a1fa43e0899f048a1e440918605011e50cc43d8799133e1da490f408f8ee6023a03ec08303e208743f4879500fa0824122822f286a268c4cf881d074109167708773133e2074a199044845f096432c420980fa020c10e81f10fd21e5419186590f8208243c987730f3a240c108c81d0f2a15145ed81c7262908263b1915280fb020c0f8881d043a1fa41e984791a123e6c104943500fa267c173812301960a2429f83a0832f1e5440e854506d62f6a03ec20903e211e410e879500fa00d435385d9051600ac58582f305360484106407d841250d41e981f10fd21e5410882091f36342410e8791045e4eec015807d01020fbc86f8d850bbe0f0c1889167104a0b7c0cb422f841234240f88479043a1e5414d86ff048908267cd8d0903e211e41e9821d0fd21f0417381230aba032c144413d824615740b5408383e204f40418d5307a61fa41048795286a20742a992371206223c1d0822f039908263ca81f1027a3564416413d827a020c6a983d30c42447c10e81f10fd2023468482cd1ab208243c8812305321d941889165239642fc7e0429982461e4471382670cf61c0414c42098f2a0822166c6210e1104f604186211aa6447c10e81f10fd2087c1e987950d5e04f4188915304131e4c104421f8c42356413c870884231e4c16640a19c4e028417240bd97b6150c5f240839aa60f4c0f887e90f2a0b641868d59043e07c4041830b05b20c346ac821d0622354c310808d07a61fa43ca87911c4e1d9c33d84b50ba608441a280bc8423207491b8903111e50cc108430d83e20dfa185cd531a1218847d187c10daa4d5c7e042d99aa607c423c83d3223e08743f482d91ab20b9c175c55d04ce48d2041c6211aa607c43f4879505d620b46ac830b1f3634241e988ab0282020c0c88edd0aee0822185c79503e20874175882d1ab2354c31087e907a61e54185821f843e0822185c3110f22389c3b3867b010a162a175c621223e08743ca82eb0f820bf609e86ae85d708741888d5303e20f4c3f482d91ab2454c173cee104131dcca19879d1206223c40e820920890b663ca911f0f821aba166cbdb17ca4e2c95d42c389320d7c161406f8ec201ba165d3b30f410b0e36c86e313210ae65658f2f09210ade2609145077a34ac1f184f284e31abc13842b5a292196a159c99f07410a6e0b793cd02c9060e4e2835d0305071e3b48a9916120d740e340db8982456424680da823f48c41dd84c10aae036e06d811f01fd01b60b0806c853305941a084ee851709ac2f5802b0cb50a26091816b24ae00ac5f542718e2e195212cc1230aba121a12ac7690ee6487a128c1e5263d08be11780d709d1092e56d8ab71e66005c27881ba84071b8c101424790de2e7211ac235152e1bac5b342398db21b8c50742358dc61b9454841c78f96071c4388a4a838f0b1c0e3422f839a1b8c37289b705c22a42104c1cd041207d695d81f4845710b49658079057e123c042859683ef0adc0fb4221a71a00bc0ad40a7a776029c0b441f583ea340210ec795043707c437e421597e2291204bc42d25960afc04b84830a31084627081cd074108263d586e509d24aec4dd820581ba2a52101c7ab039a1b9495d8ad283eb0734375885a83a30ddc1d0407fa41e08f417e403d807a074403f828c83e7428c0de41f1a1ae000c1bd41ed9eca0df20f1c55b22c1075e2d385a515a107360e68cf90dd62ba20e6c6e50dc62b420e0c677122d06c60d88a290b42284a0d8c5af0b4634320d7c76911e1068e00192a3048d066625f87c483070e642aa417b87ae18020bbcf33101905d6406876108c5057e2d484d682af0a040f14155937e16a4586414b89a210a42cc85930c0e06c485d846082871d3435a41419156021c33d413d846608dc45540678ec218b491d404b8af600b4025806708ba02049bf408f8ed241143ce87f1266a240c482808e82771e7448188bf161e469c67240fb8ed2246482288950ea21dd407d41378e724c0209ac1130cbe10cc0c6870d0bc504be0a686d0825b08dc094d3731e7e1652089d0a50226005a062c0c5023d0456a01859f0b56341a001d0d70005043e67985fc8203185c33340fd891e0afa07dc19f09c6316a07bc86b18b903a663a8c5b12ee102c4f540e386f24b0a06cd3851a4d02f629f853b043d02ee8c3912b1a5647a48dd403b92fa) (ReplayFast.packedGroup 6 0x1b9c3b4943311fa23040469433018b02dc1d0853f1dc2048c06280290eca423424d85d303bf08dc044408d8e8e4d84046411586ee227410e81df022a08ec373876911fa230405b81ec83bf077c10e879504120c1c2d784c3018611544e0880d081a0d7411989a884131b9c3b4821d016e0e8429f81df003e4c9c10482730779082607189dd17ee30c417c8c3283db30e459b82dd154d077e44e821d047650cc0ef86e7016e0e8429f821f0f9a048c06280290eca1d8c24d81ed24ad077e37381de818b048c8a98209059e08cc08380c521b605b40208016843f1b9c77083a08413048c8a98169059e436a0efc0b70c160e820e4c04301110456188815b271a454488d92fd022a002c0ef81930392173c2188608840f000c59b4203924623b41348c2683eb185c46641d1845a06720e6d3e309fe482a055c0ab095d036631980d88187130c06141c78cca1fd20ddc0130d8106de2ce86cc835b13141784011802206ea0c1c6df04b905de3b58fe480af015c3358668810f021c16d4175947a31420aec15d0b7505ce35382c881931dec064411581460a9a07bc3d30b0d03d603c81c90869038611c854a803f07c410e801f017b08ec44e40358ee60d9c822401f83e24c9c3ca8035003e087418b805502e902369f78b46807b4ccc82240318b4e30d200fc1f1264e00c400f821d1dc208bc4ce403183e24c9c00f8035043a1e5401880550f861ac432d8d53040200f410180e1023a4da201ec20103061962018c01f1aa607c43f491410062201c3b980a0806302f400f821d045e07c42a6801f1aa608743f4803d062200c201ec54d0f3a240c46b914107ea0e8401e85ab01ed00f60bb8ca880631fa43ce803503e2007c6a99141043a08240e88b312089007e0f89327003e00d410e8ee1007a267200fc1f1264e1e5404680311a123e6c01a801f07a608740f887e90f2a0154100803d040e08442a683ef0bd636143ce83c30d5e240c42880f5022a2cc45b783a0822b08041088d85036e17442cc85cf02e2107c155826d166e44645fb40f58a9a1e744808f371206235c4478905040e1da418881ad022a4114617808fa57613a4975832716f100c63ca803500aa1f0c3ca821d006a015400f83190c4234247cd83d30fd2023c100854d039a08443ce80d31b0a240c8a682bf111e123c32f8b310b65007e0f8801f22820f4c01a821d0fd202f40188807133a02843ba86bf038e316a018c0311dc24c9c01ec20101e900c601883f51a123e6c8a083d3007a080407a854d208a05cc2d88b31042206de6c287b882e705cc2d580731e7105ce6548be9189903d6684855d0246449c0b4802b0f362a72018c31100623b843c8892121be2a7401781bd04024c9a018cd0906220a548a083d301ea00c401781bd040248dc0e8803c81eb0c443b490df0ee21e744818901120a074446b88e11e6e045205ec173006900f63ca803c81431e7407a8902803f1e5410e803500aa007c31082fd223d00f63a38e65007a16ac0e3401f803e1e54046c03500aa2e6200fc035043a07c43f493270c4202343ca87c106220f4c10080a1003e1534770867b0f3a0204481920d111e07cc05e80d316621e74481888f09d220248224177989a2fe45548219189505d6077856309f60fac0bb823302e901fe03f84a88307189431181b703ea038400b4115822a060c6858ca6842303ac2f8420986224a940c48295074a0e8c8668d0927d5080e32c86b10c4a44cc02f867283eb017c15a82b0836f06dc0de818500be44ca0e8c9011e6e240c46b8a851a16202a0e6cf9b0c4206f40db805f22f60fbc8a682bf078602142478b8483071ebc2d58442803f007c54e92b4817b1eac0e6820303e900d60f88035264d00f63ca8e65046a1b8ca1340358f2a00f43e1803d017a07c410e8035023e1fa40c1937706ee0646103854d0ed2245c48888cf1e6e30c461d861d1871060e01e821d03e202f401a811f0a9a1fa43ce89031202235c79b80cb040e074205ec035007a08743ca911f1aa60fac1f1874104661aba01ec035043a07c43f481910f8200f405e8c0726de3cac10840bd83e200d410e81910f823cac2a687e90f2a35645f2879d12023cdc2a284030dda483c7e0403d83e200d410e81910f823cac2a687e9062202f401e83070f3a082410889031202480c5138396807b1e5410e803503221f0405e81f10fd200f4298875b0b6217648b48be5030615142a38f3904121bec1cb83a0817b087405e80348423153482282098f2a45040bc909f22d1079e1f5865a807b0c4426192630b9a1c0c311803d226506ae3b381e709e900f61f581aa805b00b401e41aba31245c4206856e832f063c36941918ab60ada08fd0f5023d02f66ac8d5307c60fac310911f017a0644008870883232dec00b8285047a0e145be40bda4c6005c39c82851f8102762df8b48806b07c40c88035040e02742a69433043a1fa4770807d8f3a240c48088d71e6e032c822403583e2064401a817917b602745f284b7017a50cc3f492371206223c03e409d806a06440f894330fd202749b78197040e06ac1d0419784f205e4254409d83e208740c88795006a0c440cb87e9013a06ae4ce821d03e21e540d59326840f081c4338c94840f1b8c36c8c4c813b0c44a19809d07421da43d092771206240479b820722a60e6c1658a7f192a))) (q (ReplayFast.packedGroup 6 0x2dc2368037246e01f402e89030f5a1b6c322863b168e09a462e4037806e0bbc010846d015e006c05b87950ed618cc91b8903010615a405f805708024dbc470826b1da6010432283f31e3502fe05b80af246e240400d85db1e4e02fc188915102ae4f0421c4037804211b4057854d016e1dac3ce89031212223c041825d006e0c440639045072e4ef43779202818f015c88d811907360e5c9e993bc806f02bc05b879d1206223c12e846d0ed64dbc47040218a9a02dc01080ef17321f64795879d120622fc01b8c3b1db208cc07b403780422e64177806701de006c01b91af24a607e413d85e50e7500de0108b990fb2019c0778633006e45c457f90b72322044a01bc7d9016e1534795879d12023cdc48488cf05de18cc15882330b0e464401b80c70dda04040ec87b48043006c05b876b1e562e6417792371206240445f88d71e6e00840658c3b0db63b641e9826b0526046646c88e08043020c5cc82ef003600842619157085a452c02b82430316180c85d873a804302dc795923712023cdc48488cf1206020c5cc82ef049a04cc00d828f066e176c029826b25fa08cc9b781071e661d6c1a583470a5e06940b08163002e13e42848195037e00843a586ed023215343b588d911c218f43338c7f080631a208cce971d7a3b0c76b8ecf0be607da010c5db076e24a40104107846e0462029c0410529006e86b889d00361f040ea401b80061e5428a80030296267409d801b0f2202dc3ca863317320bbc1338237108a45fc1588063026e0c440a7868f22a61794106839b0536247c08385b107e6014c22e4137803604ec5cc82ef055628d41588063046608dc0a58795026e454c2c283ad1e7e1d84316808526da45da09bcb9902760bbc15582b1146a018c09b8b7a8297006c00187950a2a0ef433890f48277052c05b81d50d4202866168003133a1dcc3738693014204ec1928b4e82771b9c00181f30d1e04ea0f9c6e71daa2dbc865414b8106006c00187951f72145200dc0030f2a006c28a40458296005a00dc0450036069c0eac6330f2a068611d86aa8303019407782e903e5011611d8044824314846164115969a16ac5a7406781de0682022c7950c661aac3e08045016e019c770854d01f630b4290805c80cf1e5402280031dc218cc355854d016e1dac3ce890301f630b43738693022a1a3c03340fb8f5e1eac1394067845e2cea022c01b0c661e5435587d905de1f040778067046e08cc15582b1051a3ccc2c3808b159601143a187390bb612440c0837080cf019c39c81c30d9e19442c3401b80061e5428a823b0f2a18cc35587c1003501763ce8a33120631ac44792bb18b9006e001805d0c661e5435580830a9a3b8405b846d04ce09fc001854d016e3b843ca879d120215a423686330d1e4dbc00d875d069605b40b590e901a6041c31b91570bb603ec05f8f190c8a3b4205fc54d1336076430b857d10ba17e200dc68f046e1e542b4801b062a047405f90db0699006e001824d0f2a006c11b823305de000c090801700c64eaa090c10726020a6c386910f0561006e77087950ad204cc3198337024205b40b581db03aa041c31b93c90036497c494405d84761e5431986ab0f820172149d18902c245c202ec0830c661e5435582ef05322364133823704660a54149805d24c61d0c00b83df18ed017611982670986100421e88af081a017408e8509252a059214cc0030a9a02dc79580830c661e5435582ef04ce08dc119827f05270a5497e8292852b018c07983e700650a4e799852f02321d6c1a581a5002e103428481650e0247f40ea914b032906961ef93010856183a08ccf3302320c5408e80e5034a142208ccf33002e18e41ef9301085647c408c427f80fa1b6c61d42799906317c1ab8c6c847b1534057879d1206242445f87d104f2200411e92d10b4a0f4c1b48b9284f3240c45f89010ed6024c2d28c7f18ca185c8d384b7063e2392049c9090fa2240c45f8c5b0126317a0e6c8cb12460732139c0af014108f65ba809316e107c62a680b7015e2cec3498b38835f000c2a680b7015e1e74481888f049a0bd411e81f1275e0c9c0d7423d98b608f462f4269911e20ec45f876b0c964ea419084db11ed097623686e1169227bc63687ef18bd08d603291af046a06e207ec0fd0d9d03060328875172e45fc8d781b904f609fc6d280c115461182117c7af045e2fea12acc550b3a315a129c1ad156d091647e8589033908f691b8909119e1dcc11cc6170dea199a11ac0c11e3903ae07588a6845f0e3c470419183224922110c76b0dd208b41504077898601dc7cf421f80c60ac202bc42d00f219b43b0805682270534089421d89262152041c01f186e087486b8082805b00b443941f18eee0e72041d377010506be3b48b391886312c62786e10dea2c6c12a86b5244a06bc11685c70b921a92041c0831859064618f819c811b11d491b4083811a301c10e90d701050456373881281070234373821d016e0e84795821d0106045444e83bd07ee1da437388e111960ff411d8c38822b023410e86e7016e20d2046c1f106ee227410e808d022a08ec05b86e7023e0642104c5012446323a0c8c3a10f820642046c21d0dce0454a1980b70ed223f4460808d0442082411d821f0622454c1cd82550f8221ea110c79517b64d848b44209843a08ec10e80b7022a) (q (ReplayFast.packedGroup 6 0x6c01a806b0ec212d433f80ef1f72000c3b58e93139e2c8c019805104663ccc020826b00ba0b5439f86cf0da2105c1368f4b04422e2a019c0031d2601ac1198f33047619fc020826b05aa273c3b58917105603bc001863300720bcc0368033009e03ec152406d81de13ac379406b81de3ee40018f8709f23a1474989cf1646336c29f867f0ed649140f5806d037a084403580a304d500d600d803501de45d42b28cda806b03bc8ba85651f72130c0458003003600d45a58305183900d607791750aca130c0018b4b01660ed430b80f68033006401a80bd803602860898ace806b006400d80df01de0a8c03080350466312201ac061006a010e1198f32806b3ee411d81131646000c74980ef09f2010c1e980a1003a00d4491844b0b3a31ea030c0ef00820f9c0304043818a08cc7dc823b01de04e41518b7b017a1d6c27c804d01da3c540bf84271eaa116422881df00863bba05ec0bd0ecd031606281138aca02e2083c5db0c662c8c3558ed701f708b45ad40df80320336077917107ce0a8c5bd80cd04660132066c11d082902865a38ba1166a028205ec62f020d00763b5803d24462e8200cc0ef1f72000c00d8019003a2aec2b28a4d1d0a4a343de83d3096a08940b880bd06ce1dac48892231f662bf40ec8582817b176c5af87c90c2e1dec0bb831f06423c8c2c68e44803b03bc8ba8565159d0066077800300361dac05e853f09f645d41e980190f7a3a4c4e780cc80333ee407791750bb613ec1e984f5098a131c3b084b5033613540998003049a006c3198337018a4a341f882250422006401781ff16ae014400e80c701f60d944cd88470fe6037c0008e45053a392a07dc3950149031e2ed876b16be1f2411692c50c2e3c8c3bd88bd11ca16341908e44818b3ee42ed80031646031c5a540bd8006006c06287bd017a273c5a5876b00061ef47498917118608b48d380f7847633a205ec7bd00063a4c077876b22e20f4c05e80cda44600f411d8ba0818b03bc7dc80030c6603142ed80cd0aca293474290b723221d847998225042200bc0ff8b5700a200744948e54819b3ee400180c50bb63a4c59189cf174a22cc0638ba7172a3edc5b440c78c6608b40d08ed6818b03bc8ba91710aca0f4c05e803d169502f664280b38b4e3142052c22d007a15fc0294023838e06dc01140a18df60e32029c76b0489006e86b801a807b1ba40fd4035917e098499d92c480374c9c86b889d003600f405080b70ed6014c40e80350f9a08ec09887c10d2e245c46181ec806b014c01e80a108da006c05b899d017a00d2029c03d0036014c05e80a480a7048c2ae823b0052014a052c03d0142267405240af9c7a0952052c01b016e48dc48188bf047607b2050c0a121ea08fc05940a19f72020a01ec0a1003618cc06280af007a1f0439b403d807a028406287731f8e3b84001801b016e1e7448180c7019a04c419980b70f3a240c45f801b15562bb49258c5d07a6497c7cf80a51fae3f12063ca610faa48144d440af8ee63f1c184801b016e02bc3ce8903111e031c3748aab15622ab434a91a4818f02dc00d80c708da033655382270d32432a063c0030faa06a482240c58e1e028644e80a1003602dc770823b0a9a1e7448188bf017a07b2050c89d018a1f0400d80bd0141031644e801b0d2e00f405080bf8ac602e6119852c81433cac05b823b0a9a1e74481883b117e006c050881d0172192405f91a70eaa034c1968b44817302dc00d80a1103a02e41168b41167a057c4e040b9936a2ab40af8ab08143227405087c1003602dc11d80b8817f469c327880b18fe0f4c86591710b3a31d205cc0b9017b1ba455340b99e5615343ce8903117e07b2050c0a11139029e31985268143006c01e8b99000b03bc2b1820106760d0c759852d09f61d8402181dd037a001405c82850da900f6050803d014e02dc00d850f1dc200d2053c03d02423b8405b801b0a1e48dc48188bf111e193c3238753022a08b419484e5155502867e38082807b00f400d80850105024e3c18b46810b080407787a9068500f638780bd0a9a3cac00d80b7010603bc1b3850f0f3a02141e991710079021648188bf25a210843278c4b0b4e2c1c1168b8e80bb09ac11b82fb1eda4ca202bc5211949006e86b801a806f11dc02b401b80364c9a010c0a702d5006e44e823b113a006c3e0801b0042048c2ae8029006e014e1008213153e17540ef40378036008408f855d037608dc3e681310f2202dc3b58c3d26ee1b8448b8391018a30ec140814f16f9008600d87c1003600842a680b70c661b7401b4021913a020c2a680b7004200de77092371212233c61e823918710086029801b0ac606b411987408037227400d8b99034e008400d8fb9173202dc050401b913a00840918791003602dc041803717320bbc02e8311029e0d3411b85e507363eb43a5405d816e006c0108083006e2e6417781230f1a08dc13582ab008208cc51a805d0dda053436480850126454c16080cd106207a2049c3410b09021686d81db02c6175a02ec1c3260226cc00b84cd00af0eb479f8085095900de01090f51339008644e803700ae0bbc8bf8021015e006c05b87950c6615a41f681211e35015e01b8021015e153405b879d120624243e8805700ca09e4370823d012606d48b940578a9a02dc07d81af03e100de01080af0a9a) (ReplayFast.packedGroup 6 0x2d64662802900d21adc18083050642306c344919a807b000c021823b00b600f46484069896e1e041d5403d8c2e1dec5ac8cc5096e150401e4033a7c600cc057401580d201b437080030c6617d4050803f0a7e1b2c00a40a18dc217d43658f8a81131a0466a406d8b4a30d2034c69700d100f695d8893112a230c01e40698052016e2d28cd880af048c119855f273e015c02d87650b0a099410f405b8246015c75b9257230e03f202bc62d0901010e0028c2e807b1dac325831f0eb100ce2d8926c80470674194835480330014001801904ae08ec02b8033004600e65a783251e4500ce02b86810dc21dac76a8883122e1f4401181591935008e1eb8c2c8033008c00c80030d7200cc11d8c3d26ee00d461c85f7117a3cdc61a84dd186100d62af939f04ca099c15892350366449a019c0230c660014001876b04763b54019855f007e00d47c6891711fa17d446188910c8e1d4c65a84e706522d5201ac76b2446339a019c633005200cc7c5803f0a7e0052019c0030ed618cc48b88fd0bea230c4488033007e14fc65a939b16a900ce3b588fd1122245c46185f50c8e1d4c0198cb509ce0ca401e40338c8e1d4c2708cb48053000c3b58633122e23f4461889119ce4b4401f853f0051008e2558633000a0fb400d8663092e08ec35580391e2d006600d8005004618cc0198003047600d401f801900ae185c1b3819d003b0074553403f8cfe4e7c01c40358d221afc01a8f22803b08b459b40198c6600cc001836700324e7c67d801c8033000c33f8018807b2b9c5c74023800a008a01ac683045a075c4028ae0804708ec319801b0066000c090853f0ed60d9c0118ed5002a245c47e88c311221b2c340802999724e6c5ac402386ce00663b58ed524462b2401e8b54802b1dac48b88c30152193430b8cb4800b00643e08019017e006c00c800504761efc01f856300061dac31986dd0072500401a80f301ca00542068f3309e60f4c6c28023046e158c27980e30d8e063418885cf124202241a58028802b005406f40238362008a01ac5630ed6494427d81b107a6008e9118ce8800b006405f801b003208ec3df8023000a000c749863300b6158c01c86ab0086130c07183790d8e00d40c685cf04d608dc0e44043836201b201ac0f30ac6038c8c486c706220fc42e789210696098c1ba816c8047158c05c92510f7e158c27d83d3000a000c749863300b606c411d801d80720072002c0050109006602180690f7a028411d8023006a43d407280f30032000c00d80b316464e1ca00876b019102ce00182c10166033429883df1c3642ec63b40b3846622ba034c0bb004500d687a853501be13140d240238476028402180190036008c01a90f50006006c3de940101b23c7c3b589111e6e0bbc07980b300d214c45918ce9165a33b2034c60300d20ac2059c0d9017a03b408440358f7a037c07280f321ea131400a8035062204d40ab4035818600d2011c01b0032010c050823b004603cc31980f5062203142b2878b016609f413a8f33124213ca062c715018903d600d80190086028411d802301be03b600a802c80470394079853501be43d40118311223611fc35d4023898a0054001936f0186008c07685651b4619fc27983d31b0a1b3c37686b90ed6245c91188c303b2191c3a786b481db00fc05e40df84661032066c579002d03266498c970db6054a050c0a1018f1ef40274035806a02f63b58cc7140a334417c8c1c8143028405dc1130f8502860218019003618cc25580bd014202ec38a80c70aca45d456185db098a13ec1f882b9008200bc0b5816f05621bfc1b640c78e2a18cc062c4ab00721aac16984971e4902ee31987c30aca45d45618761098a13ec33d83f10e0201040b740438036010c3de8c3e80d7452c965807522ae180c0f0935a8087010c00d8019047643d4001881d00d6044c3b58633270e016c01c89111e6e041c5868b1f15ee137458c406b822608ec062863300b601ac11d80c501e60b0405d84c3018e1d6c119840d07be4862063c1550c6608ec3558039018a03cc16080e50986000c31c871505a603ec76d40c5a2ea15943e140bd8f86028e2b2928c808718cc00d80330032000c40e804f0aca1ef43c58da3251a19fc05180f30166008c05e804309e502f63b5863307a642dc1f8850112420f141888141168e488c0528b148047199401140b38986038c8c491cf27d9028e2b2928d21ea368c33f87bd0c66006c0198003103a1dac8ba8ac309f612d43b084c507a60fc4020816f0e0210d415f80a30a023e2c9118b47045a2c52051c0c70ef101b60368ce8814308cc260855b03c606ec144406d8ed6245c4618b21234d01ae87a86330d5600e407280f3000620741198237003a0f4c8c4816104d60bec301912b0cbe105c64b80c919d100763b5801d24462c62033ce6d1d99018626188a08033006403081130301018600c806701de3ee4319804f0aca2934742928d0f7a1e2c8ba8149216e2b2c3b084c51e6612ac2ed80f5029e10ec02f871505620abc248907a809f006c61f40358dce314200cc6330036006401986e9014100ce3cf87bd0a2d006601980190cfe368c00d80031d26018405e80cd006a08ec66d804301de13e41e9876b0b3a245c4618b4b045a193430b8ce8806b19fc6d18cd08067006433f8da300362aec00c867f1b46)))) (q (q (ReplayFast.packedGroup 6 0x13cc2e583c10cde441a03dc5650f7a1e2c3d286ad158613ec11f8f33005e00ac15882af015a05ba033c68d0ef61bd40fa88ef0e66093c7914023949e0c945318a6714de29ac8d084dc801b435c011800d0f7a001461a8a5d0d2e01dc71d806680ef1a3461e4067987a2a9c16b83670ed6366c58e82a1033a23b413686150e66358461d400d80d21e2c00286330aca1e943de86ad00ee01a4319878b0aca1e9400287bd0d5a01b4011800d0bb60bdc5338c831562319463882d70b823aea006c0690c661e2c2b287a5000a1ef4356806d0bb60bdc01180670b3a01ec2f48ebb001a0854544407b8b3a176c17b8eb91da216345f88d4280cf01a4319878b0aca1e9400287bd0d5a01b4011807b0bb60bdc33f86330e6e02247a1800d801a09dc0ae80668113203c52780a5147d01ee2ed89291da101de260831309ed01b62b2850d098646248ba8f8706264fb434592bc80d3435c02b8061800a297202fca6716820d6c4b94059925e0d6c4e040578e3e2cda01fc63302f9008e00280a6801b3aec12d8de2800b00fc3e0801b00060014006803f0f7a500474980571816008c64b831105de1f64642823b1926016430c86fb165a248c46b8bd704da0e2c92981710312399420c8c7a80b316c42da84a118f5008e18882ef055a446c8a8828100b20e94011812e80af0e3c5a5403f987a081c006823b064a3c8c61c4023830a429402f815a803b0204213849f0a31003600e8023001a00fc02b87bd049a1dac35b8c3d00f621ec61c8c3b11c21dec05081510d6a487c14b88ed0576074c826873280af1efc3de80050ed64a3429f855912d21adc61e8c2f18761bc488e8417186a246445c80570d6a17ec3a8814506a9015e2d885b521f230ca01fc01d001a08ec3df803f00da30ba01fc7ab0f7e1ef400280030c6615642608d5d007e036c24683d3006601a41f892d1077e22f492e8f370b624f8c64185a7189d00ce1198032808b02a44b6400d803a1efc011801d001a1ef43b5823b17721adc494887b02850096470889918da163463c877d0976356c9e1400d803a00343de80050ad64a3403b8c2e801b007411d84d5015e15cc3de8023001a30d43b580450dc201ec61d82090de2366c012911d07b64892022c76b18da32443be85b90d6e325437d86b4801b0034261878b046618cc9469189091a00c41ef8253058218c42e6400d8c66000c00287bd0466011402684c30f4608ec38a803100f630ec378800d1d0e082c09f8c1f1eea37ba026cd8b04a2018201cc6f10806248c45f8b911db20f4c01c40458986320c2d385a9189e27bc0198c1f007209041ef804d16f6061c1c4841503ca018201cd1710986307c0738044804700743de80390f7e0014001876b015e08ec0448c2f187a1b8461c86170d021bd402b8c2d186a2cdc2d2854f004617d491284b907a6124c7cf8c32815f00144b440a98b4a25ca044c559098206ec27985bd091a13b485283af077e03f492e4039803a1efc01c801d0f7a08ec03bcc3d008630d201cc01d0f7e007411d87bd0ed630bc03b8c39177230f461a8039186101de002801d04761ef43c5876b0c66016c0188c39185a1b9c61e8c3500d7365c6184031806230b2034cc7f0b4e312a02dc4c300d6452c8ab87630c06362c7b8834d00ee3eea02bc76b0b5605ea027c313006500e63708d96806b32142d4859d08aa0d6463d4033835a2adc1f380f909f5007600180050a29005600a8c60800b00143df804e8033163c2014005818e001200ac5a51909001600a800507a60064001836726ee35ec964847d108a12c2002c01507a6006400280030c6608ec02780330abe00fc01a8c2f003a015c995805b00d211ac9648493007101a6370876b122e19dc61d405b8dc21dac66a8ce50b4a070200ec06d0dc21dac48b88c3187200748f640398dea1dec37083fb05220af201ac04f0066157c319823b007e13f400c843f00061dac02d8ce719b22d6430b85a50ef600e402b86b719d621ec48b8035223a233c25c83f880732b3434b81d0806708ec00a83d3003200140018039187a1b8401980430112335465e8b530c2e12dc3c086f5006a167c2358cc900ca35ec964925f082e124c42b8cd6808730e40218c308067315c1e9843f00d2316c6568033169d028637a922480d332d4656846d0b724b2424983fa80b7001462f4039847630f4001803900b633545a98ac5045a3c8a02dc6e10ed6169448b88c3187247b472e80438b4a00f201cc005047632c461e8003007100f6370876b1b2d00e662d8c53169e2afc11691ed1b0622f201ac617032100ce34086170f021b840ce802504460c7c28284bd033100a625b91310c19005600c80030f860054014931b06ce015c0198c390bee22f479b88d5006a032a019c003006a4ef2014c0150f5e00140018c3d047600a461c86170d0217dc46288bf112a00cc63281cd257500ce2fb88c5112a000c72c87af257613a41938b50805300e462d4015800a1f0c00c8633008608ec00a80290abe00fc02b803d006614042fa8ce48067169402d85f7117a3cdc019405b8fee366403282c50926461201ec55f0c6600fc01e850119d500f601a87ec8053010c11d8029186a1b843b585a50bea246444a803d096e330201ec5a509c21504660402999b2000c00280430476016c00a8633007a00fc29f8c910c2e) (q (ReplayFast.packedGroup 6 0x207440b405f8ac6142a02ec0ef07ca027a02dc44f02461ac496a83e9047e19c429c4021a77e008202cc12304e1015e3df85c280a726f42e089ba809f09640dd804e80a34cc408881b8809f13dc091855d039e04f402080170a720efc32c404d846613dc2ae804d246a449c10081ce809b01047a7801680971884216807501fa021c9b28233050d01161418008807f002401cc7bf0a2900de3df8c8c8033188404b4009803200242e14019986a00dc01480190072113c6ac80b70012015428a8aa71872072c3ba899d08da4d4c03e4039806e002401480190ee61c8405b876900aa3cac2278aa7186230e44ee92370b7249942d48903096622d43828707058e00e200cc019007e1694004823b0a2a43d4617403f806e02dc11d8c3d06ce2a9c61c86e5007d00660148037016e1da461e8f2b06ce2a9c91b86e5120623842d28019185d00fe3b483a111c2080a01cc1c51d8d00de0048c3e80631a9c51781470e2500b6534835d168500ae0028c8c804b48dc48188d710a2009200cc0090032007a012cbe90de216c40c140198a1611242b7400f95d6202a004cc3500121ef461e400980121e2c014800f0b4a0094617400f803200a434e8367001e11bc52e8aa718721b9434386f50055003e01480090d3a43d46188367154e2cdc61c86e5001d00ae9098bec804b159401288d926ba40a2012c4c3231212341f18b7b0355006661a800900521aa46d1869d0b8a1ef400c85a5105e11b46568abf196a447c26e8cb700a2248c2518c0e80331ef461e800900521aa46d1846f06ce1e2c3d2853f0d3a17143de8c390dea01ac3ed86e50e7a2b0455f83d30031003e3b78d9680130024393400d8e32091a004c7bd00121e2c01486a90d3a0034007844500a2002c32a91330cb616dc1d8802b00b9002e0058013024a133401b89b2801f1ef40048029001a1e2c35488c6801b1e2c35487a5001a091c1f583e5020a003c02e400980521a7461a87270052082c354939f004a156432a81030c42002401c804b00890026014802d0f160c443548a2f004a19543108761203e05c46a880b1273e156423681030a7e2074105800908de1074021891711c2063c46d89231a1616dc4f581ef0d89002631086230ec200fc004818f2266196c2db802b068a38cc0b385fe8013064c9e0800b0bfe491424985b10a7a103c7cc8081008e1464004402580521aa49cf80250ad61aa400686210552267a012c0290d524e7c2b5802d062200a4354939f0a7e20743c5800d0ec2188480f8025031e079c899402d80521aa49cf820b005a1564081803100720114222804b950e1072022ce3f090a1c543c28e410df64c32018c0290d524e7c016855908da20743c5803108de23844918045082649ac2d88445083a2cb44f581ef12ed0116354939f0ab214fc222841d008724644708895124603a459685b5021a07bc4f2403180521aa49cf802d0ab211b429f881d04161e2c018841324d616c42fd88b9123200fe6dd8485007d00c601486a9273e00b42ac853f103a082c3c58445007e00c432a403f8e2a1db40398dbc806311b42ff92450b62033c081848b0b6e106a016c0290d524e7c40e802d006215aa01cc93f0dca035a018c6a91c5e00343108031133e0f9402585dc805b1aa49cf856b0d524e7c29f800d0c4200c4012c8d90bb61c54016841d22b600943b780931b8d00968a7877d22b61ad4378802512f500b62ed820b005a1dbc4cd8db8805b4914016858c80631d84026812d16150036354939f001a194a016c2ff055230b2014c005186d006e2d489e8801b1e2c1f584eb07c62fd2004ce3302cd001600d8c3f0f7e435c3de802900120034002802d0062315c2d5846d188e019464180c116a61a341148039190100c60028a74805b00fc3c580050c6615943d2802d007e002400680050c6600c446c403f8052001402f4039843a4612014c7bd001216946178005001a002401485a90c662774018c0ef00f500b603686ac805300242d285a90b3a169c0028029006200b40218045007200fc6174045967e0d6c4b8404394ca297c530803f8986013a01cc7c706b625aa018c0090b4a00140188a6116760d6c0224031800a114c01480090b3a169c3c58559006201dc38f8b3d167e130c1898b390c66016c01c8b468063001400485a9005a16742d3800d0f1618cc53284c30116297c02d812680531e2c0028633005200242d285a9000a00b4018805714c100c63c58633000a00240068559177200c4261804d00b601bc9f68126805b016452e4009a1ae0022014c6ad0f49008e370806680131ef461e800d00d200240308029166e18cc002878b0abe1e94356867f024608a40168b6f0622008c8a9867118760e6c29d83910de216c449387ba805b1b843c587a50cfe3e340298d9b07ae037461d8c2d01822772014c02d185d008e313866f22410026016800d004630d40308077185e30f472c8c310dc21e2c25b877d0b722cdc11486bd04de277461d862700120c44140807922a24fb45369233030a134a004c76b0dc22cdc2dc877d16de2fdc7c593c30052247430686b520460e7c1ec83d50136186c24a80d50df20022011c005005a008c61e86e100ce30e2011ca7514c229ec01f86e10046010a016c78b001a01a42b28633000a01ec3de87a50d5a1434077823f01e63ccc9f6852d005a) (ReplayFast.packedGroup 6 0xf8c206400d80021c9a004c61f126a2dec1a440058ec24a04799400180021ef4002805500510016002800700020bbc00480291d96176419186a7003e0ac431183b7006231cc006400580021ef4008805500090046003800105de00240028ecb0bb20c8c35382b10c46189471b8063076e31cc00b800d8e964e842478172800b0034000c00900021efc00280290a2a15740918201090e004432a40058002002400280291d9600649934005801200040028ecb002a00662ae8233009d005601c8000800b0014000c00900520054000400f9372003a00ac5c50f85003e038824918c1002e49a811a8003001c004802900161f0c76587910d524fcc2228a2f0caa44043d283d30ec21854311853f0ab204141f7828b005e0bb4157867304da00040de8f631a45000661a820b0e2a12ac9bb800f08be126407087a101ba000400a8e390256395a00ac44d0a3a313a007c46f286a003c2ff8015123a10743cb8042802b457c1b985fe801f50d428e80d70492317a005c7c3000e002401488451d961e4435493f3088a003c3d285b71c9a0f4c1f4853f024a002c4d98047074a154410790fb046a040c719819f12f64ddc00a86d912f100564ab88fd1122045c4b6401184ce449a007c4c10ab216f494681bb091a43d401980fe801300243e0800f016e001c00482ef0f7a0cdc01485d906461a9c9548d590562007c422917f0eb609ac51a83b700620f9477085692152053c3a580b5199a3bcc106935b1d023ab47908098801f00243e0800700120bbc3de800f0bb20c8c9548d5905621d843b186230c4a28d40178017199a2c2c1c080d118de004400a840d006900460078009000e1764312832305de0ac40178623002e35649548a35199a2c2c1c087bd074a004402a817880230c8c1e985d90ec20bbc15886a71d960f9422d88a10e961bb4008400f801200363de802a8013007400380090052003400c801f0892003c62f85ad0aea006c4f7401d8012001c0148ecb0032153405b801f08923b84007879d12121f4400e8c3880370804032801b01d60b44012401d8f5602dc61786f50b5a1ccc16a917f13b9003e00380291d96002400c801f0892003c770854d003e02dc00e8c6b18da1b64171918100f9007661e80b7246e240c447801f0ed2007462d92bb275e12dc1e986590c2a23dc1908b44803b02dc91b89090fa2240c4478c2f25760f4c0878c3a801f002400380290032007c224800d1dc23b2c2a680b7046618846a9893507a60f8400b879d0036240c484822b111e233c098800f18da3b842a680b7001e31a437a86670ea61384629401b8402024200cc283001900464f387930092248c7d28cba801b1f0c00380291d9600243c586a927e6111451786551b4644043d2878d046e1c543b086150c4614fc00685eb09562a74020802f0ce60abc0a7826d1fa2006c04a808b252a05940858ed50e2a0f4c00893bd18da1df462f84b725760eac5bb888d0f42126444b8321063e144c72486611c8d00461e98c311daa12ac38a877d185e12dc95d83ab1126236c1ff8b4706420c7c18e82491c921c94721400d8c4618543b083d30b6e0fa408e8b0b073614fc003800d002235a46b78d7316fe34c42d2877b0df61edc491888f09c213a4170889b01a6288c8b7812880231df465c8011111a3cdc82085370f6d004625b853f257613943f680d30022049a006cc3107361df40068923111e00643d3801d096e139447b80d3064214242388b7303124dca00eccb108da2fcc045812680330034491888f001f4aec617400d8efa41049d991931b3100160028036801300e43e18007005200243c586a927e6003c119865522021e9411b86230ec204142b586c3001a0fac5858d1904960eb2004c0190012001c00f820b095600742b7851b092e00ec755401d89563b2c3c586a927e6111411986550f4a1c5471b86230ad60bb41f5910d002e19cc1c381970aa2006e2ed82b88033002428a800f8f161aa49f987a507ca15aa004c00518fa319c42f801b001200146338c7d0b72322c2fd88b11e6e137457240098a92261a003c005001201143ca803f000e1574091800f005a096400f805b0a1606ec02c865900aa0082007c0090f820024003803f0466048c2ae823b0f9a003c00c8201224e05a41098041004e02ac10b8a9f03fa014492b4019801e020c022400f8012001c01f823b0aba06ec01482590099001e022889d00121f040148045003e00a411d8019000e003c02587da801f001c0228009007e00a400c801d1dc202dc91b8903111e30bc3d587db138e1292003c045001200fc0148019003a3b8405b9237047630bc00385750096003c5a3890311ae02dc9dc839b254a30f45958b4504322a3a007c045005208ec01f8019001200746178ee1000e15d402580b7246e240479b8c3d001e4f8c57585b109260e246e58879004b08cc00b400f816e2ad464793c7004a0e6c9528c04800f02dc91b89011e6e240c46b854d000e012c8228a8507ea1ecc4054007816e48dc4808f371206235c447854d208a0fd43f1800f011e202c1888d0b09260f4c9e98a8508ca2f8422e839b0856001a00ec05d010900660228083005200fc02280b7001208ec02f8c2f1dc2018461e87ab246e240c45286e50fb6188400e8019057e2abc20b84b9011a160402985c10409018677092371206))) (q (ReplayFast.packedGroup 4 0x1c0008bab06a225a43df8c35069e29743bf83030ede1714618800d1872137449186550c2a1d6c47b87a5096e0022006cb3700022eac1a78ecb14b9002e0008bab06a630fa003c67f166e1dbc0008bab06a20c0c1a7896914ba1aa43518c3718721b8430b800b001a22f42fb91ed000e0c94488400d8dea1dfc464810080171bd43bf88fa800f136400380098aca30ba003c4b507a613642798c2e800700045d58c3d000e000c52e800106f630fc61b802318721efc61a86e10ed6179c000800306f630fc3c3877f14ba08c47c78335247a0cbc4ec863f17ee1ca40788765170e11b41b19023186216c42048532800f0004001837b187e1a740d140058aca3a143ae87a48003435c00080570052001496a80070052001434d87c2800f00a434e80058052001418b87bd000d001600080050f7a170a002c005047e001e003800100fd001601480110f1e000400b8001000a00342af800902ea00542ad853f00521ac437183d3003e500400740098052004430f893500020014006855f002a151400580090026132c20493cf07a222bc20b842b0032499c8b4400b8c3e002a00ccef118f50016000802900221e3c0028017a706170a002c0050052004434e8568800b00a4002800c802b027464c4011800e00042544005800a1f0c2b28ac309e6) (q (ReplayFast.packedGroup 2 0x2c0038bab06a225a43df8c35001230dc14f8c31001a4ddc5b78367064a0c9c0028f23185e30e48d686ed0de2097a006c6e1001600045d5835112d21efc61a834f14ba1dfc3b785b9001a30bc2d28541096e1ad48118e5306c21af437b86f914a100363df8c35000a028c4ee8c390b5200f2004cb370016) (ReplayFast.packedGroup 0 0x30002086c61f40038f7a000461e8003166e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40948 : (runProg 6 (evenMask 217) (s40948,get4 s40948 0) p40948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h83 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u19 := (R u83 Z917 83)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40948 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,(R (R Z4998 u36 36) u100 100),Z797,Z797⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5514 u32 32) u96 96),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2485,Z6894,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z322 71),Z3689,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,Z5144,Z1058,Z1058⟩,⟨(R u71 Z2012 71),(R (R Z5634 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2667,Z7288,Z2667,Z2667⟩⟩,⟨⟨Z488,Z3858,Z488,Z488⟩,⟨Z1235,Z5289,Z1235,Z1235⟩,⟨Z2196,Z5722,Z2196,Z2196⟩,⟨(R u63 Z2839 63),Z7779,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z628,(R (R Z4839 u36 36) u100 100),Z628,Z628⟩,⟨Z1487,Z5388,Z1487,Z1487⟩,⟨(R Z2316 u61 61),Z5825,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z869,Z5025,Z869,Z869⟩,⟨(R Z1897 u5 5),Z5544,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2538 121),Z6987,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3732,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1098,Z5214,Z1098,Z1098⟩,⟨Z2059,(R (R Z5656 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2699,Z7459,Z2699,Z2699⟩⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,⟨(R u28 Z1291 28),(R (R Z5314 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2223,Z5744,Z2223,Z2223⟩,⟨Z2878,Z7844,Z2878,Z2878⟩⟩,⟨⟨Z658,Z4891,Z658,Z658⟩,⟨(R Z1574 u32 32),Z5410,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2356 62),Z5848,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u128 Z3103 128)⟩⟩,⟨⟨⟨Z181,Z3574,Z181,Z181⟩,⟨(R u83 Z961 83),Z5062,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z1925,(R (R Z5598 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2573,Z7081,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z5249 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R (R Z5675 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2743 u61 61),(R Z7536 u82 82),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z555,Z4769,Z555,Z555⟩,⟨(R u83 Z1378 83),(R (R Z5345 u32 32) u96 96),(R u83 Z1378 83),(R u83 Z1378 83)⟩,⟨Z2243,Z5769,Z2243,Z2243⟩,Z2914⟩,⟨⟨(R u7 Z707 7),(R (R Z4939 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z5443 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2413 63),Z6585,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨Z291,Z3632,Z291,Z291⟩,⟨(R u28 Z990 28),(R (R Z5117 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5615 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2619,Z7179,Z2619,Z2619⟩⟩,⟨⟨Z467,Z3818,Z467,Z467⟩,⟨(R Z1206 u32 32),Z5270,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2157,(R (R Z5695 u36 36) u100 100),Z2157,Z2157⟩,⟨(R u62 Z2783 62),Z7656,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z587,Z4811,Z587,Z587⟩,⟨(R u28 Z1414 28),Z5366,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2280,Z5793,Z2280,Z2280⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z746 71),(R (R Z4981 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z5467,Z1744,Z1744⟩,⟨(R Z2451 u127 127),Z6791,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3451,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z806,Z5004,Z806,Z806⟩,⟨Z1805,(R (R Z5518 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2489,Z6898,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3694,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1072 u69 69),Z5169,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2019 71),(R (R Z5639 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2675,Z7298,Z2675,Z2675⟩⟩,⟨⟨Z492,Z3862,Z492,Z492⟩,⟨(R u121 Z1265 121),Z5294,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,Z5728,Z2206,Z2206⟩,⟨Z2848,Z7788,Z2848,Z2848⟩⟩,⟨⟨Z635,(R (R Z4844 u36 36) u100 100),Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),Z5394,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z5830,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,Z5034,Z879,Z879⟩,⟨Z1902,Z5568,Z1902,Z1902⟩,⟨(R u121 Z2547 121),Z7006,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3738,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5236 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2076,(R (R Z5660 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2707,Z7465,Z2707,Z2707⟩⟩,⟨⟨(R Z540 u67 67),Z3885,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u28 Z1302 28),Z5325,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2230,Z5750,Z2230,Z2230⟩,⟨Z2885,Z7850,Z2885,Z2885⟩⟩,⟨⟨Z675,(R (R Z4908 u32 32) u96 96),Z675,Z675⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5419 u36 36) u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2364 62),Z5857,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3583,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u83 (R Z968 u67 67) 83),Z5067,(R u83 (R Z968 u67 67) 83),(R u83 (R Z968 u67 67) 83)⟩,⟨Z1936,(R (R Z5602 u32 32) u96 96),Z1936,Z1936⟩,⟨Z2582,(R Z7094 u82 82),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z427 65),Z3784,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R (R Z5253 u36 36) u100 100),(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨(R u121 Z2121 121),(R (R Z5680 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2758,(R Z7553 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u28 Z562 28),Z4774,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1386,(R (R Z5349 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2249,Z5774,Z2249,Z2249⟩,(R u128 Z2924 128)⟩,⟨⟨(R u7 Z716 7),Z4944,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5447 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2420 63),Z6713,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3319⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3644,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1015,(R (R Z5121 u32 32) u96 96),Z1015,Z1015⟩,⟨(R u7 Z1981 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2637 u19 19),Z7200,(R Z2637 u19 19),(R Z2637 u19 19)⟩⟩,⟨⟨Z476,Z3825,Z476,Z476⟩,⟨Z1212,Z5274,Z1212,Z1212⟩,⟨Z2162,(R (R Z5700 u36 36) u100 100),Z2162,Z2162⟩,⟨(R u62 Z2790 62),Z7684,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z595 u92 92),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u28 Z1420 28) u32 32),Z5371,(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R Z2289 u100 100),Z5799,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z754,(R (R Z4985 u32 32) u96 96),Z754,Z754⟩,⟨Z1757,Z5483,Z1757,Z1757⟩,⟨Z2455,Z6855,Z2455,Z2455⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z810 u96 96),Z5009,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5523 u36 36) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u128 Z2499 128),Z6905,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u7 Z337 7),Z3710,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,Z5197,Z1077,Z1077⟩,⟨Z2024,(R (R Z5644 u32 32) u96 96),Z2024,Z2024⟩,⟨Z2684,Z7396,Z2684,Z2684⟩⟩,⟨⟨(R Z514 u3 3),Z3873,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u121 Z1274 121),Z5300,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z5733,Z2212,Z2212⟩,⟨Z2863,Z7795,Z2863,Z2863⟩⟩,⟨⟨(R Z646 u69 69),Z4855,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1509 62),Z5399,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z5838,Z2339,Z2339⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z887,Z5039,Z887,Z887⟩,⟨Z1911,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z1911,Z1911⟩,⟨Z2556,Z7034,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z370 71),Z3758,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5240 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R Z2081 u100 100),(R (R Z5665 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2718 u100 100),Z7488,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4739 u36 36) u100 100),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5333,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2235,Z5758,Z2235,Z2235⟩,(R Z2899 u64 64)⟩,⟨⟨Z683,Z4917,Z683,Z683⟩,⟨(R Z1605 u127 127),(R (R Z5434 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨Z265,Z3591,Z265,Z265⟩,⟨Z982,Z5080,Z982,Z982⟩,⟨Z1948,(R (R Z5606 u32 32) u96 96),Z1948,Z1948⟩,⟨Z2589,Z7158,Z2589,Z2589⟩⟩,⟨⟨Z436,Z3795,Z436,Z436⟩,⟨(R u83 (R u71 Z1174 71) 83),Z5258,(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨(R u121 Z2128 121),(R (R Z5685 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7561 u82 82),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4782,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1397 28),(R (R Z5354 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2258,Z5779,Z2258,Z2258⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z723 7),(R (R Z4954 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5451 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2431,Z6749,Z2431,Z2431⟩,Z3335⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3651,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R (R Z5125 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R (R Z5625 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u83 Z2649 83),Z7227,(R u83 Z2649 83),(R u83 Z2649 83)⟩⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,⟨Z1224,Z5279,Z1224,Z1224⟩,⟨Z2177,Z5709,Z2177,Z2177⟩,⟨(R u63 Z2827 63),Z7727,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z599,(R (R Z4830 u32 32) u96 96),Z599,Z599⟩,⟨Z1459,Z5377,Z1459,Z1459⟩,⟨(R Z2294 u100 100),Z5809,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3018⟩,⟨⟨Z776,(R (R Z4989 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1761 u100 100),Z5499,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2461,Z6884,Z2461,Z2461⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3475,Z35,Z35⟩,⟨(R u83 (R u65 Z851 65) 83),Z5016,(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨Z1879,(R (R Z5528 u36 36) u100 100),Z1879,Z1879⟩,⟨(R u57 Z2512 57),(R Z6957 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3718,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5206,Z1082,Z1082⟩,⟨(R Z2052 u36 36),(R (R Z5650 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2692 u36 36),Z7435,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R Z519 u3 3),Z3877,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5739,Z2219,Z2219⟩,⟨Z2874,Z7812,Z2874,Z2874⟩⟩,⟨⟨(R Z651 u69 69),Z4868,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u62 Z1520 62),Z5405,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5843,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3551,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u83 Z950 83),Z5047,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R Z1921 u69 69),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2564,Z7077,Z2564,Z2564⟩⟩,⟨⟨(R u1 Z392 1),Z3762,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R (R Z5244 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5669 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2735,(R Z7518 u82 82),Z2735,Z2735⟩⟩,⟨⟨Z551,(R (R Z4755 u32 32) u96 96),Z551,Z551⟩,⟨(R u28 Z1344 28),(R (R Z5341 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2239,Z5764,Z2239,Z2239⟩,(R u128 Z2909 128)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4927,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5438 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2407 63),Z6337,(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z287,Z3610,Z287,Z287⟩,⟨Z986,Z5111,Z986,Z986⟩,⟨Z1957,(R (R Z5611 u32 32) u96 96),Z1957,Z1957⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7167,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z453,Z3805,Z453,Z453⟩,⟨Z1198,Z5262,Z1198,Z1198⟩,⟨Z2141,(R (R Z5690 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u62 Z2774 62),(R Z7565 u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z579,Z4791,Z579,Z579⟩,⟨(R u28 Z1404 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2271,Z5786,Z2271,Z2271⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z739 71),Z4972,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,Z5460,Z1732,Z1732⟩,⟨Z2440,Z6762,Z2440,Z2440⟩,Z3353⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3670,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R (R Z5133 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R (R Z5629 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u83 Z2658 83),Z7262,(R u83 Z2658 83),(R u83 Z2658 83)⟩⟩,⟨⟨Z484,Z3837,Z484,Z484⟩,⟨Z1231,Z5285,Z1231,Z1231⟩,⟨(R (R Z2187 u110 110) u122 122),Z5714,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u63 Z2834 63),Z7772,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4834 u32 32) u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1472 u61 61),Z5382,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2299,Z5818,Z2299,Z2299⟩,(R u57 Z3022 57)⟩,⟨⟨Z785,(R (R Z4994 u36 36) u100 100),Z785,Z785⟩,⟨Z1779,(R (R Z5510 u32 32) u96 96),Z1779,Z1779⟩,⟨(R Z2475 u64 64),Z6889,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z4999 u36 36) u100 100),Z799,Z799⟩,⟨(R Z1791 u3 3),(R (R Z5515 u32 32) u96 96),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u128 Z2486 128),Z6895,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3690,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z5150,Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R (R Z5635 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2668,Z7290,Z2668,Z2668⟩⟩,⟨⟨Z489,Z3859,Z489,Z489⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5723,Z2198,Z2198⟩,⟨(R u63 Z2840 63),Z7781,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z629,(R (R Z4840 u36 36) u100 100),Z629,Z629⟩,⟨Z1490,Z5390,Z1490,Z1490⟩,⟨(R Z2318 u61 61),Z5826,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z5026,Z873,Z873⟩,⟨Z1898,Z5545,Z1898,Z1898⟩,⟨(R u121 Z2541 121),Z6988,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3733,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1101,Z5218,Z1101,Z1101⟩,⟨Z2070,(R (R Z5657 u36 36) u100 100),Z2070,Z2070⟩,⟨Z2701,Z7460,Z2701,Z2701⟩⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,⟨Z1293,(R (R Z5315 u36 36) u100 100),Z1293,Z1293⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨Z2879,Z7845,Z2879,Z2879⟩⟩,⟨⟨Z663,Z4894,Z663,Z663⟩,⟨Z1590,Z5412,Z1590,Z1590⟩,⟨(R u62 Z2358 62),Z5850,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u128 Z3114 128)⟩⟩,⟨⟨⟨Z184,Z3575,Z184,Z184⟩,⟨(R u83 (R Z964 u67 67) 83),Z5064,(R u83 (R Z964 u67 67) 83),(R u83 (R Z964 u67 67) 83)⟩,⟨Z1927,(R (R Z5599 u32 32) u96 96),Z1927,Z1927⟩,⟨Z2576,(R Z7090 u82 82),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u83 (R u71 Z1161 71) 83),(R (R Z5250 u36 36) u100 100),(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R u121 Z2115 121),(R (R Z5676 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2744 u61 61),(R Z7537 u82 82),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u28 Z556 28),Z4770,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u83 Z1381 83),(R (R Z5346 u32 32) u96 96),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2245,Z5770,Z2245,Z2245⟩,(R u128 Z2921 128)⟩,⟨⟨(R u7 Z710 7),(R (R Z4940 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R (R Z5444 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2415 63),Z6589,(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨Z292,Z3633,Z292,Z292⟩,⟨(R u83 Z1002 83),(R (R Z5118 u32 32) u96 96),(R u83 Z1002 83),(R u83 Z1002 83)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5617 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2621,Z7193,Z2621,Z2621⟩⟩,⟨⟨Z469,Z3821,Z469,Z469⟩,⟨(R Z1207 u32 32),Z5271,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2159,(R (R Z5696 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u62 Z2786 62),Z7657,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z590,(R (R Z4813 u32 32) u96 96),Z590,Z590⟩,⟨(R (R u28 Z1415 28) u32 32),Z5367,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2281,Z5794,Z2281,Z2281⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z748 71),(R (R Z4982 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5468,Z1746,Z1746⟩,⟨(R Z2452 u127 127),(R Z6803 u82 82),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z807 u96 96),Z5005,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1808,(R (R Z5519 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u128 Z2490 128),Z6899,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,⟨(R Z1074 u69 69),Z5181,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2021 71),(R (R Z5640 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2677,Z7367,Z2677,Z2677⟩⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,⟨(R u121 Z1268 121),Z5295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z5729,Z2207,Z2207⟩,⟨Z2852,Z7790,Z2852,Z2852⟩⟩,⟨⟨Z638,(R (R Z4845 u36 36) u100 100),Z638,Z638⟩,⟨(R (R Z1498 u94 94) u125 125),Z5395,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2332,Z5832,Z2332,Z2332⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z881,Z5036,Z881,Z881⟩,⟨Z1903,Z5574,Z1903,Z1903⟩,⟨(R u121 Z2548 121),Z7008,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3739,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5237 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z2077 u100 100),(R (R Z5661 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2713 u100 100),Z7479,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z541 u67 67),Z3886,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1305,(R (R Z5327 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2232,Z5753,Z2232,Z2232⟩,Z2888⟩,⟨⟨Z677,Z4910,Z677,Z677⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2365 62),Z5858,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3585,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u83 (R Z969 u67 67) 83),Z5069,(R u83 (R Z969 u67 67) 83),(R u83 (R Z969 u67 67) 83)⟩,⟨Z1937,(R (R Z5603 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2584,Z7125,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z428 65),Z3786,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R (R Z5254 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R (R Z5681 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2761,(R Z7557 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u28 Z563 28),Z4776,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u83 Z1387 83),(R (R Z5350 u32 32) u96 96),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2252,Z5775,Z2252,Z2252⟩,(R Z2927 u118 118)⟩,⟨⟨(R u7 Z719 7),Z4945,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5448 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,Z6731,Z2423,Z2423⟩,Z3322⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3645,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5122 u32 32) u96 96),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u7 Z1984 7),(R (R Z5621 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u83 Z2643 83),(R Z7203 u82 82),(R u83 Z2643 83),(R u83 Z2643 83)⟩⟩,⟨⟨Z477,Z3826,Z477,Z477⟩,⟨Z1215,Z5275,Z1215,Z1215⟩,⟨Z2164,(R (R Z5702 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u62 Z2792 62),Z7701,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4827 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1447,Z5374,Z1447,Z1447⟩,⟨(R Z2290 u100 100),Z5800,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z758,(R (R Z4986 u32 32) u96 96),Z758,Z758⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨Z2456,Z6878,Z2456,Z2456⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3471,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5010,Z811,Z811⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5524 u36 36) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R Z2502 u110 110),Z6906,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z339 7),Z3712,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,Z5198,Z1078,Z1078⟩,⟨Z2030,(R (R Z5645 u32 32) u96 96),Z2030,Z2030⟩,⟨(R Z2689 u36 36),(R Z7407 u82 82),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z515 u3 3),Z3874,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u121 Z1276 121),Z5301,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z5734,Z2213,Z2213⟩,⟨Z2864,Z7796,Z2864,Z2864⟩⟩,⟨⟨(R Z647 u69 69),Z4860,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u62 Z1510 62),Z5400,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5839,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3069 u127 127)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3547,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u83 Z945 83),Z5040,(R u83 Z945 83),(R u83 Z945 83)⟩,⟨Z1914,(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),Z1914,Z1914⟩,⟨Z2560,Z7038,Z2560,Z2560⟩⟩,⟨⟨Z386,Z3759,Z386,Z386⟩,⟨Z1129,(R (R Z5241 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2082 u100 100),(R (R Z5666 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2719,(R Z7508 u82 82),Z2719,Z2719⟩⟩,⟨⟨Z546,Z4743,Z546,Z546⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5334,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2236,Z5761,Z2236,Z2236⟩,(R Z2900 u64 64)⟩,⟨⟨Z689,Z4921,Z689,Z689⟩,⟨Z1659,(R (R Z5435 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2402,Z5866,Z2402,Z2402⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z267,Z3596,Z267,Z267⟩,⟨Z983,Z5082,Z983,Z983⟩,⟨Z1949,(R (R Z5608 u32 32) u96 96),Z1949,Z1949⟩,⟨(R (R Z2607 u118 118) u122 122),Z7163,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z440,Z3799,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5259,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R (R Z5687 u36 36) u100 100),Z2131,Z2131⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7562 u82 82),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z573,(R (R Z4786 u32 32) u96 96),Z573,Z573⟩,⟨(R u28 Z1398 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2261,Z5780,Z2261,Z2261⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z725 7),(R (R Z4966 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5452 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2432,Z6755,Z2432,Z2432⟩,Z3337⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3661,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1044 u5 5),(R (R Z5127 u36 36) u100 100),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1992 7),(R (R Z5626 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u83 Z2652 83),Z7239,(R u83 Z2652 83),(R u83 Z2652 83)⟩⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,⟨Z1227,Z5281,Z1227,Z1227⟩,⟨(R (R Z2183 u110 110) u122 122),Z5710,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2829,Z7728,Z2829,Z2829⟩⟩,⟨⟨Z602,(R (R Z4831 u32 32) u96 96),Z602,Z602⟩,⟨Z1461,Z5378,Z1461,Z1461⟩,⟨Z2295,Z5811,Z2295,Z2295⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z779 u32 32),(R (R Z4991 u36 36) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1762 u100 100),Z5503,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2463,Z6885,Z2463,Z2463⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 (R u65 Z853 65) 83),Z5017,(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨Z1885,(R (R Z5529 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u57 Z2516 57),Z6978,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1087,(R (R Z5209 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z2053 u36 36),(R (R Z5653 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2693,Z7456,Z2693,Z2693⟩⟩,⟨⟨Z520,Z3878,Z520,Z520⟩,⟨Z1288,Z5307,Z1288,Z1288⟩,⟨Z2220,Z5740,Z2220,Z2220⟩,⟨(R Z2875 u127 127),Z7813,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z652,Z4869,Z652,Z652⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z5844,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3564,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u83 Z952 83),Z5051,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R Z1922 u69 69),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2566,Z7078,Z2566,Z2566⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5245 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z5670 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2738,(R Z7519 u82 82),Z2738,Z2738⟩⟩,⟨⟨(R u28 Z552 28),Z4762,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1347 28),(R (R Z5342 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2240,Z5765,Z2240,Z2240⟩,Z2910⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4928,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5439 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2408,Z6341,Z2408,Z2408⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z288,Z3611,Z288,Z288⟩,⟨(R u28 Z987 28),Z5113,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1963,(R (R Z5612 u32 32) u96 96),Z1963,Z1963⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z7170,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z456,Z3806,Z456,Z456⟩,⟨(R Z1203 u32 32),Z5264,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R (R Z5691 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u62 Z2777 62),(R Z7566 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z581,Z4796,Z581,Z581⟩,⟨(R u28 Z1408 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2272,Z5790,Z2272,Z2272⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z740 71),Z4973,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),Z5462,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2448 u127 127),Z6784,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3671,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1053,(R (R Z5135 u36 36) u100 100),Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R (R Z5630 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u83 Z2659 83),Z7263,(R u83 Z2659 83),(R u83 Z2659 83)⟩⟩,⟨⟨Z485,Z3839,Z485,Z485⟩,⟨(R Z1232 u96 96),Z5286,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5715,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u63 Z2836 63),Z7773,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4835 u32 32) u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1473 u61 61),Z5384,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2304,Z5819,Z2304,Z2304⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z788,(R (R Z4995 u36 36) u100 100),Z788,Z788⟩,⟨Z1782,(R (R Z5511 u32 32) u96 96),Z1782,Z1782⟩,⟨(R Z2477 u64 64),Z6890,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,(R (R Z5000 u36 36) u100 100),Z802,Z802⟩,⟨Z1802,(R (R Z5516 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2487,Z6896,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z331 71),Z3691,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,Z5151,Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R (R Z5636 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2671,Z7291,Z2671,Z2671⟩⟩,⟨⟨Z490,Z3860,Z490,Z490⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z5725,Z2200,Z2200⟩,⟨(R u63 Z2842 63),Z7786,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z631,(R (R Z4842 u36 36) u100 100),Z631,Z631⟩,⟨(R (R Z1495 u94 94) u125 125),Z5391,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2319 u61 61),Z5828,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,Z5029,Z875,Z875⟩,⟨Z1899,Z5548,Z1899,Z1899⟩,⟨(R u121 Z2542 121),Z6990,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3735,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1102,(R (R Z5222 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2071,(R (R Z5658 u36 36) u100 100),Z2071,Z2071⟩,⟨Z2703,Z7463,Z2703,Z2703⟩⟩,⟨⟨Z535,Z3883,Z535,Z535⟩,⟨(R u28 Z1299 28),Z5318,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2226,Z5747,Z2226,Z2226⟩,⟨Z2881,Z7848,Z2881,Z2881⟩⟩,⟨⟨Z664,Z4898,Z664,Z664⟩,⟨Z1591,Z5413,Z1591,Z1591⟩,⟨(R u62 Z2360 62),Z5854,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3581,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u83 (R Z966 u67 67) 83),Z5065,(R u83 (R Z966 u67 67) 83),(R u83 (R Z966 u67 67) 83)⟩,⟨Z1928,(R (R Z5600 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2579,(R Z7092 u82 82),Z2579,Z2579⟩⟩,⟨⟨(R u65 Z422 65),Z3782,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5251 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R (R Z5677 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2745 u61 61),(R Z7538 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4771 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u83 Z1384 83),(R (R Z5347 u32 32) u96 96),(R u83 Z1384 83),(R u83 Z1384 83)⟩,⟨Z2246,Z5771,Z2246,Z2246⟩,(R u128 Z2922 128)⟩,⟨⟨(R u7 Z713 7),Z4941,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R (R Z5445 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2417 63),Z6597,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3317⟩⟩,⟨⟨⟨Z293,Z3635,Z293,Z293⟩,⟨(R u83 Z1003 83),(R (R Z5119 u32 32) u96 96),(R u83 Z1003 83),(R u83 Z1003 83)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5618 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2634,Z7198,Z2634,Z2634⟩⟩,⟨⟨Z470,Z3823,Z470,Z470⟩,⟨(R Z1208 u32 32),Z5272,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2160,(R (R Z5698 u36 36) u100 100),Z2160,Z2160⟩,⟨(R u62 Z2787 62),Z7659,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4814 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1418 28),Z5369,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2284,Z5796,Z2284,Z2284⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z749 71),(R (R Z4983 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z5469,Z1755,Z1755⟩,⟨(R Z2453 u127 127),Z6852,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u96 96),Z5006,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5521 u36 36) u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u128 Z2497 128),Z6900,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3707,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1075 u69 69),Z5185,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2022 71),(R (R Z5641 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2679,Z7387,Z2679,Z2679⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨(R u121 Z1270 121),Z5296,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,Z5730,Z2209,Z2209⟩,⟨Z2854,Z7791,Z2854,Z2854⟩⟩,⟨⟨Z641,(R (R Z4846 u36 36) u100 100),Z641,Z641⟩,⟨(R Z1499 u125 125),Z5397,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,Z5037,Z882,Z882⟩,⟨Z1905,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z1905,Z1905⟩,⟨(R u121 Z2550 121),Z7031,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3753,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5238 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),(R (R Z5663 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2715 u100 100),Z7484,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z543 u67 67),Z4734,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1313,(R (R Z5328 u36 36) u100 100),Z1313,Z1313⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,Z2890⟩,⟨⟨Z679,Z4911,Z679,Z679⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5432 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2367 62),Z5860,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3586,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z970,Z5071,Z970,Z970⟩,⟨Z1940,(R (R Z5604 u32 32) u96 96),Z1940,Z1940⟩,⟨Z2585,Z7141,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z430 65),Z3787,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R Z5255 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R (R Z5683 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2764,(R Z7558 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z564,Z4777,Z564,Z564⟩,⟨(R Z1390 u92 92),(R (R Z5352 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z5776,Z2254,Z2254⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z720 7),Z4949,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5449 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z6733,Z2428,Z2428⟩,Z3326⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3647,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1023,(R (R Z5123 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5622 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2645,(R Z7204 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z478,Z3827,Z478,Z478⟩,⟨Z1220,Z5277,Z1220,Z1220⟩,⟨Z2166,(R (R Z5703 u36 36) u100 100),Z2166,Z2166⟩,⟨Z2825,Z7702,Z2825,Z2825⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4828 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1450,Z5375,Z1450,Z1450⟩,⟨Z2291,Z5802,Z2291,Z2291⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z765,(R (R Z4987 u32 32) u96 96),Z765,Z765⟩,⟨(R Z1759 u100 100),Z5489,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2458,Z6880,Z2458,Z2458⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5013,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u67 67),(R (R Z5525 u36 36) u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2507,(R Z6950 u82 82),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z3713,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z5199,Z1079,Z1079⟩,⟨Z2038,(R (R Z5647 u32 32) u96 96),Z2038,Z2038⟩,⟨(R Z2690 u36 36),(R Z7408 u82 82),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R Z517 u3 3),Z3875,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u121 Z1277 121),Z5303,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z5735,Z2216,Z2216⟩,⟨(R Z2872 u127 127),Z7809,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z649 u69 69),Z4864,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u62 Z1518 62),Z5401,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5840,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3071⟩⟩,⟨⟨⟨Z141,Z3548,Z141,Z141⟩,⟨(R u83 Z947 83),Z5043,(R u83 Z947 83),(R u83 Z947 83)⟩,⟨(R Z1919 u69 69),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2561,Z7052,Z2561,Z2561⟩⟩,⟨⟨Z387,Z3760,Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5242 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5667 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2720,(R Z7510 u82 82),Z2720,Z2720⟩⟩,⟨⟨Z547,Z4747,Z547,Z547⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z5338,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2237,Z5762,Z2237,Z2237⟩,(R Z2902 u64 64)⟩,⟨⟨(R Z699 u94 94),(R (R Z4924 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5436 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2404 63),Z5869,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3606,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u28 Z984 28),(R (R Z5089 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1951,(R (R Z5609 u32 32) u96 96),Z1951,Z1951⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7164,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z450,Z3801,Z450,Z450⟩,⟨Z1182,Z5260,Z1182,Z1182⟩,⟨Z2136,(R (R Z5688 u36 36) u100 100),Z2136,Z2136⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7563 u82 82),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z576,(R (R Z4787 u36 36) u100 100),Z576,Z576⟩,⟨(R u28 Z1402 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2267 u36 36),Z5783,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z733 71),(R (R Z4967 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,Z5454,Z1720,Z1720⟩,⟨Z2434,Z6760,Z2434,Z2434⟩,Z3351⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3663,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1046 u5 5),(R (R Z5131 u36 36) u100 100),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1993 7),(R (R Z5627 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u83 Z2655 83),Z7260,(R u83 Z2655 83),(R u83 Z2655 83)⟩⟩,⟨⟨Z482,Z3833,Z482,Z482⟩,⟨(R Z1229 u96 96),Z5282,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5712,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u63 Z2830 63),Z7729,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z605,(R (R Z4832 u32 32) u96 96),Z605,Z605⟩,⟨(R Z1469 u61 61),Z5379,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2296,Z5812,Z2296,Z2296⟩,(R u57 Z3020 57)⟩,⟨⟨Z780,(R (R Z4992 u36 36) u100 100),Z780,Z780⟩,⟨(R Z1764 u100 100),Z5504,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2469,Z6886,Z2469,Z2469⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u5 5),(R (R Z5530 u36 36) u100 100),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u57 Z2518 57),Z6980,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3722,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z5211,Z1088,Z1088⟩,⟨(R Z2055 u36 36),(R (R Z5654 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2694,Z7457,Z2694,Z2694⟩⟩,⟨⟨Z522,Z3879,Z522,Z522⟩,⟨(R u28 Z1289 28),Z5308,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2221,Z5741,Z2221,Z2221⟩,⟨(R Z2876 u127 127),Z7841,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z654,Z4876,Z654,Z654⟩,⟨(R u63 Z1566 63),Z5408,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2351 62),Z5845,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R Z3092 u64 64)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3566,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R u83 Z954 83),Z5052,(R u83 Z954 83),(R u83 Z954 83)⟩,⟨(R Z1923 u69 69),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2567,Z7079,Z2567,Z2567⟩⟩,⟨⟨(R u1 Z401 1),Z3775,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),(R (R Z5247 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R (R Z5673 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2740 u61 61),(R Z7520 u82 82),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z553,Z4766,Z553,Z553⟩,⟨(R u28 Z1351 28),(R (R Z5343 u32 32) u96 96),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2241,Z5766,Z2241,Z2241⟩,Z2911⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4929,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),(R (R Z5440 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2409 63),Z6345,(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨Z289,Z3613,Z289,Z289⟩,⟨(R u28 Z988 28),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5613 u32 32) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2613,Z7171,Z2613,Z2613⟩⟩,⟨⟨Z459,Z3808,Z459,Z459⟩,⟨(R Z1204 u32 32),Z5265,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2147,(R (R Z5693 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u62 Z2780 62),Z7639,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z583,(R (R Z4800 u32 32) u96 96),Z583,Z583⟩,⟨(R u28 Z1409 28),Z5363,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2275,Z5791,Z2275,Z2275⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),Z5465,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2449,Z6789,Z2449,Z2449⟩,Z3357⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3675,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,Z5141,Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R (R Z5632 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2660,Z7264,Z2660,Z2660⟩⟩,⟨⟨Z486,Z3840,Z486,Z486⟩,⟨(R Z1233 u96 96),Z5287,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z5717,Z2189,Z2189⟩,⟨Z2837,Z7775,Z2837,Z2837⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4836 u32 32) u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1484,Z5386,Z1484,Z1484⟩,⟨Z2310,Z5820,Z2310,Z2310⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z791,(R (R Z4996 u36 36) u100 100),Z791,Z791⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5512 u32 32) u96 96),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R Z2478 u64 64),Z6892,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z805 u96 96),Z5002,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1803,(R (R Z5517 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u128 Z2488 128),Z6897,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3692,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5152,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),(R (R Z5638 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2673,Z7292,Z2673,Z2673⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z5727,Z2204,Z2204⟩,⟨(R u63 Z2843 63),Z7787,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z632,(R (R Z4843 u36 36) u100 100),Z632,Z632⟩,⟨(R (R Z1496 u94 94) u125 125),Z5393,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z5829,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,Z5033,Z877,Z877⟩,⟨Z1900,Z5566,Z1900,Z1900⟩,⟨(R u121 Z2544 121),Z7005,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3737,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),Z1105,Z1105⟩,⟨Z2072,(R (R Z5659 u36 36) u100 100),Z2072,Z2072⟩,⟨Z2705,Z7464,Z2705,Z2705⟩⟩,⟨⟨Z538,Z3884,Z538,Z538⟩,⟨(R u28 Z1300 28),Z5321,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2228,Z5748,Z2228,Z2228⟩,⟨Z2884,Z7849,Z2884,Z2884⟩⟩,⟨⟨Z669,Z4899,Z669,Z669⟩,⟨(R Z1600 u96 96),Z5415,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2362 62),Z5855,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u62 Z3189 62)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3582,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u83 (R Z967 u67 67) 83),Z5066,(R u83 (R Z967 u67 67) 83),(R u83 (R Z967 u67 67) 83)⟩,⟨Z1931,(R (R Z5601 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2581,(R Z7093 u82 82),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z424 65),Z3783,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R (R Z5252 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z5678 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2757,(R Z7543 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4772 u36 36) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u83 Z1385 83),(R (R Z5348 u32 32) u96 96),(R u83 Z1385 83),(R u83 Z1385 83)⟩,⟨Z2248,Z5772,Z2248,Z2248⟩,Z2923⟩,⟨⟨(R u7 Z714 7),Z4942,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5446 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2418 63),Z6705,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3318⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3642,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u83 Z1006 83),(R (R Z5120 u32 32) u96 96),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z1977,(R (R Z5619 u32 32) u96 96),Z1977,Z1977⟩,⟨(R Z2635 u19 19),Z7199,(R Z2635 u19 19),(R Z2635 u19 19)⟩⟩,⟨⟨Z473,Z3824,Z473,Z473⟩,⟨Z1209,Z5273,Z1209,Z1209⟩,⟨Z2161,(R (R Z5699 u36 36) u100 100),Z2161,Z2161⟩,⟨(R u62 Z2789 62),Z7682,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z594,Z4824,Z594,Z594⟩,⟨(R (R u28 Z1419 28) u32 32),Z5370,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2287,Z5798,Z2287,Z2287⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z751 71),(R (R Z4984 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,Z5470,Z1756,Z1756⟩,⟨Z2454,Z6853,Z2454,Z2454⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z809 u96 96),Z5008,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5522 u36 36) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2498,(R Z6903 u82 82),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z336 7),Z3708,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R Z5195 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R Z5643 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2681,Z7392,Z2681,Z2681⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨(R u121 Z1271 121),Z5299,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨Z2855,Z7793,Z2855,Z2855⟩⟩,⟨⟨Z644,(R (R Z4847 u36 36) u100 100),Z644,Z644⟩,⟨(R u62 Z1507 62),Z5398,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z5835,Z2336,Z2336⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z885,Z5038,Z885,Z885⟩,⟨Z1909,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z1909,Z1909⟩,⟨(R u121 Z2551 121),Z7033,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3756,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5239 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R (R Z5664 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2717 u100 100),Z7486,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4738 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5330,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2234,Z5755,Z2234,Z2234⟩,Z2897⟩,⟨⟨Z680,Z4914,Z680,Z680⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5433 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2368 62),Z5863,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨Z247,Z3589,Z247,Z247⟩,⟨(R u28 Z981 28),(R (R Z5075 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1945,(R (R Z5605 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2586,Z7157,Z2586,Z2586⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u83 (R u71 Z1172 71) 83),(R (R Z5256 u36 36) u100 100),(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨(R u121 Z2126 121),(R (R Z5684 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7559 u82 82),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),Z4780,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1396 28),(R (R Z5353 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2255,Z5777,Z2255,Z2255⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z722 7),(R (R Z4953 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5450 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,Z6744,Z2429,Z2429⟩,Z3328⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3649,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1027,(R (R Z5124 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u7 Z1987 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u83 Z2646 83),(R Z7212 u82 82),(R u83 Z2646 83),(R u83 Z2646 83)⟩⟩,⟨⟨Z479,Z3828,Z479,Z479⟩,⟨Z1221,Z5278,Z1221,Z1221⟩,⟨Z2171,(R (R Z5705 u36 36) u100 100),Z2171,Z2171⟩,⟨Z2826,Z7711,Z2826,Z2826⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4829 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1458,Z5376,Z1458,Z1458⟩,⟨(R Z2293 u100 100),Z5808,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z771,(R (R Z4988 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1760 u100 100),Z5496,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2459,Z6883,Z2459,Z2459⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3473,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u83 (R u65 Z849 65) 83),Z5014,(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1871,(R (R Z5526 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u57 Z2509 57),(R Z6955 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3716,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1081,Z5205,Z1081,Z1081⟩,⟨Z2044,(R (R Z5648 u32 32) u96 96),Z2044,Z2044⟩,⟨(R Z2691 u36 36),(R Z7409 u82 82),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R Z518 u3 3),Z3876,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u121 Z1279 121),Z5304,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z5736,Z2217,Z2217⟩,⟨(R Z2873 u127 127),Z7810,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z650 u69 69),Z4865,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 Z1519 62),Z5404,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5841,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3550,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u83 Z948 83),Z5044,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R Z1920 u69 69),(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2563,Z7067,Z2563,Z2563⟩⟩,⟨⟨(R u1 Z389 1),Z3761,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R (R Z5243 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5668 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2731,(R Z7513 u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u28 Z549 28),Z4748,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1341,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z1341,Z1341⟩,⟨Z2238,Z5763,Z2238,Z2238⟩,(R Z2904 u64 64)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4926,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5437 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,Z6029,Z2406,Z2406⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z286,Z3609,Z286,Z286⟩,⟨(R u28 Z985 28),(R (R Z5090 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1954,(R (R Z5610 u32 32) u96 96),Z1954,Z1954⟩,⟨(R (R Z2610 u82 82) u122 122),Z7166,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z452,Z3803,Z452,Z452⟩,⟨Z1195,Z5261,Z1195,Z1195⟩,⟨Z2138,(R (R Z5689 u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2771 u125 125),(R Z7564 u82 82),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z577,Z4789,Z577,Z577⟩,⟨(R u28 Z1403 28),(R (R Z5359 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2269,Z5784,Z2269,Z2269⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z736 71),Z4969,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z5456,Z1729,Z1729⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,Z3352⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3665,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u5 5),(R (R Z5132 u36 36) u100 100),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u7 Z1995 7),(R (R Z5628 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u83 Z2657 83),Z7261,(R u83 Z2657 83),(R u83 Z2657 83)⟩⟩,⟨⟨Z483,Z3835,Z483,Z483⟩,⟨(R Z1230 u96 96),Z5283,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2186 u122 122),Z5713,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z2833 63),Z7771,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z609,(R (R Z4833 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1470 u61 61),Z5380,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2297,Z5817,Z2297,Z2297⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z783 u32 32),(R (R Z4993 u36 36) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z1765,Z1765⟩,⟨Z2472,(R Z6887 u82 82),Z2472,Z2472⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u5 5),Z5542,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z2535 121),Z6983,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3729,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1089,Z5212,Z1089,Z1089⟩,⟨Z2058,(R (R Z5655 u36 36) u100 100),Z2058,Z2058⟩,⟨Z2696,Z7458,Z2696,Z2696⟩⟩,⟨⟨Z523,Z3880,Z523,Z523⟩,⟨(R u28 Z1290 28),Z5310,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2222,Z5743,Z2222,Z2222⟩,⟨(R Z2877 u127 127),Z7843,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z655,Z4880,Z655,Z655⟩,⟨(R u63 Z1569 63),Z5409,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2354 62),Z5847,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u128 Z3102 128)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3570,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R u83 Z958 83),(R (R Z5060 u32 32) u96 96),(R u83 Z958 83),(R u83 Z958 83)⟩,⟨Z1924,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1924,Z1924⟩,⟨Z2572,Z7080,Z2572,Z2572⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R (R Z5248 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R (R Z5674 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2741 u61 61),(R Z7535 u82 82),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u28 Z554 28),Z4768,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1367 u19 19),(R (R Z5344 u32 32) u96 96),(R Z1367 u19 19),(R Z1367 u19 19)⟩,⟨Z2242,Z5768,Z2242,Z2242⟩,(R u128 Z2913 128)⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5441 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2411 63),Z6457,(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨Z290,Z3620,Z290,Z290⟩,⟨Z989,(R (R Z5116 u32 32) u96 96),Z989,Z989⟩,⟨(R Z1973 u118 118),(R (R Z5614 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2616,Z7173,Z2616,Z2616⟩⟩,⟨⟨Z466,Z3809,Z466,Z466⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨Z2151,(R (R Z5694 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u62 Z2781 62),Z7641,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z585,(R (R Z4801 u36 36) u100 100),Z585,Z585⟩,⟨(R u28 Z1410 28),Z5365,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2278,Z5792,Z2278,Z2278⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z745 71),(R (R Z4980 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5466,Z1743,Z1743⟩,⟨(R Z2450 u127 127),Z6790,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3359⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3677,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,Z5143,Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R (R Z5633 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2666,Z7287,Z2666,Z2666⟩⟩,⟨⟨Z487,Z3854,Z487,Z487⟩,⟨(R Z1234 u96 96),Z5288,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z5718,Z2194,Z2194⟩,⟨Z2838,Z7778,Z2838,Z2838⟩⟩,⟨⟨Z626,(R (R Z4838 u36 36) u100 100),Z626,Z626⟩,⟨Z1485,Z5387,Z1485,Z1485⟩,⟨Z2313,Z5821,Z2313,Z2313⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z795,(R (R Z4997 u36 36) u100 100),Z795,Z795⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5513 u32 32) u96 96),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R Z2480 u64 64),Z6893,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40948 ok40948)
