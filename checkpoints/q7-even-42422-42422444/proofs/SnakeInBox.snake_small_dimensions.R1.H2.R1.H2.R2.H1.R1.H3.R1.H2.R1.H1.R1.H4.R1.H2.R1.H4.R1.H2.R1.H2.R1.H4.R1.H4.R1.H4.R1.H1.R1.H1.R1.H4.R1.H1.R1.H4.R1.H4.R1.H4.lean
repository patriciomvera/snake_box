import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s25471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 8634085127377715462188) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 828753600028393480) (lf 14161633475) (lf 14161633475)) (lf 7449927719)) (node (node (lf 221195) (lf 810733698323546123) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 9372026953419035902006) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472298791108) (lf 7969714092754625363980) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 110621361578709332299202606)) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 1103464381204840456) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 7674737337554715590692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130791)) (node (node (lf 88520954929289) (lf 9150359765465805717532) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 1103478677137915946) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305045) (lf 3227927))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884619280) (lf 8855256909476329340980) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503777987) (lf 909828288926007304) (lf 15503777987) (lf 15503777987)) (lf 7584145509)) (node (node (lf 11610988677) (lf 1035922479140667403) (lf 11610988677) (lf 11610988677)) (node (lf 11879637129) (lf 9150621005030519259220) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 8191075026037589147668) (lf 7449862223) (lf 7449862223)) (lf 9372026984762366017742)) (node (node (lf 46732801155093) (lf 1117019159478976523) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 1103466580496564236) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060294) (lf 936856486981271620) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2007277)) (node (node (lf 7969714099905612644488) (lf 8855392004271011168284) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2039993) (lf 1103489673596534846) (lf 2039993) (lf 2039993)) (lf 140202833862863) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 8264866511433774596240) (lf 8486511179185817124916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 729157) (lf 8191246156226359771144) (lf 729157) (lf 729157)) (lf 1630363545429098538)) (node (node (lf 1695889) (lf 1035926877187244043) (lf 1695889) (lf 1695889)) (node (lf 11745468587) (lf 8855491117547673960538) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078771728) (lf 7674728322658879438870) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507124990128)) (node (node (lf 117110136348821) (lf 8412490000317058220056) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 134702523645972) (lf 3691421747) (lf 3691421747)) (node (lf 8120901657) (lf 8781623064364780814404) (lf 8120901657) (lf 8120901657)) (lf 140203706269886)) (node (node (lf 8043492070650799079562) (lf 8855473069064303984668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1432179319744348190) (lf 7969624018563054534664) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 123710025212113) (lf 3359031))) (node (node (node (lf 188423) (lf 810731504870522904) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 9150666023434607001652) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478159274122) (lf 7010429357724455305228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906726117)) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 9371981942711529554020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 882806692772347936) (lf 1728707) (lf 1728707)) (lf 2023603)) (node (node (lf 10671562903) (lf 8634103130781108699160) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 134702523744288) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1558295504352788506) (lf 3260681)) (node (node (lf 720662262378037388) (lf 7822239236948668891180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416589985) (lf 7674521149379438624776) (lf 12416589985) (lf 12416589985)) (lf 15369789635) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 8855464070661142249516) (lf 10671579287) (lf 10671579287)) (node (lf 5704818755) (lf 7674593206973476683784) (lf 5704818755) (lf 5704818755)) (lf 131407143526567)) (node (node (lf 1269899) (lf 981870486713761803) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 8412724220483030745172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970471896088716) (lf 7969759128750899150860) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 140203907735783)) (node (node (lf 10403094675) (lf 1035953265466703883) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1103475376321282056) (lf 12819243183) (lf 12819243183)) (node (lf 14967054535) (lf 7969930279830390702118) (lf 14967054535) (lf 14967054535)) (lf 2089207)) (node (node (lf 119307280507017) (lf 8264952078723155656732) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 1103489672657010736) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3522841))) (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 10805829785) (lf 8412670159695316156468) (lf 10805829785) (lf 10805829785)) (node (lf 5973270597) (lf 7305766411889671651336) (lf 5973270597) (lf 5973270597)) (lf 925799)) (node (node (lf 385041) (lf 1116987274648551468) (lf 385041) (lf 385041)) (node (lf 12416491657) (lf 9372026969911710318676) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 7969876226739257507860) (lf 16040730831) (lf 16040730831)) (lf 9372026984762097385646)) (node (node (lf 86321931657363) (lf 1117021358502264843) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686383) (lf 1103478675124649996) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568620961942) (lf 972886383511928902) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2089087)) (node (node (lf 10404098780955983101962) (lf 8486484144393913319452) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259547) (lf 1103503967650562116) (lf 12819259547) (lf 12819259547)) (lf 14967070879) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 9371954894725486215220) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 8191264170624869285896) (lf 5973352457) (lf 5973352457)) (lf 131407546245347)) (node (node (lf 1302663) (lf 1080962875944468532) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 8634103170363527299168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079633) (lf 8191246163922941165590) (lf 16175079633) (lf 16175079633)) (lf 974947)) (node (node (lf 7822230220957885309074) (lf 8412526029114077249560) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 1103473178237517846) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 7969930299621600002122) (lf 16711950553) (lf 16711950553)) (lf 3252619)) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 7305577260705321746440) (lf 1564847) (lf 1564847)) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 1237127) (lf 1008889885857349643) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 8412670160794827784246) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027415693) (lf 7674512144379207122956) (lf 14027415693) (lf 14027415693)) (lf 1974509)) (node (node (lf 5436219409) (lf 1117009265149542484) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 9150666049822886068324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 999900283084193824) (lf 1744981) (lf 1744981)) (lf 1108019663920054450)) (node (node (lf 1253401) (lf 8855473066865280729112) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 1103475378200330276) (lf 34638307680295) (lf 34638307680295)) (lf 122610245066907) (lf 3244301)) (node (node (lf 990879889489035404) (lf 9371765739143089799212) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12349472928) (lf 6272586614173472079880) (lf 12349472928) (lf 12349472928)) (lf 15504007331) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 9150620983040286703660) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 7231889363602151653384) (lf 125908377182403) (lf 125908377182403)) (lf 131407143297191)) (node (node (lf 9887580933094851559428) (lf 1035913683047514123) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15503581351) (lf 9150593983432754987092) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 7305793435686459179020) (lf 5436465223) (lf 5436465223)) (lf 140203907735727)) (node (node (lf 12013723795) (lf 1117018059967332363) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 1103489669972656136) (lf 16040452267) (lf 16040452267)) (node (lf 14564253847) (lf 7969876238833885413418) (lf 14564253847) (lf 14564253847)) (lf 2023607)) (node (node (lf 119307817394325) (lf 8855247889082935050268) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622839) (lf 1103503966308384816) (lf 16711622839) (lf 16711622839)) (lf 12913153249393756454942) (lf 3277083))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 10805813401) (lf 9371900851529957670964) (lf 10805813401) (lf 10805813401)) (node (lf 663623) (lf 7453367386077380771848) (lf 663623) (lf 663623)) (lf 991333)) (node (node (lf 385055) (lf 954862086109429812) (lf 385055) (lf 385055)) (node (lf 96768164659336) (lf 9150593986731289870426) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 7969930269934786052116) (lf 14966972615) (lf 14966972615)) (lf 7584210993)) (node (node (lf 117108525670547) (lf 1144050653250650123) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 1103496267310956556) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 7969885257028256448574) (lf 66526963769429) (lf 66526963769429)) (lf 1720444884563509310)) (node (node (lf 10671595675) (lf 8634085118581622439964) (lf 10671595675) (lf 10671595675)) (node (lf 12752142490) (lf 1103500669920936016) (lf 12752142490) (lf 12752142490)) (lf 1843297) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 9150611980239078457396) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (lf 131407411765419)) (node (node (lf 1695903) (lf 954863185621057590) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 8855473106447699329120) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 891813891624452122) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 679987)) (node (node (lf 1237015) (lf 8265096191712208519192) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 1103490770423824406) (lf 1466531) (lf 1466531)) (lf 123709622493337) (lf 3350935)) (node (node (lf 88521223397525) (lf 8043591158634331406380) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325151) (lf 5682272789415183171592) (lf 17114325151) (lf 17114325151)) (lf 1013431976714764448) (lf 3260743))) (node (node (node (lf 1677860873) (lf 1035911486507892760) (lf 1677860873) (lf 1677860873)) (node (lf 15369347237) (lf 9150593966940080570422) (lf 15369347237) (lf 15369347237)) (node (lf 14832722061) (lf 7231799293808627335180) (lf 14832722061) (lf 14832722061)) (lf 1941677)) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 9150666050922397696102) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 8191237162221244547104) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007221)) (node (node (lf 18143619768329) (lf 6715389547731715719196) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 1103490771363348516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 999920078253867162) (lf 3260687)) (node (node (lf 4228128799) (lf 8855392013067104190508) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 828750301493461000) (lf 5033746499) (lf 5033746499)) (lf 6778560549) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 18143888220177) (lf 9372026947921477763116) (lf 18143888220177) (lf 18143888220177)) (node (lf 125908377182341) (lf 7231916385199915925512) (lf 125908377182341) (lf 125908377182341)) (lf 1071983720075411622)) (node (node (lf 10537279629) (lf 1116978478823964700) (lf 10537279629) (lf 10537279629)) (node (lf 11879637157) (lf 8855464092651374805076) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 7231844334202947633172) (lf 6375989323) (lf 6375989323)) (lf 140203773485263)) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1103500665089097736) (lf 1450033) (lf 1450033)) (node (lf 16577716423) (lf 1071957878195994672) (lf 16577716423) (lf 16577716423)) (lf 136905708437688)) (node (node (lf 101715631349897) (lf 8043735265026314502172) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 134703731900490) (lf 16711622837) (lf 16711622837)) (lf 123710025195727) (lf 3244321))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 8634058110177997701172) (lf 15100813469) (lf 15100813469)) (node (lf 581641) (lf 8781532959386884407304) (lf 581641) (lf 581641)) (lf 61030076801099)) (node (node (lf 1187979) (lf 1008905281637974068) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 9150612001129799385178) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 891813891356016662) (lf 6510223439) (lf 6510223439)) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 8412417942723020161048) (lf 117108525703317) (lf 117108525703317)) (node (lf 1974449) (lf 1103469879568367636) (lf 1974449) (lf 1974449)) (node (lf 66526426865689) (lf 8191246189211708604484) (lf 66526426865689) (lf 66526426865689)) (lf 140203773386943)) (node (node (lf 14698127515) (lf 8634103132980131954716) (lf 14698127515) (lf 14698127515)) (node (lf 434221) (lf 5460866824533992112136) (lf 434221) (lf 434221)) (lf 1585320401457315920) (lf 3244337))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 9150620987438333214772) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 6124985642184786214924) (lf 14698504387) (lf 14698504387)) (lf 1071986469458493610)) (node (node (lf 1140957193) (lf 1080963975187660854) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 9150666047623862812768) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 7305649331493499338784) (lf 14698586323) (lf 14698586323)) (lf 2007251)) (node (node (lf 10256632915856673923078) (lf 8486484142194890063896) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1387137825643986964) (lf 134702523695130) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 52232909840411) (lf 3383707)) (node (node (lf 121506572230797) (lf 8633886968994110799916) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200551833759) (lf 828744803935240200) (lf 140200551833759) (lf 140200551833759)) (lf 7181475939) (lf 3195211))) (node (node (node (lf 10268844169) (lf 1116976279800709144) (lf 10268844169) (lf 10268844169)) (node (lf 125906229502117) (lf 9371972910223507357750) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832771213) (lf 7305604284502109274124) (lf 14832771213) (lf 14832771213)) (lf 69826572574823)) (node (node (lf 14027071633) (lf 1035951068658057312) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 9372063010803357253738) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 909828290805055524) (lf 121510599237781) (lf 121510599237781)) (lf 8121147447)) (node (node (lf 48930482233353) (lf 8412490002516081475612) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 1103478676869480486) (lf 105015642841239) (lf 105015642841239)) (lf 15101305051) (lf 3195157)) (node (node (lf 6375596059) (lf 8634058105779951190060) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 7969714090555602108424) (lf 15235326147) (lf 15235326147)) (lf 1099004218327990436) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 9150593961442522431532) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 7231871349203642138632) (lf 15235375299) (lf 15235375299)) (lf 6912794663)) (node (node (lf 352267) (lf 819740903148535836) (lf 352267) (lf 352267)) (node (lf 10846928735012479320070) (lf 8412697198885266473044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990906280788394124) (lf 7453232280287582666764) (lf 990906280788394124) (lf 990906280788394124)) (lf 132507192090855)) (node (node (lf 1812111379) (lf 1117015860944044043) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1103469878763061256) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 8191246171619522560036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2040055)) (node (node (lf 101715631349911) (lf 9371720694350722990108) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 134702523826218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843421) (lf 3277079))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 9150404814656219037748) (lf 88521357631641) (lf 88521357631641)) (node (lf 15503843527) (lf 936849886690279432) (lf 15503843527) (lf 15503843527)) (lf 8121016421)) (node (node (lf 11611119757) (lf 1080958477629521964) (lf 11611119757) (lf 11611119757)) (node (lf 12416508041) (lf 8855491114249139077204) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 891813891221798932) (lf 14027448523) (lf 14027448523)) (lf 9372026984762366017710)) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 1103472078054785036) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917878626533526) (lf 972885284000301124) (lf 999917878626533526) (lf 999917878626533526)) (lf 2007261)) (node (node (lf 7969822190145161576596) (lf 9150539909450900865052) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 1103490773510832196) (lf 16711622809) (lf 16711622809)) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 8634085131775761973300) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 8781541966586139164680) (lf 5973254153) (lf 5973254153)) (lf 1630363545428901930)) (node (node (lf 1302667) (lf 1053941277911760948) (lf 1302667) (lf 1302667)) (node (lf 11611234467) (lf 9150639022727563657306) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 8191237156723686408214) (lf 15101206735) (lf 15101206735)) (lf 1085498367919390896)) (node (node (lf 117110136283269) (lf 8855211858086892765208) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 1103489670777962516) (lf 12282405043) (lf 12282405043)) (node (lf 15101272277) (lf 7969930297422576746566) (lf 15101272277) (lf 15101272277)) (lf 1148553160883421374)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 11732696719070564040734) (lf 6124985639985762959368) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 123710025179345) (lf 3522871))) (node (node (node (lf 319495) (lf 954846692946640920) (lf 319495) (lf 319495)) (node (lf 10773348923200854310916) (lf 9372026952319524274228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027415749) (lf 7231790286609372577804) (lf 14027415749) (lf 14027415749)) (lf 1941739)) (node (node (lf 5435957257) (lf 1035944469373550603) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 8855491123045232099428) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 891813892027105312) (lf 1728659) (lf 1728659)) (lf 1859795)) (node (node (lf 12282175639) (lf 8855464059666025971736) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 1103489671583268896) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 122610379350219) (lf 3293449)) (node (node (lf 990879889489084564) (lf 8264961094718503436332) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12752191664) (lf 7969669054559328321544) (lf 12752191664) (lf 12752191664)) (lf 15369789603) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 6778691653) (lf 7969741112153366380552) (lf 6778691653) (lf 6778691653)) (lf 127008828350631)) (node (node (lf 1400971) (lf 1008892087498440732) (lf 1400971) (lf 1400971)) (node (lf 12282290339) (lf 8486511196778003169364) (lf 12282290339) (lf 12282290339)) (node (lf 1062970472298741900) (lf 891813890684928012) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 132507192058063)) (node (node (lf 12013707411) (lf 1035953267949748324) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1103478674856214536) (lf 16040468655) (lf 16040468655)) (node (lf 16577716441) (lf 828759099868315690) (lf 16577716441) (lf 16577716441)) (lf 17114783927)) (node (node (lf 119309428007063) (lf 8412526031313100505116) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639157) (lf 1103490772168654896) (lf 12416639157) (lf 12416639157)) (lf 1810589) (lf 3162395))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 8634031088580233429044) (lf 123705863954585) (lf 123705863954585)) (node (lf 581701) (lf 7674701293364533772296) (lf 581701) (lf 581701)) (lf 991335)) (node (node (lf 647185) (lf 1116987273641295883) (lf 647185) (lf 647185)) (node (lf 12416589961) (lf 9372062998708729348180) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 7674737328758622568468) (lf 13893198023) (lf 13893198023)) (lf 9372022478413690945710)) (node (node (lf 99516071190675) (lf 1117021359777448042) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450157) (lf 134702523580428) (lf 1450157) (lf 1450157)) (node (lf 1108007568218308758) (lf 999907981276201030) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 69826438225983)) (node (node (lf 85232590831888008332066826) (lf 8855419025868775440412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819194011) (lf 1103496271203270726) (lf 12819194011) (lf 12819194011)) (lf 17114587343) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 8486529193584326639668) (lf 11208532131) (lf 11208532131)) (node (lf 663561) (lf 7969930263337716285448) (lf 663561) (lf 663561)) (lf 130307900137643)) (node (node (lf 1433735) (lf 1116991672695062580) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 8855464099248444571744) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 7969930271034297679894) (lf 15101206673) (lf 15101206673)) (lf 974931)) (node (node (lf 7822230218758660702340) (lf 8633886957998994522136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499315) (lf 1103478675795738646) (lf 1499315) (lf 1499315)) (node (lf 15101272217) (lf 8781623070961850581072) (lf 15101272217) (lf 15101272217)) (lf 3260675)) (node (node (lf 1946378261) (lf 9372026939125384740892) (lf 1946378261) (lf 1946378261)) (node (lf 1564831) (lf 7674512142180183867400) (lf 1564831) (lf 1564831)) (lf 123709890896033) (lf 3547567))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 9150539923744552026166) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832722117) (lf 7969660049559096819724) (lf 14832722117) (lf 14832722117)) (lf 16175177901)) (node (node (lf 9731940489) (lf 1008926172358901850) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 9372026978707803340900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 7305766425083811184672) (lf 48933972254741) (lf 48933972254741)) (lf 2040053)) (node (node (lf 18143619768341) (lf 9150638986443679940632) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 1103478676735262756) (lf 34638307680279) (lf 34638307680279)) (lf 122610245001371) (lf 3293453)) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 828747002958528520) (lf 1597507) (lf 1597507)) (lf 15772442819) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 9150638997438796218412) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 7305676339897124077576) (lf 15369674949) (lf 15369674949)) (lf 135805189808295)) (node (node (lf 9887652990688889487364) (lf 1080949679992307723) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503646887) (lf 9371954912317672259668) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 7969876222341210996748) (lf 6376005711) (lf 6376005711)) (lf 140203773485287)) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1103490769484300296) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 7969930282029413957674) (lf 14967005383) (lf 14967005383)) (lf 2039929)) (node (node (lf 101715094446217) (lf 9150395794262824747036) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 134702926594110) (lf 12416639129) (lf 12416639129)) (lf 12913288357932668928030) (lf 3326235))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 8265123228703135580212) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436399625) (lf 7674728314962298044424) (lf 5436399625) (lf 5436399625)) (lf 991345)) (node (node (lf 647199) (lf 954862082686615563) (lf 647199) (lf 647199)) (node (lf 101166211170440) (lf 8486529214475047567450) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714439) (lf 7231844335302459260950) (lf 16040714439) (lf 16040714439)) (lf 62129856716849)) (node (node (lf 117110136283283) (lf 1144050654123114616) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 1103500665357533196) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332377) (lf 7969930293024530235454) (lf 53332287332377) (lf 53332287332377)) (lf 1720444884026638398)) (node (node (lf 120407194837147) (lf 8855446047466539712540) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752076954) (lf 1103512764549021776) (lf 12752076954) (lf 12752076954)) (lf 53332690018385) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 9371972909123995729972) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 5682263784414951669772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 129207851638955)) (node (node (lf 1695919) (lf 1008906381149601846) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 9150621011627589025888) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 7305793443383040573466) (lf 1728595) (lf 1728595)) (lf 1666396739890462770)) (node (node (lf 30238650343447) (lf 8412670144302153367576) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466515) (lf 1103500666028621846) (lf 1466515) (lf 1466515)) (lf 136904298930329) (lf 3482023)) (node (node (lf 88521223397517) (lf 8264952087519248678956) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325175) (lf 5903633718300100444168) (lf 17114325175) (lf 17114325175)) (lf 1013431976714698912) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 1080947482513244184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 8486529194683838267446) (lf 12148056197) (lf 12148056197)) (node (lf 14832771269) (lf 7305586270103599759372) (lf 14832771269) (lf 14832771269)) (lf 1957999)) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9372026979807314968678) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 7674737335355692335136) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2023543)) (node (node (lf 48930482233367) (lf 7822194192156302082076) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 1103496268921569316) (lf 105015777091751) (lf 105015777091751)) (lf 999920078253801626) (lf 3293455)) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 7231844327605877866504) (lf 13356277955) (lf 13356277955)) (lf 1603336999258325028) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 9372062976718496792620) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276495052932) (lf 7305703361494888349704) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1108012517094375590)) (node (node (lf 11611021453) (lf 954857688062918700) (lf 11611021453) (lf 11611021453)) (node (lf 12416508069) (lf 9150611997831264501844) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 7305631310497920057364) (lf 7449731147) (lf 7449731147)) (lf 140203773485231)) (node (node (lf 1220629) (lf 1080990361923141643) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 1103503963624030216) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966907031) (lf 7674737344151785357360) (lf 14966907031) (lf 14966907031)) (lf 1121531563521802424)) (node (node (lf 119307817394313) (lf 8265096193911231774748) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416622745) (lf 134704134553680) (lf 12416622745) (lf 12416622745)) (lf 15101321423) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 8855419039062914973748) (lf 10805780625) (lf 10805780625)) (node (lf 5973352517) (lf 7453376393276635529224) (lf 5973352517) (lf 5973352517)) (lf 61030076604459)) (node (node (lf 1187975) (lf 1008905281906409524) (lf 1187975) (lf 1187975)) (node (lf 10994466657705893576714) (lf 9371972930014716657754) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7583965263) (lf 936849887629803542) (lf 7583965263) (lf 7583965263)) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 9150287705672744402968) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 1103472078591655956) (lf 16174686353) (lf 16174686353)) (node (lf 8120967257) (lf 7969903274725300846660) (lf 8120967257) (lf 8120967257)) (lf 140204243271902)) (node (node (lf 10671579283) (lf 8855464061865049227292) (lf 10671579283) (lf 10671579283)) (node (lf 434205) (lf 5534653800828964536328) (lf 434205) (lf 434205)) (lf 1585320401457315872) (lf 3309873))) (node (node (node (lf 13221798021) (lf 131950455947275) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 8855491096656953032756) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 6272559594774731063308) (lf 15772246211) (lf 15772246211)) (lf 1062978719843958954)) (node (node (lf 2214731789) (lf 1116992771199516683) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 9372063005305799114848) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 7305658338692754096160) (lf 14295916739) (lf 14295916739)) (lf 2007219)) (node (node (lf 10256632915856606773254) (lf 9150566928849641881624) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 1103486372645683226) (lf 99517816152213) (lf 99517816152213)) (lf 1558297154224275530) (lf 3178761)) (node (node (lf 88521223348365) (lf 8855247897879028072492) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819308721) (lf 7231799291609604079624) (lf 12819308721) (lf 12819308721)) (lf 7181492323) (lf 3244363))) (node (node (node (lf 684626317392527492) (lf 1143997877296545816) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526040113556504708) (lf 8855473083357955145782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513037) (lf 8781343810401557757964) (lf 15906513037) (lf 15906513037)) (lf 69826438324327)) (node (node (lf 14027202705) (lf 1035951066443415563) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 9372063014101892137072) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1071957877390688292) (lf 119311307415701) (lf 119311307415701)) (lf 8523800679)) (node (node (lf 10330573015638421438472) (lf 8486276978811053899804) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015642742935) (lf 1103489671985922086) (lf 105015642742935) (lf 105015642742935)) (lf 14832853205) (lf 3227925)) (node (node (lf 4228112407) (lf 8855419034664868462636) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 7305649318299359805448) (lf 13624729795) (lf 13624729795)) (lf 1099008066820014244) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 8486529189186280128556) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 7305658325498614562824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231)) (node (node (lf 614411) (lf 954848891969896476) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 8855419056655101018196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963874826322060) (lf 7969741114352389636108) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 140203907735787)) (node (node (lf 1812127763) (lf 1117015862219309152) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 1103472077786349576) (lf 11879702699) (lf 11879702699)) (node (lf 14967054547) (lf 7674737338654227218470) (lf 14967054547) (lf 14967054547)) (lf 16712130743)) (node (node (lf 119307817394327) (lf 7822230220953321111580) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651826838) (lf 1103489672254357546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101304989) (lf 3293463))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 10805829789) (lf 8043735278220454035508) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 972878683709308936) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 843877)) (node (node (lf 6346382602072256233604) (lf 1080958476085461003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589989) (lf 9150639019429028773972) (lf 12416589989) (lf 12416589989)) (node (lf 14027448519) (lf 936849887495585812) (lf 14027448519) (lf 14027448519)) (lf 8855513644349823500462)) (node (node (lf 83417800140907063963435012) (lf 1144040757645852683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450159) (lf 1103473177566429196) (lf 1450159) (lf 1450159)) (node (lf 1108007568621060246) (lf 909835988728627270) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1941725)) (node (node (lf 7969822190145161576584) (lf 9371900838335818137628) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 1103496271069052996) (lf 16711622809) (lf 16711622809)) (lf 14967070927) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 8855446060660679245876) (lf 2617548835) (lf 2617548835)) (node (lf 565257) (lf 7674755336560062316552) (lf 565257) (lf 565257)) (lf 1630361895557480490)) (node (node (lf 1433739) (lf 1053941278180196404) (lf 1433739) (lf 1433739)) (node (lf 15772000427) (lf 9150666044325327929434) (lf 15772000427) (lf 15772000427)) (node (lf 16174948559) (lf 7674737329858134196246) (lf 16174948559) (lf 16174948559)) (lf 132507124760752)) (node (node (lf 6641530511650192507012) (lf 9150359763266782461976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 1103490770289606676) (lf 1482931) (lf 1482931)) (node (lf 16711885013) (lf 8191291226307494019142) (lf 16711885013) (lf 16711885013)) (lf 3195139)) (node (node (lf 18143888236565) (lf 8855491083462813499420) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 828743704423596040) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 123710025179297) (lf 3244351))) (node (node (node (lf 581639) (lf 981868287690473483) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 9372062981116543303732) (lf 12148056227) (lf 12148056227)) (node (lf 14832771275) (lf 7305577262904345001996) (lf 14832771275) (lf 14832771275)) (lf 15906726061)) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 9150639028225121796196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 936849888300892192) (lf 14698569923) (lf 14698569923)) (lf 1859763)) (node (node (lf 12282159251) (lf 9150611964845915668504) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 1103500666699710496) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 122610379350171) (lf 3178765)) (node (node (lf 990879889489084556) (lf 8412535047308448284716) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12752191648) (lf 8191029983444245594120) (lf 12752191648) (lf 12752191648)) (lf 15772475619) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 9371972904725949218860) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 8191102041038283653128) (lf 14295802051) (lf 14295802051)) (lf 135805726941383)) (node (node (lf 1663115) (lf 1026906486007955484) (lf 1663115) (lf 1663115)) (node (lf 15503515811) (lf 8634085149367948017748) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1071957875780075532) (lf 1695823) (lf 1695823)) (lf 132507192058031)) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 134702523547656) (lf 11745452199) (lf 11745452199)) (node (lf 14967054487) (lf 891813892698193962) (lf 14967054487) (lf 14967054487)) (lf 2023655)) (node (node (lf 88520954912905) (lf 8486313007608072929308) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515703) (lf 1103496269726875696) (lf 1515703) (lf 1515703)) (lf 1826911) (lf 3195163))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 15100813471) (lf 8855392017465150701620) (lf 15100813471) (lf 15100813471)) (node (lf 4765294601) (lf 7969849198544423469064) (lf 4765294601) (lf 4765294601)) (lf 8121098341)) (node (node (lf 385035) (lf 1116987274916986924) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 8412724223781565628506) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972619) (lf 7969885233938512265236) (lf 14966972619) (lf 14966972619)) (lf 1974385)) (node (node (lf 117108257235091) (lf 1117024657037197323) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 1103489670241091596) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 972891881070067792) (lf 1777753) (lf 1777753)) (lf 1720444884563640414)) (node (node (lf 10404368998033136959498) (lf 9150566931048665137180) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12013887643) (lf 1103500669249847366) (lf 12013887643) (lf 12013887643)) (lf 17114587295) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 8634103146174271488052) (lf 11476967587) (lf 11476967587)) (node (lf 729097) (lf 8191291192222633558024) (lf 729097) (lf 729097)) (lf 131407411962059)) (node (node (lf 1695879) (lf 1116991671687872523) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 9150612004428334268512) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 7305631313796454940698) (lf 16174948497) (lf 16174948497)) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 9150395792063801491480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 134702523662358) (lf 12282388643) (lf 12282388643)) (lf 16711884953) (lf 3293443)) (node (node (lf 18143888187405) (lf 9372062967922403770396) (lf 18143888187405) (lf 18143888187405)) (node (lf 2089151) (lf 7969660047360073564168) (lf 2089151) (lf 2089151)) (lf 123709622460577) (lf 3211591))) (node (node (node (lf 1630343) (lf 1035911486239457304) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 8412697182392592056374) (lf 12148121765) (lf 12148121765)) (node (lf 15906463941) (lf 8191020978444014092300) (lf 15906463941) (lf 15906463941)) (lf 1941733)) (node (node (lf 10805715085) (lf 1008926169741606923) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 9372063007504822370404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 7305793446681575456800) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007269)) (node (node (lf 13745439023113) (lf 9150666008041444212760) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 134702523777060) (lf 34638307581975) (lf 34638307581975)) (lf 120410684874907) (lf 3162383)) (node (node (lf 2214846491) (lf 8412670155297269645356) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (lf 15772442787) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 9371999926323713490988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 7453250292487068925960) (lf 14295801989) (lf 14295801989)) (lf 1108016365720846534)) (node (node (lf 9731940485) (lf 1116978478555529244) (lf 9731940485) (lf 9731940485)) (node (lf 127005875298467) (lf 8486529211176512684116) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 7453376395475658784780) (lf 7449747535) (lf 7449747535)) (lf 131407411994831)) (node (node (lf 12013756563) (lf 1053968763756265483) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 1103492968507588616) (lf 16040452263) (lf 16040452263)) (node (lf 14967005335) (lf 891813893100847152) (lf 14967005335) (lf 14967005335)) (lf 206716307161176)) (node (node (lf 119307280490633) (lf 8855256896282189807644) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515701) (lf 134703329247300) (lf 1515701) (lf 1515701)) (lf 12913288357382577569822) (lf 3522845))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 8412697181293080428596) (lf 10805813393) (lf 10805813393)) (node (lf 729159) (lf 7969876220142187741192) (lf 729159) (lf 729159)) (lf 1621361844068073572)) (node (node (lf 647215) (lf 981883680853491723) (lf 647215) (lf 647215)) (node (lf 101166882275464) (lf 8634103167064992415834) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040845519) (lf 7305631311597431685142) (lf 16040845519) (lf 16040845519)) (lf 7583965233)) (node (node (lf 86321931657349) (lf 6346382606463792283672) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 1103503963892465676) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901717) (lf 7674737355146901635140) (lf 8120901717) (lf 8120901717)) (lf 140204310388959)) (node (node (lf 10537361555) (lf 9150593952646429409308) (lf 10537361555) (lf 10537361555)) (node (lf 11946770586) (lf 1103503968992739416) (lf 11946770586) (lf 11946770586)) (lf 53332689952801) (lf 3178801))) (node (node (node (lf 13221601413) (lf 100064618266635) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 8634112153373526245428) (lf 12013854883) (lf 12013854883)) (node (lf 12175328513094792527882) (lf 5903624713299868942348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1071986469458690250)) (node (node (lf 7600842271574581133446) (lf 1035927976698888203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 8855491120846208843872) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 7969876230037792391194) (lf 6107603027) (lf 6107603027)) (lf 2023669)) (node (node (lf 84022336846697872777953286) (lf 9150539907251877609496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 1103503964563554326) (lf 1482805) (lf 1482805)) (lf 1117015867454554264) (lf 3514795)) (node (node (lf 121506840682651) (lf 8412526040109193527340) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325167) (lf 6124994647185017716744) (lf 17114325167) (lf 17114325167)) (lf 1013430876934635680) (lf 3342663))) (node (node (node (lf 9731907717) (lf 1116976279532273688) (lf 9731907717) (lf 9731907717)) (node (lf 15369412773) (lf 8855464076158700388406) (lf 15369412773) (lf 15369412773)) (node (lf 15906513093) (lf 7969669056758351577100) (lf 15906513093) (lf 15906513093)) (lf 62129856929895)) (node (node (lf 14026940553) (lf 1117012563684425818) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 9150666053121420951658) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 8191246169420499304480) (lf 119311307530389) (lf 119311307530389)) (lf 8523817079)) (node (node (lf 48929945346057) (lf 8043555121041219354652) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 1103500666968145956) (lf 105015777091735) (lf 105015777091735)) (lf 990912328639266970) (lf 3326223)) (node (node (lf 2080595991) (lf 9371900847131911159852) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7305631303900850290696) (lf 13624713411) (lf 13624713411)) (lf 1099008066820260036) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 10625473221738958618640) (lf 8043600170231632674868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 882806691161735176) (lf 1630279) (lf 1630279)) (lf 1108016365720617126)) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 95118293049477) (lf 95118293049477)) (node (lf 11208532105) (lf 9371972926716181774420) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 7453205263087864905748) (lf 6375989319) (lf 6375989319)) (lf 140203773452495)) (node (node (lf 29139004497941) (lf 1080990363735162982) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 1103512759717183496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577716375) (lf 7969885249331675054128) (lf 16577716375) (lf 16577716375)) (lf 1121531563521802424)) (node (node (lf 119309428072601) (lf 8412670146501176623132) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711622837) (lf 134704671424600) (lf 16711622837) (lf 16711622837)) (lf 17114603743) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 15100813465) (lf 9150566944242804670516) (lf 15100813465) (lf 15100813465)) (node (lf 663621) (lf 7674737322161552801800) (lf 663621) (lf 663621)) (lf 58830516477995)) (node (node (lf 1302673) (lf 1026919677798285323) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8855473103149164445786) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 972878684648833046) (lf 7584096337) (lf 7584096337)) (lf 132507057660081)) (node (node (lf 99516339626117) (lf 6641602569237720039448) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 1103473178103300116) (lf 16174686353) (lf 16174686353)) (node (lf 6510288921) (lf 7969930296323065118788) (lf 6510288921) (lf 6510288921)) (lf 140204243271870)) (node (node (lf 14698143899) (lf 9150611967044938924060) (lf 14698143899) (lf 14698143899)) (node (lf 368669) (lf 828739306377019400) (lf 368669) (lf 368669)) (lf 1585320401054597152) (lf 3391797))) (node (node (node (lf 1105927) (lf 702645113813434392) (lf 1105927) (lf 1105927)) (node (lf 8338730055520019054755) (lf 9150639001836842729524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 6493920523659648335884) (lf 15772377291) (lf 15772377291)) (lf 1071985919098699946)) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 8855473108646722584676) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 7305676353091263610912) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 100615582834835) (lf 8412724187497681911832) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 1103490770692259866) (lf 101716973625493) (lf 101716973625493)) (lf 1558297154224275482) (lf 3211529)) (node (node (lf 121506840682645) (lf 9150395803058917769260) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819308705) (lf 7305586267904576503816) (lf 12819308705) (lf 12819308705)) (lf 15504023779) (lf 3342667))) (node (node (node (lf 1138699) (lf 774704906874748956) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 9371981917422762115126) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 7305631306099873546252) (lf 14832672909) (lf 14832672909)) (lf 69826438324303)) (node (node (lf 7674638256168252833928) (lf 1035951068926492768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 1103458883646619656) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 7305793448880598712356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800631)) (node (node (lf 88520954929301) (lf 8633850931400998748188) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 1103496269055787046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810651) (lf 3162391)) (node (node (lf 6375596055) (lf 9150566939844758159404) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 7969732104954111623176) (lf 14161600707) (lf 14161600707)) (lf 1892455) (lf 3342687))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 8634103141776224976940) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 7453232278088559411208) (lf 1613893) (lf 1613893)) (lf 131407143526599)) (node (node (lf 1155211) (lf 954848888546885643) (lf 1155211) (lf 1155211)) (node (lf 10847144912193109417990) (lf 9150566961834990714964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472298791052) (lf 828755799320117260) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 132507192090799)) (node (node (lf 10134659219) (lf 1035953267681312868) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1103473177297993736) (lf 11879702695) (lf 11879702695)) (node (lf 14564352199) (lf 7969885243834116915238) (lf 14564352199) (lf 14564352199)) (lf 17114783975)) (node (node (lf 101715094462601) (lf 8043591149838238384156) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 134702523875376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810645) (lf 3326231))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 123705863954589) (lf 8265096207105371308084) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436399685) (lf 999900281473581064) (lf 5436399685) (lf 5436399685)) (lf 8121098343)) (node (node (lf 253969) (lf 1080958477897957420) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 9150666041026793046100) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 7305793440084505690132) (lf 14966989007) (lf 14966989007)) (lf 9372026984762365821102)) (node (node (lf 83418980732527781374738436) (lf 1117021359509012586) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 1103475376589717516) (lf 16174686383) (lf 16174686383)) (node (lf 1108004269683425430) (lf 936857586492899398) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16376496348)) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 1103500669115629636) (lf 12819259563) (lf 12819259563)) (lf 17114587355) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 2885984291) (lf 9150593965840568942644) (lf 2885984291) (lf 2885984291)) (node (lf 729169) (lf 7969903241739952013320) (lf 729169) (lf 729169)) (lf 13355938164155175485482)) (node (node (lf 1695883) (lf 1080962874132037643) (lf 1695883) (lf 1695883)) (node (lf 11745452195) (lf 9372026973210245202010) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353743) (lf 7969885235038023893014) (lf 132506252353743) (lf 132506252353743)) (lf 132506990543024)) (node (node (lf 7822122132367603810436) (lf 7822230218754297856024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 1103500665894404116) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 8191327255104513048646) (lf 14564368537) (lf 14564368537)) (lf 3227907)) (node (node (lf 18143888236557) (lf 9150638988642703196188) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564855) (lf 7231790284410349322248) (lf 1564855) (lf 1564855)) (lf 123710025113761) (lf 3309887))) (node (node (node (lf 1122439) (lf 1008889888475185176) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 8265096208204882935862) (lf 15369281699) (lf 15369281699)) (node (lf 15906513099) (lf 7453151215494289850380) (lf 15906513099) (lf 15906513099)) (lf 16175177957)) (node (node (lf 5436088337) (lf 1117009263874179083) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 9371999957110039068772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 972878685319921696) (lf 14698569875) (lf 14698569875)) (lf 1728691)) (node (node (lf 6715326495144419672198) (lf 9371972893730832941080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1103503965234642976) (lf 1499191) (lf 1499191)) (lf 121510733373595) (lf 3195149)) (node (node (lf 990878240020267148) (lf 9150404810258172526636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12752126112) (lf 6125012661583527231496) (lf 12752126112) (lf 12752126112)) (lf 15504007363) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 8855473077860397006892) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 8781397851398063046664) (lf 15369543875) (lf 15369543875)) (lf 135805726941351)) (node (node (lf 80999653353768227677749252) (lf 1035913685262712860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 8855446078252865290324) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 7969849200743446724620) (lf 5436465227) (lf 5436465227)) (lf 140203907735759)) (node (node (lf 10403111059) (lf 1080989264223535204) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 1103486371437723656) (lf 12819226795) (lf 12819226795)) (node (lf 16577667271) (lf 1071957877793341482) (lf 16577667271) (lf 16577667271)) (lf 16577781943)) (node (node (lf 101715631349909) (lf 8633886960198017777692) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639129) (lf 1103500667773452336) (lf 12416639129) (lf 12416639129)) (lf 69825498701915) (lf 3244315))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 9150539922645040398388) (lf 88521223381137) (lf 88521223381137)) (node (lf 5973352519) (lf 7305793433487435923464) (lf 5973352519) (lf 5973352519)) (lf 925797)) (node (node (lf 647179) (lf 819754097288069172) (lf 647179) (lf 647179)) (node (lf 101166882275492) (lf 8855446081551400173658) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714443) (lf 8191246162823429537812) (lf 16040714443) (lf 16040714443)) (lf 7584211025)) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 1103490769752735756) (lf 16174686381) (lf 16174686381)) (node (lf 6510288981) (lf 7674737351848366751806) (lf 6510288981) (lf 6510288981)) (lf 1720444884563640382)) (node (node (lf 87421711769747) (lf 8412724189696705167388) (lf 87421711769747) (lf 87421711769747)) (node (lf 12752142506) (lf 1103503967784779846) (lf 12752142506) (lf 12752142506)) (lf 9371954918371161129118) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 8855464075059188760628) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473105837752328) (lf 8191327221019652587528) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 131407411962027)) (node (node (lf 1433759) (lf 1116991672963498036) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 9371972933313251541088) (lf 3288703019) (lf 3288703019)) (node (lf 132506252353681) (lf 7453205266386399789082) (lf 132506252353681) (lf 132506252353681)) (lf 811059)) (node (node (lf 7822230220957885309060) (lf 9150404799263056248856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 1103489670912180246) (lf 12282388627) (lf 12282388627)) (lf 136904298930389) (lf 3318163)) (node (node (lf 10477894764999764770828) (lf 7822230229749414133804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325167) (lf 8191020976244990836744) (lf 17114325167) (lf 17114325167)) (lf 1013431976714764496) (lf 3227975))) (node (node (node (lf 1122313) (lf 1035911484024225803) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 8412724203990356328502) (lf 11611185285) (lf 11611185285)) (node (lf 13624713357) (lf 8781316788803793485836) (lf 13624713357) (lf 13624713357)) (lf 15906676909)) (node (node (lf 11879456909) (lf 1035947767908483083) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 9150639029324633423974) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 7674728328156437577760) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007253)) (node (node (lf 48929945346069) (lf 6641602571436743295004) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578662) (lf 1103489671851704356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 999920078253867210) (lf 3244303)) (node (node (lf 2214846487) (lf 8486457131592242069548) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 6125039683181291503624) (lf 5033730115) (lf 5033730115)) (lf 1876069) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 9150666019036560490540) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 8191120055436793167880) (lf 15369543813) (lf 15369543813)) (lf 1108016365720846502)) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 8634103163766457532500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 5903651739295679725588) (lf 5302214727) (lf 5302214727)) (lf 131407411994799)) (node (node (lf 14161240211) (lf 1053968765970890854) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1103496267042521096) (lf 16040583343) (lf 16040583343)) (node (lf 14161600663) (lf 909828291610361904) (lf 14161600663) (lf 14161600663)) (lf 136905708437720)) (node (node (lf 119309428007061) (lf 9150404801462079504412) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 134703463465030) (lf 12416622745) (lf 12416622745)) (lf 15101321435) (lf 3211553))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 8486484157588052852788) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973270537) (lf 8191237149027105013768) (lf 5973270537) (lf 5973270537)) (lf 1925227)) (node (node (lf 81605370723245044590002182) (lf 981883684142137396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882259080) (lf 8855464095949909688410) (lf 101166882259080) (lf 101166882259080)) (node (lf 1712209) (lf 882806692101259286) (lf 1712209) (lf 1712209)) (lf 1657386792661942320)) (node (node (lf 99516339658901) (lf 6641530511643681980440) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450129) (lf 1103464382010146836) (lf 1450129) (lf 1450129)) (node (lf 5973385241) (lf 7969885260326791331908) (lf 5973385241) (lf 5973385241)) (lf 140204310388927)) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465551409306) (lf 1103512765085892696) (lf 104465551409306) (lf 104465551409306)) (lf 53332287299617) (lf 3211569))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 8855473082258443518004) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 6051198665889813790732) (lf 14698537163) (lf 14698537163)) (lf 1071986469458690218)) (node (node (lf 1187857) (lf 1035927979182309430) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 9150639026026098540640) (lf 3288703013) (lf 3288703013)) (node (lf 1745107) (lf 7969930273233320935450) (lf 1745107) (lf 1745107)) (lf 2007267)) (node (node (lf 10256524826167014998022) (lf 8412697165899917639704) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557072917) (lf 1103475377529241626) (lf 3557072917) (lf 3557072917)) (lf 1794139) (lf 3547567)) (node (node (lf 86322065875085) (lf 8486313016404165951532) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 6272568599774962565128) (lf 17114325151) (lf 17114325151)) (lf 1859683) (lf 3408201))) (node (node (node (lf 10268778629) (lf 1116976278524854283) (lf 10268778629) (lf 10268778629)) (node (lf 15369281669) (lf 9150611981338590085174) (lf 15369281669) (lf 15369281669)) (node (lf 14027366541) (lf 6272586616372495335436) (lf 14027366541) (lf 14027366541)) (lf 69826572574827)) (node (node (lf 11879587985) (lf 1026943869403299936) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 9372026982006338224234) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 828755800930730020) (lf 121510599237829) (lf 121510599237829)) (lf 8121147495)) (node (node (lf 18143619751945) (lf 8264916049926136627228) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 1103503965503078436) (lf 101717107859607) (lf 101717107859607)) (lf 999919527894007962) (lf 3178773)) (node (node (lf 4228112411) (lf 8412697176895033917484) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 7674566185375712411656) (lf 14161584323) (lf 14161584323)) (lf 1099008066820260004) (lf 3211615)))) (node (node (node (node (lf 1138823) (lf 3260783) (lf 1138823) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 8412535051706494795828) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106338197510) (lf 891813890416492552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870067985174806694)) (node (node (lf 10537246853) (lf 1026915282369413164) (lf 10537246853) (lf 10537246853)) (node (lf 12416589991) (lf 8855473099850629562452) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 7969714097152671875092) (lf 7449731143) (lf 7449731143)) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 1117019160485757030) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369155862660497424) (lf 1103463281961631756) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16577519767) (lf 891820490707484740) (lf 16577519767) (lf 16577519767)) (lf 136905573990584)) (node (node (lf 119309428007049) (lf 8634031075386093895708) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515673) (lf 134705074077790) (lf 1515673) (lf 1515673)) (lf 15101321375) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 15100813457) (lf 8412724202890844700724) (lf 15100813457) (lf 15100813457)) (node (lf 5436383241) (lf 7969885227341442498568) (lf 5436383241) (lf 5436383241)) (lf 1630363545429098570)) (node (node (lf 1433745) (lf 1026919680415924276) (lf 1433745) (lf 1433745)) (node (lf 10994736874783047434250) (lf 9150621008329054142554) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223377) (lf 7305793441184017317910) (lf 6510223377) (lf 6510223377)) (lf 132507124990160)) (node (node (lf 117108525670533) (lf 7822194189957278826520) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 1103478675661520916) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 8191291225207982391364) (lf 66526963769369) (lf 66526963769369)) (lf 140204243140798)) (node (node (lf 14698111123) (lf 9371972895929856196636) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 7305541231908302716936) (lf 1564735) (lf 1564735)) (lf 123710025212121) (lf 3522869))) (node (node (node (lf 73735) (lf 702645106632753163) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 9371999930721760002100) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 828743704692031500) (lf 129207314768067) (lf 129207314768067)) (lf 16175177963)) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 9150621013826612281444) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 7305703374689027883040) (lf 1794259) (lf 1794259)) (lf 2023635)) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 1103492969715548186) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1558297154224209946) (lf 3227913)) (node (node (lf 121506840682637) (lf 9371756731943835041836) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819243169) (lf 7453160220494521352200) (lf 12819243169) (lf 12819243169)) (lf 15772459235) (lf 3342673))) (node (node (node (lf 106507) (lf 810733703893778460) (lf 106507) (lf 106507)) (node (lf 30239724199971) (lf 9150639002936354357302) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906414733) (lf 7453205258689818394636) (lf 15906414733) (lf 15906414733)) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 1080987064931844192) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 1103463281693196296) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 7674728330355460833316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114800375)) (node (node (lf 101715094462613) (lf 8855211860285916020764) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 1103503965637296166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853149) (lf 3211543)) (node (node (lf 6375858207) (lf 8412724198492798189612) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 6272640657369000624136) (lf 15235342531) (lf 15235342531)) (lf 7449927751) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p25471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7641087f88f3720843cd4745908a1d123a5c8450f391b4e41986d280271d2c00947478e8e004a3a2c7450025087606f805f043939260318e489bef04140308df69b6b022c6da4db1811636c238ec6eb0e39042e02b810a9ad703d46b54d7981f235e22fbc6ed0bed0d8e37883629ab301ac6ac429780d60a5a164c08b059113fe37784fe884b01b4212416780d2059a052c087014917d637685f48bf71bb42fd45f98dda17e2281c6ef0a0513f637784fc8a031bbc28043618de20d821b2c6f106c90d7e378835e8e371bac38d4d538112354a0e0c089038139be3808dc09b231bc46c84e6d809e360a6a6c06b1a99386623d87269be319b4393418380d2080c0c18166843b08740394c9d840601a40be8df098ff17ac019476f81c21dba0c0c069040606040b341c798fe071c0e28c6698ff31fc0e48c9c9c070bd4072831a8f5f380c3d740eb83ee018c1b68e188093012403380ea9cd7008401784249cd317342684e67840e17141204e659bfa1f126f2c5af0fbb137c2ba47c78cca0ba23d2c7fb0f8d0f1617f81f71bca0f143d288350f891ea63e487dc8f17210c3c5474d80261d343d44e63811208347294e61805e006420d4e5f8406035272ec04f1ac9396e18886aa850b018c142477181e201ee033807a816f1dc405b4e5980c60db46fc4e5781f6395625280d49ca703ec728c4a701a9384e70980929c9f0c9406a4e4d8b8a149a725c0830e911f7e3ef82209bf337e405b4e4985f23792723c0fb1c891f363e687d9908a1f62722c08b060a035219ac33501a9118604684609c8701ac18380d49c7f07dc0408e3e9c830db46f74e3f820a0db43a44e3d806e024a3d8c75f0f6138ee26680d48eeb1dd405b4e398e560f1271bc05f02e2055a3b6c76d016d379e19c83e6908f379c142482f908e20bc3694e3380be38ca71ac75f0f7138ce01d80729c6305c406f82f31bdd38be02f8de09bdf017c70487fb0f520a0c00680051bdd382602f87630f0a38226fccdf9050d38b602f817102b11e3e6fe878e8f671fec3d947d58f921f52709ce13016d38ae18586be843b1e0410e4e298ebe1da270cc10502a90aee04182ba8fbf37f43cc476b8f661fec3b542df810e03bc16f8e188ea31d443ef474d8ff61d32713c4d50a7237723aac7550fd1389642687ef908e1fba41dc83d10751dce3b980b68fc7211c3f14e2385320dfa425c23907cd076e07681da9093212c4248dd49c4312a406a4e1f896a16ba415c0bd018620aa3d6c8430f59386e41a87a48f031e643afc8350ebd1dbe0318e1a8e93018405b876f0e921e040ad4e1d8f5e380c18e4e1b807201ca3b3c8450ecd378e6f1831c9c33014c0524e17908a1eba6fccdf90f49385611c83e89c1b018c7064e138eda210c3b24e1181ba0b6418e4751816e1d443ba4e0f8ede02da3e7c8350f9d383612482849c170fc420f418d80960632704c07300060552703c08f063638163b38e03908a1eda700c08d1bff128c06a4dfb9bf602da3ddc7bb016d37f641a87809bf71e046fcc8350edd1eee3b88d9302a91d3e3a787ba83b7021c0ed882a8efb210c3be4df580c237d26f0c073016e37843ad479190421e426fbc1f502a91e8642187a08f1b21143c64df5820a37ce05b876f0e921e040ab4df1820e059a3c1c78310421e9a6f7c15500e637b63be88430eb51de642287789bd71d3c3d44de9909a205642388149bcf1ea405b874f0ee5379612482829bc702dc3da8de190861db2415c05101491d4e3a9882a81d703ac03d4ddf84ea368a3e1c6890e791d5e3ab87c284af095412b86e89b67162c6d94ddd89de376e3f487150eab1d5441f47598eb221226ecc21b0b75375e0b183829bab1bd439847bd908e1ef23acc759106e1c5238cc6eb0e31374e6e585ba9ba31bd438a424f849e00ca6e7c7e509dd373637e87308f83212c3e04dcb8fc6211c4004dc98dde135c2a38589027213fa6e3c5310e293716377834502760d826e1c57d0e4d370637583a10e3520c641886d28fcb20f43f24dbf822e04543744dbd8fc21fb642587ec9b7708e42ea4db987620ecc1a882c89b6f0cf419480d49b6b096c18882c89b6708d404c81e49b630c341644daf8b7236b641d883d100536ae1d883b50116093418782c89b530f341d84da78a36144c08c410b86b6042c0a24da5811a12ac1fd84609b471bc41ca835e9b4305f408381449b3f367c6258431187d367e22384351879367618e8d9b8f42210c3da4d99818203441204d8d9b1a149a6cbc06d0e1a10920c6c06701e2063403d4d958fa2364e41087829b230d141af4d8f81160ed26c6c2070e1216ba128c0c7019a00ca127c24f04a21ba2291c70d0a4601b425584248e2f1c0c38b4d8b833a15526c4c6bf0d8e0c2c6c3c4b501a9361636e86e30a491c76380871c9b0703c4033819b00f536060c885549aff041c0a34d7d8b06122a6bdc6710e4d1c7e375871e9af3171c6bbc4a709a135d618586a88a5314a436f85229ae717043934d718a4a148c3868d6f894a35b603683f3084935ae25284d09ad3081c2e384a70b5d359e03384a50849359603380f500f5358e37c853f0e2935862c587269017211c4054d5f8db235763388d5b8b061c9a6acc6111a99355e39788371aab212c4244d53822e07026a8c6f90e29353e26d84dd00653536129830d052d) (q (ReplayFast.packedGroup 6 0x22444508c8103722d6c2b88b2107960f242cc809701a9376e37887269b5b0b141da4cd589be13d447d85791db6249437a80850106198c48a86770c86204c428872d0b1a15c431689090cde3bfc4504c93912223040a088e2991f2454321c6770c8532262ef865499030efc2bc81b90762202636d87268d5f08e41f244f58d5e238c298811b1e26046c27a86af11c614c44048f1f11de021404185b90b1a320441c87e3102a13bc3668645122a32162be845d0add320676d89250d5e238c63ac5311ba1202678f84df11dd1abe26b86af1012224410d8cd490571c440b185470a49202627a8edb124a1bd42c4813910de14fc38a883f100a16e42c6858f1e2a23ba357c4f502363b6c49286f5010201fc35781cf112204e4437853f0b7a36b438a46af8f2a202429d85bc89eb376c47184f50a7e21bc6e4813b1e02224227acddb11c61bbc42c807d00fe020c21e8c9311de1abc2c685b509ea15ec26c85710ade016427d83f5021200cc2378c891902096412d82530dd232141d58711191e235464e836d18e913d625b885900fa0204042807f0106161c41584f50ae215bc08484bd0c62246c4848669091611642fa80511df3178c01946af896e3b6c49286f50e2a20e441b88151aaa1cb433986af12363b3c35f4cd587763be2649cedb124a1bd404080850b1e3b542af482b9a2234ec6498cd509fa01440eb856d1a9e354c161882a9e4723bc790c58f0abd1586040808509a613642b04ddb823614c46ed843d09e5376e76d89250dea376a78fc081010a3b2426a8dcf9b9e1fc278ec64512293c6e19c83e89e3315f46f8c6ed1be13c5e2bf8f15837215c2789c80110061f8c41d84ef0d961c52788c13f0a013c3e2f185e100653c3629884ef09da046c2038f0b83d2122c10b84b70b793c262c188fa9e0f02140418642866b0c8c19a4f058daa1c9a2b0c56111dd3c0e34880d49e030eec4604237846e089c06a4eff877a06e44484efd9076354277dc7090e7d3be6437813b11813bde04080850af21604779c8ef1d92238a776c2c50cad3b6e76d8081010a3bb448a8ef30e4e1bc437786db0dda2304471890907763b74448881b1b521fd40dc8ec911dd3bce3848081010a3bcc40d87f50afa23bc2af858d1deb0f3439f4ef39dda245438480850106190c3398ef1879a1cf2776ceed1db60f3439386f10db623041dc88a11ddf0b141d74eed879a162c4488eeb877a0eec45088c1058a3ba61a283ae9dcf0ccc3614edb9db63b96334891a9dc709341644ee18cc619b448a8edd12113b7e1ca8d909dbb02140418ecc9db71ab438486710cc622841dc88c1068a0f3439f873d075e0c4425a86a49db320ec40b4ed786560f8a76ac7f11da720ec38a4ed1894e133c06a4ecf810a020c333865f12122454766c5d90c893b2e0a084fe9d9313542b04ec780c61f4c3e78deb1c1e00241424ec5810a126c3b64e518afa15d26bec46107ea35f26cac20701f23942416c061105a36540ad4ec38efa1d921e0c2f507813b062f286549d7f0bd43b987a507813af62c281e89d77169426f856e9d7319c424445698ad2354a75bc1fb06da0552746c6611d190af6166824705793ad62e4872698ff1aec26845ed8bda31fa759c6070c1a1ba2758c5871d5f1bbc39343ff8b121c9a1fec3ff07fa1ba2075c36d01d61e0c14141df83be1c9a756c4a508493aae26b84fc9d531a3c39d4ea78e12167439f4ea58422059a751c6630cb53a862ef85f49d3f197c74ec6850cb1397e0348e5e8d7b1af43934e9b81b200dc0394e998cd21c9a74bc3cb01a93a5618482131ca53a4e3348d609b0f084c6c34e918d521a9c2f2865a9d1f17f42124797843e02443b387969d0712d47414d87862e361a746c5df0cb53a2e3bd87689d131e0c1434e878cbe196a3c0c781043d3a0e39c8e828ed70b543b54c958c06325272bce570eb53a1637587269b3b0bcc30086b11b3a0a12741c3170d513a06016827a9cff04bc13280328357055c3c781aa9cf739ec3bb42e385c61c9a73ec5870e4d35b62598d6c9cf71df40ab4e7988fe1c9a026c04d00f539de384873a9c3b12cc06a42bd85e2387415e4e758cc61c9a739c10503da1d943c581a89ce31d7c0394e578efa208271fc3f308351ec63d880728ed70104123808f0ed60af271ecdfd02ad0fe66f6807287ef0fe41fb86e89c6f01cc6f68df69c631c242ce873a9c2713942ba4e0b829616240f24e078f4e37e66c9815a870b05c46fb437d86fa1b841c24d8f820a056a423c07f1c0d211603f8e129087018c423483d80c637e241ac04b00f5148e2918524878b018c1e2483385ea0c7a418c2ff1c7d20b624c8e0a8e2f1bac38b48258112363a411c06d1cad20860f78e36903307bc718480d80fe38f2039c05f00e506a604081a88507018c141409380fe024a15ec083057906ae04081aa835b02040d6408f80fe023a22ac08508a9107e032841e8513018c144428780c60a1a0adc06102b5055e030815682b301840ac415580c20552229c08508a5024603f8090857f020c15f4807907a20c23e5c83d10191d1e41a87468f3f20d43cf477b906a1dea3b6c8430ed91efe3e587be8f2b1f2c3ca47898f961e22402c80710091fd640387f48fd3201c3f44813905a2062407c82d101d1f263e488248ffb1f2440947fb8f921ff23fcc7fb1045) (ReplayFast.packedGroup 6 0x3e5603081fd0ee53e4e07681d301493e4617c82889ee707ec0ad4ebb8afa115c75d41ab83ea04140e2816b03553d4611f84cb0ba50de62ce8e311d4e150c7b28f511ee6173c64e837909ae1bbc29084fd1ade181c3744f8f89963e3611b8f869f17204c3f94939871a0f92442c8851f1624e4090899c9f1704740918952910b25244c5811f1451218642e88630246218243fcf8b10fe04844424f8b823e04744584f898d121c1c39d47eb89ae1efe38886e88d9f102c27987e70fd6203c3df85f30d9e0d627c3c5850ba53e0e10289248d9b163c7c186cd0d9618fc7c2cde90e593e0e2c787950ab53e061d087188ab7163c2ad4f7f8ce2028c1744f7d818e0314046808b0dba1c0437f8f6a8f871c1c3e14f7b919e048c44c4c8785b2321a7bcc11b09dd3dde38187189eeb1c0438c4f638b063d8a7b9c4d70b3a1c242924f71847a0fa27b4c08d01163a34043802b002e198c7b44e9d8cbe3a727b7c6d30fd213b27b6c3390d8d3dae32d865d0cbe1aa27b1c6691ec53da620d84889ecf09c41724f53810e022c1998f529ec3021c0448f609ecb16042a18b5a9ec7023404384c9090d3d862c2823903c93d7e37c8e269ebb14cc7adc4d509dd3d6604680890af63d62705c087004e005c0448e0b03c13d6626c85749eaf1c940f24f558b1a15727a9c66b05d11d5e04580870ead3a76046808b1d391d5e19582e886e31be41b887150eae21027a8c59d0ba13d3e26884869e9b163c2ae47dd811a02243ee4f4b84620f927a4c807109d3d1e381854d0e35096612c825b0dd13d16374825b07693d0e04182f10ee53d0624d83f10c0a107a79fc08509321db279ec2ff03fe383a2c9c5b30b253cee37d872e9e7303dc79bc20501a93cd607b820701a93cce33486c09093212441b4f2d89aa157277bc0691ded3c5626f8f149d97135c7654f238bb217ca784c92501aa02241da4df38e0637ca0bacc6b02ea314277bc06d0a513bae07c80ed18d13b8616682ba9db715642294e1380ae052a6fdc611052d37ce2a48dc096af18ec15f492581160c3c06a49219b4a246e3318656922b04040828c52921301846f948ef85a2238e12482ba91ab016c01948c1818202fc39c86a691430cc4338809b05d11ebe178831b0f5e0aea448c4ab16ad21be0f78dfb02b121662dc88010fc610ac279481d8c820efc15c83ae8f2b1fd442987f3102619dc31f871f8d921cb2325c3c706960eba27ac58b014607a21ccc3e91d2a1752170c5bb100a214a09bc13707360d8213cc5810e4d09a62c084fc829f137c2b84149829e00640a441cf80fe020476d892509ea2484325889104f22074409879510a20ef41dd88a111820e641a28d9106c2046c0e7821707ca0fa41df83c705c20ccc46a826912361bf448a86770e5d09e6770864b112213d449083bd077609a445088c1122a0e641a28edd06be09e448442698c96224427a892110b201f41de83bb114223041cc8eeb068a0b141b0835f07960ed402b8269021200cc0e085eb08be196a325c71f0c9623bc27a892110de1514471486f8a5a13d44908f1f0e06153443781211182324e1cc87188c9713d449086eb0afe1c9c3388c930afe13d4490885900fa22841dc88c1073204bc09e81b9068a36441da824d1b56192c7098032992715fc27a89210dd6324c3934c8f8cbe1c9a5abc3fb08491c7e38f8b570b0e238a38fcc8f09ea24841dc88c107321c7a779c66f0e4d323e4508671191d3b3e33386c6992719c479688a0991f13d4742892096af3c24040808516ae3b246474b5796ae323e2be88ee96af1fc43f2852f0e4a13d449084d509da101c20589090bea1b746e048fb8b0e2d6a2ccc58f0b7515862bd84d909fd13d627a8839192513d62b08909102a13d476e891489eb20546478ecf0fde020404284f511f63bdc39386d90dde166477944f5902a323c7678f230fde13d476d89250102021479088ef1e5a22845ab87269e630d141da4b578102020c37888c10776224416281b916ad3c8e3f78edb124a0204042857d1e45323e2b089090c5a246a2b0cc93107220542b08edb124a021404186670cc2323c48d4561992620e43f7856111f63bdc78ec6ed0e4d158678e8407010a324c41c87ef010213d42b088e31d9223bc3368531107e20142be8f2d11423c2c44883bb118209e4797c34506c53c2e0518f0a9e5b0ee41de88c111220d140dc836103c60f741d84f1d810a324c41c87ef010213d42b088e31d9223bc3368531106e355440a87e31db6249404184ed09a61b347728f1c9e5715f40518f298372079a772c57d0dea177c22e856f1dca1952793c6730e59158676d8925010202142b08f2111de15ec792c4130a01324e76d89250dea324c47d853b0e293c4e0b18f018e2214aa77fc3390d813b96339858d0e59324e76d89250dea324c38a4cd590261912649c4f50a5a14d4471858116b7135c27f4b218e22058c1c044f589ea23ec5ad8b2111220eec4608c818de2356a590cb5b164223bc27a88fb0236161439386ef11c614d478f4b5b96b6246c64988a1077a0ee44488c811181324e337862d1211320659088ef0236050409b88e310de14e478f4b5b964223bc04080851d9e19ac40d88a10fea0ef41dc8ec919252c865908cd51dc92c8626f84f511f615e439385998af2216403e808100fe1bc446083bb0772))) (q (ReplayFast.packedGroup 6 0x339420d8cef1e3932be47b8139029a33a42e1806d004a00546578d4319cb3f346904caf829a23dc09c8ce90b86171467285bf195e150c06f806d00d2008400a814b028e1bc41ae81c30e4e33bc67f8433197e33c467e4cff81be01a46608cff19e307bc3c04cef804a0054336841a99cb01b4012801519de395c672843319c533be676843319dd33a601280151a0639f42198cf119d2350e27d8d3f9a86106a674c197032233a2678cd3f0b9a33c273ec06d004a005469c8d2b1caf13ec20d81971a8719b46914d03995e01b40348021002a037c21c8d391a56332427d819703de052c0a3835d03861e046814d2d804a00546f8841a8f031e047194caf804a008400a8169195e13ec20d8147197b1bb43368d60995f01b40348caf086634e465f85c51fd532be6578d3f198217140b88cee995f170c2e68cc302e233c260ec42b183930962158c34979f1c447db48f7827223da47cc44b089a350a0a6c14d00da019c5e488f9089632aa47cc139029a23e25a2c58709ae140247cc06700da2f24657844d195a170c47bcfcb120218ac47b414d8872053230ece571c6505367e5806700d62f0c5e78139029a1874480860311ef18c447c84bf11ed187603480670c3a152c0d0414d886a019c5e68b450b8605325a2c067179a2d140a6461d8b8a171c5e6842f179505367ec8bca8273019c2d881ab0c3a3f2c09c814d17962f345a28067179a01ac5e18bcf00da2f2401280150a8e142c2158603178e106c7d88fb8968b3f040338aff19792166483891e829b04e42d88fcb0c3a06ac0368067029a30f460f8fc11a5a30fa09cc5b11f960334064806d00d214b429d852f11ca14a47ee85af027215820a6cfcb0272053227cc6731dfd05360d5861d029a21646128fcb00ce2d147f2855509f232e47e08eae97fb10ac61c4b4580ce00846258b1917fa3f041ae8e7d1c252166612861d03563f2c06680bb00d6019c0cb8c4b189e302c268842b0c0630d42318c47168a247c42c890708262382612c0670c3a06ac612806b1802009400a842b0c06307427d841b097e3ee642c88e09f6b21d438a862b0de621b43188fb8829b18740a64ce18bba17da0a6cce11f82097c035806705663f2c0a68d2d832e15543778fc2920f18ac3188906829b019c0a68727086a2c620a6c021002a161c2c5814d1a4534a637186dd0a4d348e01080150296051c673c6f11ac1338603680671b3e019c0d58c231f963f9465cc42b1865225617f8e40827314ec297853d11ca21d409d813911960eec44a461d8c3a32e40d5806d087211342228ce7175a34dc6708d4299cf3f2c0368fe5032e2e8c69a8fc50aa905361cd814c997b39f42aa461d887218725a2c3f1092e033406485fd1f7a16bc2ab87cd8f9a107a30ec1ab00da32ac5a28fc1088a3eec65346198c3a1b7430c4cb980da32e421c8ca2997332e467381911979339e0d5806d19ce2e746948d2d085a3f047dd8d2299cf01b40d584370886349c5cb8d1f19c33f047dd4cbd9f9601b47f84cb99f9601a465c81690a7a3ed42168cbd0aaa13ec65b817119c132f665e817119cd3fc62aa84fb1fdf111421c8d1e997306ac21c806d00d2349c65c8ce301be3fbc66881051042364c3b08073006e00f464584771a3d3fbe7e0806d172e3f8c06680bb09a201b40358b9700ce15f47f6c6bd056906ae0368067086206ac666c44b183d23660e688d898f331e466681c918f931e60e681c518f106ae22581aa9fd705c46764c9b80da01a465a816d19353c9601c810107f30fe4410485b89ae161c79244bf8e1a3ec20e8c6f50e5906ae2188fcb00da019c0d5852d0a7614bc29e85b711ca21d45fa8587031e2d6a0d5c4bd0862019c0368c4110b612e425f8c3f03a205a40cb819d17922fd4033806d00d22f740f7810100d6301406680c912120c0417c82ff1886304c61487390b5e155c1d581ab17d9216e033806d16260214040885b18762fb4334856b1fc50746036843100ce01ac602806917ba12e425f80c901763fac5fa824107ba30a40fd836d05fe20c45f681d303a22efc5e4807f02021d227f5cfcb00da10c40338c3f0aaa01a45ee843d185e3f945e4816b10ea18c4209886a9fd319c4051848a9fcf09147d44fe5832e13ec2aa4fbd8e0e3ef23e6c7cd08a537d60fa8df49fc703240108fe19ac207027efc6e70a553f763848fc69d1715ec39348d981223a2c09348d391b2234a7edc06d00ce10c460f4fd980da019c2188bc89faf01b4034806708622f727eac6670be93f4e19983e89fa315f46ed4fcf80da3f3c219843f194d3f3e03680671792109c5e348d9897a23627e6c433087e347a1c8c70507221c627e5c7031f013f2609084f2850338cc3ad82810ed93f1e036806909ae149a703ce070511223e6b0888e997705b465d4fc59f823f0e27c87269f83033405d866909a13efe1ce814a9f7b01b403586890c393eee23987269f733ec4435487f879a0f9a430c87f10c13ede1a583869f6b01b403480671972307c0b88ce29f671bfc38c4fb180da01ac7d7c5dd0c353eb6693842d1a410f060f883c09f5737b40ac4fa985e6210a7d3c34b07613e961228fa386020a12128c25108493e8625984249f3f179432e4f9d8d2a179430a4f9b818202fc39c86aa9f3335840524f978ab206b271cc1ff060638e26c7c1f51b1d) (q (ReplayFast.packedGroup 6 0x32c02e80150046070c27a818f177e11dc2348c2f1876011c1f78125039202140098355182609141648bfb1d4209ea0e4c08304921d120c7c03f0273036c048412780da019c0478c3f00d22f740808b13024e04e40c78c3d1f8235820c7c06700da01a45ee83dd185207ec0358c0507c2306c179836d02b61e143d283c30e52049c074818f0e9220c403f8bed03a62efa0c7c06700da2c4c06680c9092612e424784bb188230ec47f85af02df158c74c413980da019c0478c3f0b9a01a45ee8101024e16142a1806700da2c4c0c74127833a01ac0368067180a01a45ee80c90176399c1208c4107c20f742e681fd183630a461e82f301d20db42498749179e2152047c06700da032405d808f09d214bc2758535185e04e40b781270b0609041d1890082df019c036806917ba05bc296811b019200840d081c910ce2fb429485970381049e67781268273023c274806d00ce13ac6178cef0b16049e033806d0271023e033806d00d22f740b7852d0236032401086bb011e2efc0938bed038207640e981a116b6218a093c06700da01a45ee816f02361aec0478bbf162602ec00a8127014a19c4393806d00ce11e423e8c3d087630ba0e4c06700da01a45ee816f0a5a046c5fa81a1038a2172093c06700da01a45ee816f020207d40ab877f0ef2023c5df852d0236070c0938047185e07240d088630b122d6a0e4c47f00ce01b458981de811f019c036806917ba04040478bed03ea39ec0e4408f807e019c036806917ba04040358c05019200840e081c3024e1ddc3bd877d0ed23adc0ab8c29014e0eac047885918251aee296806d00d2158429485971f9613e646f853b11c9072601f81c9024d063e6578466829b07343cb413996261c9a021c06d00ce04e467e814d10e6010c4758fc11796347c0c78bc51791063e68f8fc1019a02ec268806b00d2019c24e842b178e300c5ed818f03fa2fcc67f8c190d7613e45fe4cff8c060bcc0728ec7083e002c0088fa8978b065c5e24cb9968a15525e5c873029a0e760368067073923ae0a6887308cf01b40338cb911d630ba021c873029a33f403680670086119c6178bf50b9a23ae21e8c3c88cf019c2158bf30b9a32e2021c873029a01b40338043073b307460f404399fe21cc0a68cfd0272347c5e5839d00da019c61788eb177e010c06d81f3042e163423385d291d7085c2c68e190ba5211670c8bbe88cf1c9c065806d00ce017401186710cc6119c1648c3b1826126417c884510b30b4416a8c1b054a2fea1ceccfd0a8605344398067073a10ac5e3439d99fe053467e81390b1a008400a819702960d74301839d11d617e442c8d2380da01ac386861a9797008400a85c90b0216145e58197028d3486034806717b6109c5f04cb9886232e25e5c0671f9e2f2a68fc0670042005437886ef15fe065c0a54d0380d2019c680c42b17b533fe439814d00da01ac0338c050856300a439c44510e533462c5850099570db440c4ca78eb601ca049c2d9012532962e68fc090e710e40a6806d10e6328e2258d3490e701b40a684391a3e33f465388731f8201b40cb8ba3178b3f0c691487380da053421c8d1f19fa329c0cb8069197e008400a85cd19da05c43c088750a9e3efa3c0c62b0c6618c4436887310d61d5633387518bba17d20c7c18f0e4d064627b8754829b053467e81910ea21e0421c80670b7e33245e5475188621e02260c75109811e0603680670f022f14655844b179131363fd859097d709141414bc5829a064467e48eb80da01a437186dd0a551e062398bc48323065c3c0414d8b7e06440a688ea978b11d43aa48eb99fa01b403388eb09f62f146518433194923ae0c88d2c8eab16fc39341918b7e33f409c806d0e4a13dc2c184730afa11ac7f187550872328c6938d2519a231342ac819111d616d4671475580ce1c9427b85bf0afa3f8c23584730b06308c5e28c2117d631342ac819111d616d45f841dd8eaa13b20c7c0c9017607740c7824099fb04e42c68ef699eb03841798ce98eda24243ad800300e533960338b190e4d32c62198cb091ef01b403384391b3d1546222844d1a6d04e62a88439027117061248842827304e42a8806d11f223dc09c855119ca01b42e08ce9175a11140a68d3699e30be47064ce9889a1542672c06d1a8e2ebc22184491a723514664c4730299313e0fd8e408aa304e403680670aa2367a626c025002a34fa612c66b0e4d154609c806d00ce15446268c25187d31362a8806d00ce10d42208c2e986f2c6421a8b128aa323dc09c855108ea16fc6b94c278dfe37022dfc025002a1bbc376841a8aa301b40338c4f188210bc2148c4d186e11cc033806d1882313c2148c37085e313458d814d88ea1c9a09cc8f7029a01b40338025002a04e42a885c3184e31040cb842b0b7d1e0627d87808b7f350c61b4551829a04e42df8550995f33bc39347819a4613ec67745bf80ce009400a8431085630cc72b8c228aa304e40a6806d00ce009400a8c3d183e065c21e8d43185d04e647b814d027215442a185be8b8b119c39345bf885a10fc203806d00d216fc2e185cd0b9234ac6648cf5175e065c0b888630e4e102c336886a8b7f01b40348021002a3eb46a28cc5032e17140a5814719e60d740e180df02e207bc3c08d008aa323dc0a6813900da009400a8ce90b8616fc65781970aa2) (ReplayFast.packedGroup 6 0x77427480470a5a140c4338fb5031e20fa0eec27f008e010c08d816b03ba16c47e5855510ea216c318886a83bb010c0b5827f008e219c2a4804302d609fc43381ef080e011c29681010026009400a88750a06106c43181570f0e1fec2ce85510e2a12740ee85908b3b1bcc37b8fb110d9154613f8047008605ac43a850310c6101c296801300da01ac38a8839106e1f8c6aa855110f61cb433986190bfe21b22a8c06d00d21c242ce852b09a613b2281c04302363d9227cc7590e5913ae01f814c89d310c400944bb8b7e356a23fc56b038110ee036806907831b6436a852a85bb07bc16e439d8f0a0aee3d283c084ff0e7c16b421f88562fca0eec4d503b9011e0ef8046831f20142de4047808e10d4009405d91f63f2c27c852f0a6a2402023c0430202004c03382bb043e2fe40f7805d0922125c6258157188e1dfc2318767186a011c09284691781017615d80670086087c5fc806b1816004c02e818f085630d42318477188e2f041f8827e831f019c021811b00d206845fc8c4b031e219c2c185d485bb0394484421f802623dc0338b1900d6302c16b804305ba3f041ee8c2d043e1c9c1b6838f072e08c42c388d11106048c45742bb80ce2c6416b8013008605a40b58bf9073a30d42138c4b0236087c2e585030575087e06480bb1f82087a1cec067008605ac5fc8169163201ac60582d70236032405d839d189610ec12083dd185a0db46b0806b00d21c94677866909fe234c36f86e7070d10ee2c18043023633945ad8cee873b019c58c8cc885af010c16b8067002601a41ce8bd9169a10b42198cb7199232ea1cec04305ae05b41ce806705ae010c0b68b0d199210ec61144799eca33ba21dc2d7008605b47ed43f988fa39e216bc06703be0b5c7ed8c2285af019c0ef8013183a019c0ef806b161a033405d847305ae3fb4268427f807e01fc08081ef024a036c3b487651bfa1d1c3b6827f02a90b5e021806703be11dc5de803f00d22f6408082d717e207bc0928e3d0ed10b5e2e682dc83bf10e400941c983de02460808156811f07f40ab401380da004c0478fef002601b40478b9708963324693408f811e004c03683e1012207242268d1c8393024404780430392004a0ecc2d704c507260e4844d02da0f740ef41c980da01a42268cc6812302442df80430026023c0ce83e1039205b41ee81c900da01ac2258d051a3634bc17980e1189d0726036806903910246047801300da02442a8819d03b10b762e38ef6857708f411c839510c1067606480bb033a32942e6821f9ac209020efc0e100da01ac0348cc71a0e34c41798c4e83b3111465141d3854a17da048c06d0b7e049a047c013008601b40478ce303b2337c048806d03bd0246036803918fa036410f81d30ed202420e9c06d18fa036408d8c9b03a5087e0368c7d01b201a465a806b19b6046c64d803918f2087c67581fb1129087e03683ab19ba087c16a82a519b1087e035806d19b6092417c80d90f620aea0ecc04300da01a40478cb5020201ac66d811b0026326c3b782f30eb61eb43be8eb719d6076410f8c7d18f20eac4778cdc843f010c009808f00da07640e1811b193601ac66d876f0ec61d3c17980e10176005405282cb0635077e225844519e611dc67641d980da046c64d806b19b61dbc3ae876701c200e42258cf303b2111467641d980da11dc0488c7c8393112c662408f8392023a0c7c5b1031d023e0478013008601a40368cc5020205dc06f803907f107262258012838b15f424341ab831e222a047c08f03de004c021806900da05dc06f8039088a32fc03984770eba31cc3b38124811f004c021817701be00e4064806d0042023c7e081ab038a1c9c2c5857d08e6070463c84450391074e01c8e70839301b40348c91197e334c7398124838b046c03680690dda1c8c2df8b5117462cbc0f48101039a2364205888c83573f04036847708f21c9c093c4451745023e009804302ee037c01c8127011d04e62e48e18824f39c43cc408f8b62004c021817701be087c06481c3004201b40218013011e31e40e08579039a049c23a84451921049e0368b2f0e4d023e0e281c300da0324010858308ee023c0e0812717463862093c4690b0601b422181270db22eb42e1856e824f160c70c408f80da2d7470c401380da019c02180691626307c5ee8101011e30fc0938bf502d607bc0ab8dfd0f32004c09c8c3d0b9206ac06d8844835717242d8806700da01a45ee81ef02d62c4c10f81cd108904e62d8806700da01a45ee81ef020205ac0ab8dfd0f322c4c05d801501ce087c0e181cd177e3574052401380ce01b40348bdd0086307c0938bf503de04040b581571bfa1e643c2874f1b261dfc0098c3d01ce063c10f81c3039a04e45df418f8b6a06aa09cc0e700ce01b40348bdd03de04040b581570f0a1d3c6c9806b180a02ec02e8015014a0b2c0c78c1302720b7425e84bb1836215c17980b6831f019c036806917ba07bc080816b02ae1dfc70b806b180a0be4471401380ce01b45fa80cd01763f0426886ad0026063c01f8047177e11dc617418f8ece019c036806917ba04040358c0500ba04945df8477185e11a409c8c3b18260fbc0e441398176005405282cb00d601b40338c0505ba306c17980e5063904960e6813880271de43b3806700da01a45ee8bf502d604040358c050236)))) (q (q (ReplayFast.packedGroup 6 0x20c42c18d5f0e4e1b6c36a81cb11a626541ab83bb134618b44ce43578daa0d5c1dd88d11362190c37a85be86af1b541dd89ad137a273426a8643102e1f94290852d09de0d5c21d499591be26541dd89a0932b0ae41dd89cb137626ac37a85d909aa191440b881b100e1fd41a08ec9132a069c4ccc3c71f4d237e1dd89c891a7234c6af899911bd266e1dd89c691bf2bdc56088df15ea1bd426a88d11bb9072e41888f7039623e65168a2f0c5a28a20e5cd5f11f2072c4c9862d1315072e6af81cb1336269432186770dea206c40987f510a23b24472872e934b18b4529499b8c5a28d20e5ca3d14ca13540e5864291f328ec4c88a4f09aa176432281cb902e206c3f287f51d92072c27788d18a5a1482418c8f9106223441dd88d991b2266a468c8d1077626d44d7862d1365234646883bb123e269436689b18c5a26fa4d2c62d134d247e4d686cd139923461dd89cb11a226ea418c8d31062247c4ccc3bb138e18b44dc491f95ee2b0446f8af5123322f426a85311b9d23e647b88f9144a238e4718a3091f323e451f8a47120f18b452248f991f223fc3168a350d9a294a480cec9039613ba47fca3d0d9a299247cca3b14c6293c42ec85d117923de52e8a4d0c5a296a477c3cd058523ae2308025124923961df81a7076121ee1dd89ba8df736f4278464790f62a7c54286fb0c8e163c7c2432d86560cb2471ca2d0d9a289a470c3bb137d23462ec86450776206c46889aa91bf27140918aa291b326644d286cd1341234e1dd899e90f719dc33d8a9e88031bac37f873b095e1184200840310f523463fa88bd89aa156a457c033114b0d4c44ec4e30dd1225651c8a4314ba297c26a85310ab6223e6de84ec911b3c14754488b89c60594780488380b6106a43dc6ff0dd20e9c39f487387ae16da437c4cd0d8d21b6137809a90c7218c742486b823e389a433c4c91af921762ec8cd50fe5026e160808d066621642308025005e0fd442e809b10c2218e23286c690c31c9c24586db099a3a5c1d8409b86662164046809b08e2035439383cb0db60ec242ec3ab038208041f34859898a12bc3614857861e3e3c492484990921c52323c5db0cf6191a137c26f0afa21562b888478db21c9a422c6430cee204c428872e8b6f3c1439f456d8776266a25fc06110dd10ee2ec8645102e1f2c2058f22865b09c417642c38e821cfc38384be84df10ec2b6857d08ae116404681bf05861c9c42285b700660cb407d826f05d90cb6245805b065a0bb2422c6d500d201b4295443b8afa1164050843a90630eec4d845b7858206f406a45b3906216cc2db8b66887706fc393808d087520ce18886a688770b0c21d803290632d942da8bb4905b198c772480d84e639fa3fdc0dd108d13ae06d84ea8fd7018c79e45938926164a3d8c1fd105903ae17f80ea8f4b03d441a40938082024a366c6770d991e7e0fc8f968f331bbc3f5479786123ce23c7c0e510651da62bf8768835708340d5447f841a11fa092c03f02491e1e2c58fe88f03160c7b443798e120de23bdc3151bf51de62bf8f1481b3036440647778cc232221d1c3a31e8d15a610685688edf193c6da4769837215ca3b2c6e707691aee35d86a08eb31b841d74747879a3bea3a2c2391f0d1b7e3708da88d7719b435d86710772227235dc62f0ce219a4351c3b911490dfe1a5837e8d431a8433488c68d4318bc33688bc8b971c1c77845c98e121cf22e3c8fb083516fe76c87148b3b177c33085f68aa305c444a4503868a0ec2274c2cd1c0512fe25783110ca21a9225dc4b504261ce42d7447984923e42233c3bb077a2772214c62f0c5218cc56f43f987f2367a16dc3b505b636aa1fcc43911f10b5e3c1815884ff091417f8282843f17a401941df84a636c20d5c4ad0ad616ba0cec70d0c290536125829680bb1a8406986a2808f1e3c0d6404380aa029201cc04f00f500563028fa28027010c0098015007210e4034806702362c045f1842f08522f845ed84751ab6017201cc06900ce005416b8013007210e45808bd3033a3f5c5f04039802610e4021801500d2019c0238bbb039a00fc58082170072046c09287650f1604e40d58be11f8205342be8fe317a2040c0f681a8829b019c0348b010e4d04e62c581e8808f019c00a80691602004c09c83f9008d04e6033806908ee340201cc0150026010c0ef821f085a09fc01c85c90b8617342d880690e4e04e423a8cb3198631c406f817703e6053213fc0690b7e2d3a10fc1df00d2019c00a801316023ad423a8d0283bf005400980430236011c23c8015002612ec02341dd8ed21e7c131404780d234842168433198100560ef801504fe011c021801300ce07740b584bf08ce173410f4467802a119a0eec01504fe011c02181dd097f12fc7e58554897f046c5a2446d8b0e14020eec27f008e07742a4887483bb09fc00a8780832319b43768d5a831f1354276401589d2011c16b8013008601ac03381dd031e05b400a8545032211b45f78603123e104c483446d89ee16fc0358067033a3024301891f0c663a6448c419182da040403385fd032211d42368bf7188a125c1f8806b00ce30241ee841f18561f440fd836d1bf106460b68191002b16fc0128015083633bc25f806b00ce140c3018c09033a2fba281c8e1023e223a0c7cfcb04fe063c02385bf0aaa33bc6ad418f84fe) (q (ReplayFast.packedGroup 6 0x1d4636a86d70c2911ae4c281cb077a241c4ea846508d61afc3a8878792021e1a4c2c63113650d5e1de89d110360d5c3fa852d130a21b62c1886c936706f40e583bd13aa1b4637686d10e4e11842328918930b274445e89d2924f273c1de8984837b19a40de48f9877a26322b3c3bd131506f62b381bc90ab0cec36341bd91f206f42be81cb10aa249a4d8c5fb0bee105c77c48f9877623e24c0c33907c523e60e581bd11f1240671586c6837b15f478e81bd1202072c2be88550afa26c41dc8e85130126c6742899290fb284c42cc3b914b906f648081cb10b206f42be885511dd06f642c89010afa115c0e5808d037a13242e98855077221f4116883b9b6e1b1a0dec859120215f40e588550afa115c0468451077221f439386d90db615c40de8db710760ae41d783c91c761b1a42cc9010c6221644c5497792ee18fa4cac1df1329269638881630a49268619c86c29203072c1dd8900933f13242e94995871a0dfa480c9010afa18c448349838ce61b024beca650cf629624bcc4b712ef19cc35f492791fe261248fc3b91301237e1dd88de923312bc35f49079d0a119a480c3bd13a923fe1dc897291f30ef44e748f7931e23be1dc897c907723ac76683b9102e260c4bb883b18e923ae1dc897891c71c3c1bf48df877a2762368c4030da123662bc87268b6f0eec4ce4567879a16dc39f85670dbd223619786c690e71b9c1d848598afe21560dc88548f0f12bc355475984e20b9a322c6e1076911c63ac873e85c70ccc17382e910b211c417184610db600bc1da83af041607020e5c1cb0c89191e05082e88c8b0ccc17484690d8d16fe1dd88868ab7048c78f44f58e121ba2200c70d0c3d0cb60468d4f09fa13fc1fa8131006509be29d854112b908be2c384151e21088e017801d0295072e0e5826f111a237c3c3822f0582028c0128da505721144477840104460cb4051858b09ea156c2df86cd0c5a2a222dfc62d1539156e15c8a9915522a3c76686f50c8e163c40d88130fea21442ad8f210e62134c0d383bf03ce21cc0f244f5950a18b454142238146009420088d9014611442df82231d9a238c3218645159e1b24298886709ea08c44b348e39596234457545bf8b7e238c37a8643102e20ec3168dc71559238e3168aba8b7f2b1c55b8aaf0dea16fa46fc7870582028c01288df0b1611444778e8508022aac5538a870d9a2a4246fc7870582028c15c88ef065a237a27ac4d50146162c27a81e50236069c2778dbd1d91237e2c58e8508a2237c11186450bb22ba43218aec91bf162c7428ab9112b18bc56247878f0e0b0447788950c662a8a44ac0a3065a225246cc0a30659225605180250802114444a88d911bd033637a8866804b009406648df959218b456a48d991a22bdc3168ae6912b2ad43168ac08f0f162c47788950f0e3a14552478785821354051858b08a23a144938af908021e1c56b48b989c200ca44ac58b1d0a2b0a446c26f03962186160886090e73e9c3868c9d0a5521b626485ce90cf048471347878b1e22f43f887ef0fca200429787868b7f14c42ec85bf0c892186439833310c2216401284608f0f16ec2778217023613d2161c32f05d908be46c82c10572114411782c310ce13c444a8787044623e23c3c6450bb2294c3218a4e89e3162c742422389aa028c2c5808d08a2205c40d87e50fea3b240d381e7023613c4203878709461184012802f003a088a433c58b149a296c74288668803162c04682391ea207947c381b11bfd0b0e11782b908a2100444682c30e86225443688f9014622e426a88df143e238c51f48df8b161764322881710361f944028f0d120d22e626a80a30b1629442ec8645102e206c3f287f51d92069c0f3811b081613c244aca35147a18b451d42c38582028c2c5808d095e1184012802f003a0fd43c3822307560b0a111c1e703ca052c07c822301a92236117840111ed219e3168a5c845f0b04051858b1b4a0ae4117886710e622344588860911b234c2c58e850146114444684d510ba225446888b910c122562c58a5314921764322881710361f9446f485d94a2299442e8a46911b162c7428451146a28f451985d90a62191440b883b1aa2188c50e8a3705261862439c0a30b1602342578461004a0fd43c384cd01aa1c9c0d886db03ca08141d84867949a28e45158867112908be2db888d10e60eac23088eb03ce0794017801d045e052a066c0cd08c1238e29888e31aa11d0e1e9874291c7162c41c883f0fc6237e4028f0c91b3162c78e48d389921afa468c4d50b1622f43f887ef0fca200478648958b161144742889509923b9a44aca5d14be162c52188950a6222f448c84070fde046c4008f0a90c3028c2c5808d06663b9c42c8463099a21840d880d490cf028c2c58451095e1a9c742886708162252436cd5b0daa1cea3a1c70b0e8520463f48810839709bc228886d1f96072c37688ef11a2356c46983bb11b2267a469ca2511c628aa468c8d10dda18cc46983bb138e247c6ad89b491a7297447f8d5b148d234637688d311a20eec4e589ab0dea14d476987f1117a356c4d948d19ab62342469c8df14c123465318a45147613b6298858f117a13543f887ef0fca2004276843d0b7120c63198a5a8da30fd42fa443b8da213ba1abc4d5102e206c3f287f51201072e7e5886d04de369422888ef0572) (ReplayFast.packedGroup 6 0x272c1e68137034e06e4774896515722d74126836302363d743f087ed15bd02663188a7101321c247e58ad714062ac45fb8bf0813318c43168be31f960f3404c89dd115a29c44fe870913963bd42e481a70b1a16ac79687f10fca2b2c4a2839f0be5026631683cd181213547e58be30e12272c77a85c90112069c0d8858d0b5615743f887f30f96204c3a980988be70f8c1f28f4b061621d479a40998ce60ee452e88cb0bb218fc5e48be108a20b4c1678a610be61adc310858b080e12dc52c84830d3e0262604cfcb14e22f8c1dc8a3c98071a247c486c11d2a1afa5fcced51e5922c6317889b9d26285a316c70917f22f8c4e583cd1dea02240d8873d0b5618b444d8be10c6627c2316c3b90c5a22c45f08a2c97c70d141e68be297f33f2c4f98bf917fb0ee45174bf994e22a1c552870917ef0d1437889cb079a3bd40d3873d1dd21634339876f0572134c5e48f8b0ab92fc61dc8a4697df0ee45134be39dd22d741268da297c31a446db8bd9930a0352408c8111e45218e1dc8a3e86ff0d2c431837e93ef00b44fb409f813e04e209ac57f0372116409a89f4941b1b2455e48df8e06324a405c8df14691cce50683b914a50b8617087308d9b015c74046c987423dd2171c58f0d9a19dc22887330d921adc42684b710160b8c2414bd38772283a5e5cbc91bd21cca38fc71f0c811b2e365855c920f163c2ec86770e66241c3964bc98bb219025e3cf4510ad04d609a809f03cd2f161dc8a089783102c0c749f98bce27e25dfc40b177518fe7648f8b0c7d2ef60368e1c9777209c79646cf8242098436741e383c60794028c05102952e8e6ab871483af075c1b04b5d879a3ba416483110b912d6e27784d309e92d46289861a968b0d146ef4af989c21ba2414c82915092bde2c786f50a623b4c3f8884f150a3754414c1a7077e140a413c7f10fca063a40ec6e10e311b264148827102a355439687330d922072571c6770dfa1cb24e5c3cd13952b7e5578f2c95ab08d419b83e6959704847ae4ac98726375a2fcc5dd0bf12b1e3338ce09583199c2fd4aaf8b1a1d1a554c39f1e952a8e6d787149527013c1584a8589aa3d3253ec2770bf529c62d3877894cf14dc4af4a5b8a762a4a524c52f14e10dbe1a086f906dd290e64e8d70946f28dc523852f145d28de29d8535144d28ce29a8a6692bf257c297895491ef030c47b42c7810e023405c80c71e9d0976011825d058e035204cc09901a92896044802910ad287637a86f90dee29f22edc5db0cea190250ac61b0c2a0a443534a0187ca0a941f349fb8112022c1d949f993ea00cc4fbc1b510ad27d61a88353006527be044808703cd272e1d983b101161b844e546df8dbe3bd24efc2b90765272e1e68db907662716188873c8edf0ebc3b786e8937319dc0e849a18772285a4cac6ed06a2178c374467b8bb619ec40e8f3a920f1b2c1df86410aba0ae44834985846a0f9a4bcc70f0526177430b4977877227ea48cc58911f3199c78e48f7819e084c6dc48ef878e192c388899491d718cc3188ae2908321046a848e5878e0f8a052c05101de0292471c8f913ad218e0ef83ae90af0ed41d8830f0591009601288098cd23ac2311c34b0f31187e37283ae88cb119c4c944038bc6099c2fb42e3880e3c8a0e5c70d0dd106f6377866b1d1503b64728dd4804b0094334886281370ee44fa4025837a072c07681bd11c6026c42b81bd0cd2026c012808d05c612bc2308031005e187c20184cd08ca2024475461f819e0f2418883af07661b6c7f044038cd23db2171c1bd0cd2026c07680251b4a023417184a3099a119423087270062100c36d86d511d60f241d781df0c3e188a475c0d510c30b241e583ae85c719a44d0409b8cd2218404d82e290c30ccc334886091c703b4517885d8c6228a242bc3b913e5188e1dc89ed0c4627ba380c66b1dcd1b462c281c10769072e33386d081db03b40de81cb0e0120061dd88ea8e030f343a08471095e1a444bb8460839719a40e540ed8cd203b22dcc3bb12f511ae3fc87d286af0ee450240ed81da11ac37583570396358447b446b86ae03b423581cb099216e43a288ee8b731d144c7446b81da06f40e5845110ae217423585b90e022b5a2dcc8e30dea22f42c785310fea1fbc42988010e5a25e42dc446b88d62172471c3b9140121764fc83b91471215e52f83b914291c0627686d38772284a235ca5d09da290a076c0ed037a11ac2328e8488d7369435f86c7120212bc35584610e02100c38c829f0c3503b60e5846b037a160c26485d31232009404684611afa00740768f991f26029436d83b50762089c42b446b837a1b441ab81bd08a2072c4c2885d11c626cc4dc84d50da60ee423546d38bb21fcc3fa88131d9a0ee415c864b13ce0d0437e86d293730ee44fe49b38772282a471c4510c62237c27683b913fd237e1dc89f691a30a4c471485d930a11444688a51147a291c42e85d909aa22f42c782b90fe21fd432588531446373437e83bf11be201a468c6310dea11444c58a35147e22f42c788d10fea11a44298f270d7d26164c289b30772286a4d9c631077228324c2ca530c622992430c8611efd237e19f83ae86af072c1ab88de92ef00c416448638672218a1abc3bb06ad241e0d383b288d727f445e8a0286af06f42288985039611ac2ec83bd120e277c232835712ed))) (q (q (ReplayFast.packedGroup 6 0x32c09a425b8dea1c542768839106e20544178d550c7a18e438f40ed91de100465e825b03ae0b3c6e48829197a0b3c0eb825b04ba100440586ef09ae115c399858f0dea372438a88370ed235544dc8a4f077203b2269c6f713c910060a0825b91de097404c81d7059e32f412d8733102e202c2c786f50de618fa12dc25d0132075c1678cbd100e21642008a830a62096a200c1370de22bdc2c789531ac620dc6aa89b91d262a6212dccbd059e075c04c825d100e216409b8a830ffe20e441b87e3102a355433d8ab30e1a21d40d884d30b1a16bc25a84b11b9a034c1df8ee903be0b2412d840089a727dc09b8cbd04ba0b3c54181d70ffe20e43f18099100e216440a88371aaa19ec559870d10ea06c40b38fcb101a134c2aa8524901b04dc65e825d059e2a0c0eb87ff10721f8c40684ee90eb1bc46d58bc706c6134c7bc485983ae1be465e82cf0132097409b8a9d15760ca44b3484987722792414c53f12820ee44a448178a6218fe31f89ec900f29a45368af714f11ffe5368d6312ad075e65e82cf1f96282c31683450282075a35cc3e706161ae435283371a460352196c52d1f8e0cb23f9cdb707d10b3e31882ce88df08c41b542cf859e075c7e583b910121902167c2cf068a3f2c0eb880909e9079e2c4850108de079a12cc70d0dd2087e2f3821e845f16242968eca81db163c37a80ed09a613543f987150dde163c5128839106e1da440a8d55114619ec6ea8a0f077e1c341d7822f04b227e437447f3927e27c44f087691ac503b637a80ed0e291fa63198a1881db20e441b87ef1aaa03b42ae4769906e20fc6aa88051baa16ec1df82171bcd0b3e31882ce8de71adc1df83b1034e2fe235bc6f5109117ce1c68980859f0b3c7e581d70be60ee437788b08c8318bc50b45f38dde3a4c27ac62f14c1115e1e687090ede1722167c2cf0283050435b437f84ca09cc01943698dea06e41d88dab077e0d8c08d8715107220dc3f18d5509de13d46ea4329901a389a12eca2504b9026e04d8a3085a7097c6d142cf8c62075e7e58cbd03ae282c16783450c590b3e65e8fcb03ae2a6c5058acd01322bb41678ab90c5a163c572813705a6259453b85330fd21f843ff8f5d0b76046c10b83631b56069c54282e30fea0efc4298ee915c6093457482c906520f9a167c1d71f9632f450585f30c59075e7e581d714061bcc5f841d78de63f2c0eb809906d2286c4ee8a130bb20dfc37386db0696279c16789fd09aa192c3f88817109e241c44d42cf9f96284c2ec8a1b03723c5c2c688f70b4a115c1d982b9059e226a22bc8ad11520f246d980d486ff3f2c5098a1b08ae27f426a858f0c82069c54287f10fe61fd43f2881310a62b2c33d89451422192c4f383c7071e1c3c1bf464b86821bf4403464193320ec44f383bf06821bf47a48dcc88af3f2c456825d83720ed46d5885703be06e41da825b07620f2c3bc85a51b6609721b4c1d70de602641b4834b0db60cfc3738fcb10520ee47e58a5d1446176437e8457147a135440387f1102e213c4838e9314c1115e7e58a5d0bb206e478b858d11ee169446588cf1b663a4c06a8a610792277c167436b873e3c6a1b4c1d70de63f2c04c845710b23f2c41485d906d2192c0ef83b91332069c32582b9078e28f42c78a850fe6204c32086730cee25f4530870f1d260e1c36b84010a3614442978bb486d33f2c41483b90bb23f2c5118a3d0dfa13542c78769034e2a1417187f10fe61fd41df88071026214c1d7836906d619ec571872d03be296453086731d261b5c5a48b7f0a3610023b4c58f07620efc6e6884d0fc614bc5e04457905221642ec83b903720ed40ef88571b5628940dc899914460ed412d82b907620f2c2bf8db304ba115c2ba87690db2163474982cf14c120a61dc8a648ea71c4456446f38de23f2c379862f1d262b62379c2d303ae17cc1a2813701323f2c3798753158629fc4b587e90fc221d23f4c58f1aaa1fb44148dcc8ea73f2c04c81d70de60d1409b86f10ea6163c76f8dab034e2a143f887f50fca214c3f488759eba203608d86b68fd3253c5718e9312d91d4e7e585f3068a289435b83451dbe1bc47498ac511e21bc4310880d157e13842f381ca8de71bc4749862f15f51ade1ca836087170e2c6c842e38b1e2a147128dcc83af3f2c4f98bfd1f962a4404c8aab0be62a1c0eb8a6b05a70f1c1c4871106fd075e2c786f1154a17644f986f303ae0efc77482b90d6e0b3e33b8ae31bd219020ebc58f068a1bc42c58e93154e19dc5e582d3059e0b8c1ca81d68de7163c1a286f1154a140c1da83bf05722f2c33b86b79d262a9a2f9c345037236ac6d144f58b1a134c78b4099997a02642f984f513fe2a244318cbd068a272c1e6813703723ba44ae8aad16ba09346c883630712046c7af8a6e89eb17cc04c8cbd1396069c0dc84f50d6e23bc3a989e50df22abc37947538e123bd42c686f30df21bde1dc8a1e8de714c45fc880a8d6f14c41e686f1068a3ba45ae81df049a096c6c883630712046c5ad87e9107e1c5437986f70df23bd439e876f16a229ca27accbd013227b427a863f877228a227accbd0132272c0dc8a83034e0f342f986f1068a3ba45ae8137049a096c4a98d91071229a46b188390fde1c2427a8ef509a63d522f9c0991f9632f45058a9b0be618b61dc8a508be732f47e58acd068a) (ReplayFast.packedGroup 6 0x2a0e71a831a9503020c0408c768f5f091c16687ae94ff19a433188c08fbf07bc3ef815494fb05ac62f404b8096052a53bc00b14e70044421446b8bfe107c235867e94df199c77f4a6d88ba39420d2c163034929ae18a814c8ed3299c1a6876894d30a4406a4a678bce108430d4a5b9e921cc24efc39513bd29261d983e704022792519c6c907420e446a682ae94630ccc1f343f580b60fd2512c3b10db60ecc0458d610cc619c46dc4a1f9b2a12942904a1b83fa056a419c651106528662f289fc90e706e44394a0d877e1ada2bdc57b0add281e33583330d81280e4fe82c50c3d27f63328eec8e9b09143a6827e839305ac0e448df8cbe237a23ac0a308e918f62bf863c81270374049414f8af2053a135c66f04d50a0603182808f7701843dd448583e23afa241c4850e4a120a4fcc7a70ec201cc002828493ef02046fa433182720262190c3310642035234fc7070d3e1cf24f3c34906c1279607c8e2093bf09b46c849c58e7a0c4407683b3022a07024dcc6670bed25f63478f0292d70c2c79a43d187a20f3c06a4961847e0f9a1bcc58106f1257e2cb85350a762a324aec58f1b99256e06780d10d4d255e043808d0911253e4488ead09010e1e0b2852710c614921c0c38105360e1a4a3c34d102123be333841714f906d63768e92825327d40198129036a138c47749398bc210442fa49078dca1b741c0475d8f1a1d72307c60f0dd123de11c8ebc8bc71c3c30d426b8bc609ac2fb48f183d207940848e12880b138420248ef82be046245ec71115f1209e41388bc919707a40f2812f1195053e2cb814e91bf1a0c32b489d8e1a2272465c089006522c66858c8719ed0fd604683f49153084c1d847bf869a137c3df48a39bca15ca44dc34506c12256104810f02cd0fd61fa8032911f1314361487d8a7628ca43ac3170d55218e2588424878b0db41e248599d5a3e8436241b3836615c2417c6e11f6227d2414c3f3100d205e2188ccc90231c4444e4807868e0d24019434d869a201a407ca030a5e27ca406c0bf01821aaa403c34f0065200e37a8ba289f31bd427c47ff80c633d23f3ca6712be14f454847cb8e22138c1a786e88d731ae429a8a5a8ed31c446eb437d82c60df237dcf130aa91b4e5248a6a8d732aac2978ada8abb161474244758b163ae2200c09703c90ca613882ea85a70f2474b42cf8cca04e62c28726826f025c19882e8804718c409c852d08ea008c09b832910f904de1a288df026e1ae2011c0990b0a04e429682390ba2078c2ea84c9059e163426184cb08ea1b4c19480230db60b4c6b0889508f613540f28ebd034e046c20586fb0ab9008e04c81e300460b4c0d3889509aa157420587f10f9618bc2008f228da702642c281390a5a08e42ea84c908ea0d1446f81370da60da238fc9f30a6e251237bc541128d1bce29a8541127d008e1d8885700460ed2369c62f0a6e25b2367c70d0c2d1ae6552853712d504e604c81390a8611d604c85850dde1c9c11c85d508ea3aaa33dc5271d4a148231fc6f50df22a0231ec1b90ae9008e01189248c7311d42ea45bb99ee33ec31d8cf88a7f131c2678f088a170ad402682ae8a0b189457844ef8472134a276c239078e24e2269c3951e3504e6318813888af0dfc1af432d87a63a9a09cc1390db63a4c09c8457068a0b4c27a86d30132078c1964457813215243708dc084bb0f3475341e38b2e1de209cc329027221f409c825d01320b4c0f184c9065b2254205862f065a100650b826114c1078e04c825d047227dc2c287450baa16342a581e3034e2efc4fe8a3d0d9e256a169cbfd13e504e63788e930272079e3178af482731bc47498369013209743788e93112a13542c28ddb0472079c23d8139023613bc3f3880f08160b4c79141e789aa026411c85850e8a17542c685050a162f1c0d381e686d318bc553432d9022063a194cdf301310b3e0d888f6845f189450641e78816223c2ae41d787ae06c41d8414187aa1a4439e40ed87aa27141d740cb8996130c06a4099859e32f406589ff01da02641678cbd019627fc0a0822f10c5050604c82cf197a032c4ff8fcb159a2a2429c895d026e218a04cc2cf197a032c4ff80ed059e32f406589ff10c605041678cbd019627fc04c80ed868a218a04cc2cf019632f44ff8863059e032c65e8a8901da2ab47e58acd01322b3c37a813706522572076ccbd059e3f2c0658acd01322b3c54489ff03ce218a065c2cf1f9632f40658ae501da14c429f8a971b922582076ccbd059e032c50380ed03ae096e1a2814083af32f47e582cf01962b9404c8ae7152e281c0eb8cbd1f960b3c0658ae501322b9c54b8a0701da079e1a2836883af2ad457b80ed87722932065c1d70a76079c65e80ed068a075c167880b01961ccc2c7825a81970b3c0eb80ed068a0d2c65e80cb0b121b6c37286e1079a272c2e48ef50e4e02240d8858d0b561ae410b85bb09a63bf440141e78196162465e80ed068a0d4437086e703ae0b3c0dc877914e215d42c681e7027e0cb412dc7330dea1c5441b87691aaa26e409acbc5149d032e65e80ed068a0cfc0eb82cf01321ccc0658817101618fc2c784d504b5032e65e80ed068a075c1678817197a0b3c0eb809901da0d1439987790b1a15fc3ee86f50e2a1b9c2bf81b90aea0d141a98837107e355440287310b760efc10b8db903c6)) (q (ReplayFast.packedGroup 6 0xed43708f8106f506a61da81a90dc20fc21bdc8cf077222b20d4c0c502062f8c06386ab00520a5c0d4860306f50dae043808b1ecd040e05c80170206041403d83a5122618bc4978027011602241da86e70dc20dac0c0819b0a4d1c0e05c801700f511ae1668c5c88a7315c2f88c62874b1c0c38c83a50172005c0cf807a874b02e400b871b074a01ea0eec53311d1040e08181dd08a60e4443844538722248a082c34b1049040e0ee81050e1e040c1bd860307e33e04491437b818a031c045808906f61aac382851486f703140148297011a301c044808b06f6303c2ff89170e0a1972081c0c500520a5c046808b02060fc4603837b181e17fc48589171d3e18bc48e43f18c06248c61386031216023401580170116151420d842b0c5e30446188c3905f2125c1f8863b08d5040e081860312460e847d94103818a00a414b808917ce030c013876517aa059c2298103178605fc6004453818a00a414b808917ce023460389fb0e7230342ac81f908a51d960628029052e1ca43b288d71819114e0468c0707e2125c0448be7035a1e4c3d484528ecb02245f381f5011a301c1f884970ab216543fb87d908a51c3e37088248a2b031c062808d01163daa1bdcbff0c76303a0eec08b0112191428a81dd06f605447ef88248a2b023404580890a2a1d942bb451597ea145406380c50186023404580891bca1c942bf870d0e1e3a4447e86148e1f3d4c36485e3915a0ef444c4515811a022c04485790eca15d21bdc1050056005c1bd851503ba3d64215841b17b507765fa80c70186077228acbf5018e030c28a85e303bb16bc5fd89131ec607722f1c08d011239421bdc9fb011a022c04485e317d230545eb8c170ab20dea2f1cbd117ea27ec1bd80c3011a009c04580890f9a31242f183b502ce0e8c37386e1126614842c7854b1209178e046837518410dee061808d004e022c044837b076a059c1d186e70aee23d21bdc08d01121c3c1ba837b0bc61b8c2bb871911e91f3608283f1092e27ec5fa85fd0f9a0fc424b85fd17ca1f6c22a863707e2125c2fe80c7018a030c013808b01121c3420f87d31bd62f7c1da81670dce1b94290819d0316061478d86a697cb0fc424b8bec97bf0d9c1bd847917ce15646064bd18bfa0414046808917a22f945ef8559093a0fc43e64bfb818e030c6f985ae97eb022c04483cd07652fb63e7841e97bb022c0448f3091fb1b9441241dd8c5e24ba082c1050d92077460f48d78e7227ea0eec70d010e022c41286e5068a186c14d829f17f60b940ee47058dca0ed2082c10510e20e8438248718c4a244a382cfb30e32031c06280291efa1c1435582970353310c3008c04820b248c0448bed0116304c06280c3004e00a41c8829711ae301467887a30f1a307c1d2887102ce2f741b6810503ea30a41ee8df317ea23f410d81a8936319b44d84bfd91223ab42434bf98cda17d25fbc6711ac12fc63378f1c97c7022c0468e8c85cf09b41734bd98e46152c2ea40d99c5203625e5c0f100992f0637686f10c622efe3158a4a974706e44cc4b7f86422f625a8c2390ba12a6e1dc86f2943f09144f7c2f3050926ce12683f493431c8c11589538b3e1742480c6d50db21492407c97d1c611b4e2d58ea880d32d2403486d50db2287c06a42338de21bac3778a370dda203c1308a9b0a5e2b320b0c16104661bb437785350c6214ec5444233846614b436d84c9104a01a439187210b9e24042ea86c70b363cd223ac53512a5058611986eb0dde10d4223844d08821b4c0b084c90fcd0586369852d08ea26840b046d38dda1bbc5d28b171756068e0278e3e82c327bc296806902361b5437586ef0e421b640b0807713662bb45bf8b510a4a068c5a7839305460aac3698b7b0d820db46c38ba096ff06645ca4b51830e2e52576c6ed0dde38fa4d9c52d0daa1b642938187172d0586034872102c22c4458984a51ade035434683270d81268603c84cd162d11d623a8079099e2c5a23ac9ef00d21c8c39084c915da173a119cb7f06d22d44296811b0e461bb437586f10a5e26845288acd024626f411985d51d7a11a423b8475136526861b4811b0e461bac378862f14c22b6409189c90466175475e846908ee11d44d043698dda1bac377836896ff1bb437785350c6218cc54c4b5196a22d7629a86ed0dde254e2a0863112a52d4637686eb0dde2d745a8836986d22a6a5a8c12116a12d7637686eb16b725944b6c62f12d92d4637586f10a6e25325a4c6d50db2081c101852495f3268c090899295ef1a4436041618daa1b640b08525040e06824f7c11b0e461bac37786f113de3dec47440698daa1b64034806d0a4d2bd634689e495e31a343604aed8b3e362232bc5e50cad2b9e1ca89808dbf081c10086de87ff1bbc1ff4adf93ea1ba256dc2710cde17da567c0f104812b262c3841309f9251e4a3803292d712d44b54ac38e1216b439f4ab58cce1afa454c20d11512a0e5418e3283a3163c0e8482b89ae20aa559cf650b02150c02c84fc9563199416283b3075e1b9408a847f0cb5237e2f288de8637386c3dc831a955f19b42fd4aab8d063b0254bc08b06222792546c2ff050d1fb632882c880bb017435284b50e7d1b2e2c78d550fda1b2c39647fb87a21cfa0eec913115a0984467404180820b640ee8092806f00dc3fd4a87862e1a9a542c5811d5d) (ReplayFast.packedGroup 6 0x31bc33f8c6318b218040cd86b918ae114c7d2843d0f5631a43fe85cd0c6a1c4c65c46b983362f2a33fc6b110e119f674481588983111421283f318c50e9625980f100ce022c7c1831118c2035472f82ff04023144629836d1b1e1e146f58beb119103a663786b3092a03a42fe82ef01a60e94628806103f60a2462c830d0c16316c7a187f90cfe1a0431d872b18ce31b4490850909810a260fd806106da191470787491c3600341444645800e002470345c58d6603a41778313061e316462d864518ae33c46cd881c874b10841d24563810609247d444c1857214bc637851b18a217f42b58c530cfa31742b18c6b01060bbc58f84c10b8a31a233ec2ef060e0c2462c8c6104920db433e44c183ea018435980e9098214f44fb467d85121e0c6c7452f98de127c250849b18ca31b4633850918d614bc2f2891a8a5f14246d288fb0b2e169c73786b90cfa257c56b852f154923f62248bb891eb237c11048e9886631a246fc16902e223760b38c5091af0bc477048d598be0a6c62b48cb8a1231aa3e8c30101ea1f4463284a506d61804465436b80ce1e8c3d38e171b2605640ab836d122a317c63080890552082c4928c5701aa316c184836a91973e94464c5e318ad1f4618086050fa20dee7a0837b0fa71c6c63347d18fa21f4c6c98deb02ae22fe006828481e7019c07980d483e307c417a876c915b0bcc17c8c5d1c8e316a1fbc3f711a91d960f78764914f143463548a3831231aa44fc4271dd5225617a8c6090f3066462f487198ba207e1558c5e884f10cc2178427177231ac7368c62903b0b3418e47f786ee317a3f3c42b18c51f761008c548f9b0dcc62f45c1810617023b2c50d18a1191621986448e37118c631470f80ce03d4382c01f1b0d1b2e3588601074e1af604180810d13316c1d58c52874f0bcc03188430ee6378c12182490ff20b2c62d867f075618dc1d388568c8b2ee42f1c2a918bd164e62885158a3631b21f8cc5102ea39021f6c29b18bd07de10781f702ce143400c8c6b085e10dc6348d65177107de62f818703162ee421b8c6a83070fb462a8183021e314c0fb83dd18c10fb60f681f318a631b444a81870316146c5dc8c6b086e31921b5c36b18b90f1600a8c64874b0c0c24a84250a3614442fe8c6d18d61cac0ff86810b261e7440f437b8c0a0fb424f841e86d7091c770433f9c9a14aa194c7e70a6a150429d895085cf19ac19782e6858f1b2c3f041dd8a26146412b41c78a3e1ba20d9c1b3038e25cc090896e838f047408f89ce836724fc49a8123127906a62bf81b282972dd40b08b3a828b0154576413b8dca193c1da41058b5e0cfc06a4103823e37646e58f5c818b00c420d403789ae072a00fc037003e199c5f186ed018e031453783391d9e27ec1e687270d5611cc3aa401f803e18c45ee88bf006e3d4c1dc889e806f04140818329114e2f741dc8036820b040c00f8631121d040e319801e806f007c31988c880533d4c045882513f602641e686e511be145200fc0c3017200dc1f88645120a040c08288f5028a007c120857f0fb9007e43c8f5911d214cc0438089003e07840d4821b1131007e7ac801f010e00ac01380170052051c09d814a8353021c04481e1193e047c44c4145811a022428385090aed04ee2bf88ca820b19140828899011604ec1958f7e827719144568bdd058d0416322810310f20fc4482821b018602e40e18241006e04145ee81c310f2009c00b8089119e051408e8c96820b21e4482821b018602e40e18241020a009c00b855917ba233c0a2811d1942142447d81dd193d04160e1808d010e009c00b8089199e071c5ee81448207040c32285471b9223ec44c813b06f5040e08281030c8a0fc401b80c7011a021c015801706d6120c212841b1f1219b40d48ce10b1622641dd8275119d0dae1f88037018e02e401584251f121342081c103006e00ac00b8029004e0942081c645020a040c495872911d20fc44828037018e02e4045808906d60e9430886890e7224bc268852f097a146c2848ccb1a26335c69983c51a110e961d2892f120a031c05c808d0116134429784bd0a12344c6a5863b1a910e9637687550cce1afc36084730d790dae3228105020624ac1f88905006e0dac48988e9011a00ac00b808b0a12106c297840b1a82344431d8d3a86d7235c08241038c8a2f8c74e8913125e188449186930205041601b81050056009c00b802906d61794128436b811a022c75141058c8a0fc4082833f0afe0e9219fc0c70186023404488a2820b24ac474890511ea1354499858f0116022408283b3076a23741df833f0dca1bf452d85d912260dac56d85e28c8b00dc00b802b0052009c364825087e337cc7b083a591322f741bdc3bb119d0b1e1dc88ce820702340458f9e806f2f7401b82c7119e040c1b5c39f13f6031c062808d010e022c0448f6104623c6c7ab83e906560f3404c8e910cb100de16388cf006e040e1dd8898806f070c0818087011627ec70583dd07be0dac6868d1519160bc4168803686d710e408142c7811602243228f80835319b41634103820a040c1b581a90bba2f8c063808b011227ec1e683b50dc20ce450a41a982060dac1bd808b011227ec1e681a8865319bc043808b06510dee043808b06f619bc194437b85562f740458089076a20741bd436b8206022c0448bdd06d6))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc17980f318b9056643185fd0a3631440f7815918c2038c2e089f70d1101d60568c69074a315428d8c5103de144c43185fd00ce2c7c24a848f18de319c759808d02b231846c3807513e905661b682d7151902b61d28c550962146c62881ef10c617f4033804d01ea02b4637870f18c2007c1b680d502b20c443c28c5b029b37ac23c40ad874a315462881ef0fa101360f5814d18b2013463480e304c62ee41d28c55015a31b41088213041a31446308c53122a0bfc1b6808102f21eec25c87de82f302b4636821118a2098c5dc83a518aa05e46328173119502b61318bb9009a31a405e80ad02d201ec0278209887a318a056c04d18d2098c5dc83a518aa16d424980e3029a316403181eb015a3144107820918c2314c17f8081016e1e6c11040ad809a31a4249826317720e9462a80e302f231940a68c5904fe082c63082ff06da02b42fe889118ce021425f427f84c62ee40a68c5904fe0bcc438427f98a60134634849301c627da131c04d01cf112c634401d803a01ea056c14d18b2013463480e3015a07ac17f8e58815b013463480e3029a316404080ad18a608241058c5105123182071c0e301ce0aea0bcc04d019310c4634404d809a3174064881f177101360648bb9029a316406880bd02f213442c1804d04c60dac6308c5f0552061c62b8c5106da09fa1b5c21318be0e940cf85d084c705a40a68c5905e607ac06880bd18be061c101c36b18a1013606880bd02f213442c1814d18b20bcc0648bb9019e397403d804d08a62abc00d801d006a315c1228203050a1e8c3a5826305960b3462d82c90cc61224328865318de1b3c3588adc840717f4301820282f303245dc85e302f1080e6b38c6482f31ab418c80c91772053415781791cba080c0cf8ac718d635bc143c43518c9080e72e804f033e31ac21a8c6507e6171a0bcc14d18b2315c1228319055e03245dc83a518aa039417980bd18c610ac2208c6518d6067c03d801d1ace17f41428e1b0f720c7a075cd93104103260a68c590192037c62a8203040208146288c5318c20db40bc838501d61e146c980051bd61d8439585fd151905e606480df18aa038462e80d1017a0a1c0bc8c6f0b9a31fa064c91b029a31642a88c6d0ff207ac3ee8c67010a03240bc850718c21fac70d878b0a2231423c5c2ff06da0a0c00687488a0f08141078c5502e23142064c7dd18ce02140a68c590aa231b43fc81eb0192030c58f881d18de1134635878b088a01cc631803507e635bc38685070c0e2b7a3c5c085029a31640f5875b0ebe1e2c3f58c61041e082c6288c53122a3e5a3fcc0ab0aa231b424c87ed98ce1f76222871a8aa3053462c81eb0422084c1038c5118c2154462a47c99122319a0a6c14d0f9231541d28bb9050e31bc2258c69088a10e46318c650c2235ba3e4c879029a05c40bc891718a10536490814d05fb039407082bb98aa0e945dc414d8f9207ac0678c5f05460a6c5dc8c5700be053417e876318da1d3c3ee8c6105ea3cfc63382bb18a2080c62a84e91c060ddc62d82cb18de094c3f642bb98be0a8c3ee82fd18da1f243be82bb18aa080448a808e8fbb1f243be81eb041e082c628891502ad1f263ad814d10f10dde17b8904829b24841bb80cf01c238cc226843918ae31ac632814d0c2231bc28887f918a10dde1f683768e5701cc0718445087231a46318d6f18c90dde62b837712410e16101820118a237dc629437788d62ee401d836701c201cc3ad877d070a317c1bb8c511c6e0aec3ee8c52870b0814107820b18aa0e1462846818f9a318217ec2110426081c62882bb18a905e6635817502f2080c62a4287850e12844978c6d042205d2143c1eb01a202f417e8c59060218044858c5102ea05c462a8201040e08146298c6d18c20204395836d050e20f43d580e30f9231a434085cd0d5a1342485c20318aa05e448b8c6a85fb017c03781eb0ff20bf462882090406314c62a808101be1db462f87b5121524be24f84a118ca24ae2848c6c922f10e42888c648ff31fe41028c55122e05c443cc46b17711fe62358bb90ff20204629820118aa05c415d47f997723184181887902e2317c62a829f040e317463680e10d6212843958f950ff210e4222844b0d0231946318c690bfa35ba43ccbb918c20c0c15d8c550402081c6298c6d094224ac01d8c57053221e40708c5c9257081c63684a1060601840f58de101c224864878c5c922f11ac1098c6d0942082c6298bb901be0bf44fb42bb921e0aea1c2c38518a50aee48b8c6f1772037c63081eb18ba24741b382bb1c1124765dc8c6105ea037c1f68c5715060b3462d8d59123710e463249179772037c630890f18ba1ac43c787b907da1d7c489ce3318ad243e14f8c5e92170a7c62e89058d620c7a43cc08103d61ff63fe8e2e85fb034405e80c9177202a417e830305ee316c6308c5d1f06083c1058c5518a224540b882990c3a315a40ec05f06021804421876d000a329a3fec03b11a91dc617a830318ba31bc07d84a91c851ae607b8e5e8c6b0c5425986a4874b0e94235c2a318bd0e960788c590c6a1ae4635819b1cda1dc463283a51b06013462d801d006a315c229824908d51dc635c8c6b1cda1f9a35cc6b90882318a235cfa10bfa33c43d1874b18be098c155846a8c6b18d435cc879009e1dc231acc630c6a19fe2208c6a8c6b) (q (ReplayFast.packedGroup 6 0x3dcc3c1847881e7009c026882301e631a4087c44b177102de4878c58802b0db41414011816e00446378311062e043c08883b6802302dc0088c5d060a0c1c62d8c59002a1e8c08985fd19e1044e00a87a3016e004462e830718b20c1462d8249078a02dc0698e6a802b043c62980b7002231741828c5b060e3164124813b01a602a407f802f1c2e1e3415f81ad0c6e18ec2ab846118cd004600a8c650022316405b80d3005e0a442124015802a2ee402f810f18a60bf409d80810152127c3b9874f05fa0dda00ac0b7002231641868c5b05fa1ebc14e8c5680230bf409d80b701a6043c6298081005e044c63684a100222ee40c18c651d1e0bf400a418385fa181400acfe71191004609d8063021e314c04080a91c1e1f3c3b98deb02de31943028011002905be288815d889a31aa089c113093e0bea089c06305fa04ec05b810f18a6020405487730e9e37ac0ae8c6102262ee41d28c550d621e3a0aec30f18b6092400a82fa8277043c62981f903da31b462a83a51772044e28d8c65086e229a05bc10f18a6060c63280b703f2145205bc027004201340ae80d5016e3154775813b18de1ae462e86b3092a035c16b8c6104c631640878c530102044c1d340b7827631bc14380b68227060c632815d005e3a3a05bc10f18a607b40ae818318ca00bc747826318b2018c0878c53010202a40138021009a057406a80d7016e1e440c18c6502de319c089811101fe00bc58f85c118b606b42ab84610ca6071a0c1c13b18de009c010804d02ba035406b826318b2043c62980810152181424f889f18aa07b476382da8023004420f416f827631bc24d8027004201340ae80d501ae098c62c8063021e314c0408111015203fc0b78c651b4e060c636416f827631bc1318c590c0a07da09dc10f0226044458f816f03c204ec37441e183c2057418086a90d5a0134087811102de086463380270042035406b8c53015203fc6db8c5d063e1edc3c6879f0a3a31b2180cb1f021e0444089816f0432319c2fe8eb303ee319210cc651076905be0f0815d05ae31840898111021e00bc58f88750d4e17f47598c6503ee319c180816f08c107de0138021009a057406a80d705ae31841318c59021e314c05480ff092e086463681f703da227c62a41f7810220f41b381f68433018c040818283c3009c010804d02ba035406b82d718c2098c62c8063021e314c0408113022202a40178b1f0e521cdc39c86e918da07e40f08c670932156405b879d0b2907863268300830707e405b87910f3d05760ae82d718c2098c087811301c60be463484a7094615dc0c18bb901c2037c62e83df18a9060e62980e318d2128c63384a718da15642528c6f074a078430c83a518aa039462e8c5901c631a42528c650c0a26a410c82a712b2002c62b415d85ae31840ae8c5f06ea060a0aec01902ba12ac2518c6518d20304219842f1772228c03d415d821e314c04080a9091a098c62c8063016e1e4406082d718c203fc00c8c670f3e31b425884a718ca31a42198bb903ee057403d430188c215f42b842fb8a36319217cc021004e013406b80e301aa12a463442db94e6107a16bc10f077e04441d842878222043c250849f18da369c63242638fee044c088802d163e0a5c0648c650443182c30986e8819311ac15d40a9804e0bbc010804d01920884637802d01520a1c14b869501aa098c632843118d203d415dc43917710a1e054890f18ba0bd43404263819202a458f826318ce0a1c1108c6e850f00b43bd864d0f95088611080a884c702a41318681069e032458f830305f631bc62d864f102109fe010802701ea3952131c451019202a4177802d052e1dec3318ec0819302a40648c6f04430bdc49040c9819212a42598c69042310c463240c9804e0bbc010804d01aa02a40178019005a2c7c4fa84e301620a5c35286ab06760f4c44a8c5c8163182430740a981520bbc07f802f00320084013802d009a316418082ff05e60be46378c6118ba316c1048c6901921e5c06a80f318aa2ee44fa83ab18a602c416482db066a315c46086a518da084408984e718a211840b88c671c661d743cf4211963e3acc107c43318c902c662c82f918b60bfc63083ab005e009c010801913ea0c04637802d163e193c0588c6d09c622bc28e81188163316417c8c5b060231bc3288c6705fe31841d58c5305e6317401380c900421e5c62a820918d202d405880ff0b6a15643cf8c4d0f25032662c830118de12cc6328021019208261808c6f009a12a445642038e5231540f7836701ae02e4026806f02e203f462f837318c21dc41e187c50ebe0a6c4894179874a3154259800f0bfa1094047c3f30411003e17980e503de091414287a71bd61e742848c6d09263e542da85c1010a316c63386511b4a155c2c8400b98b2091463280150f4e1eac6f58d930faa127c180860502d2018c1d28c55083e002c007808f18da02b463480e3085e1dcc3b28c6a811f05a40478c51031210d4635415986163882056c87102b2129c07a80ad18d6170c268866906321b020acc067094e03d4026801f01aa0bbc0568c6b074a31543b2807518ca0c541888c5918b6180c678850d040502b6143807580ea0fcc63185090cfd01d62588067009a218c2848c6b00ea316400f844718d203d4534407580ea02b463484b1074a3154026801f02b2) (ReplayFast.packedGroup 6 0x111c63540ab84220e9462a81ef05e6018c35a82fd0156111c63580ad0ee61d3c3c78c6118be1b2c1548c6f02f2315a056c493125502ae0428c670102314c0418c5b015e0bcc17e88910bfa0a241d58c608153142463240a798a207ec1f840759ade318a023c013152d00be5dc80df18aa0bf462e83e118bd009e07d81588043004c00f804d00420c2c729402198aa2ee462e8011091a013406a802118b2009c03a8203005e3b443548611123500be1b38c55177200440a880b3091a01342d7802f0aae245462980471c5901d65dc8171123900be246804d163e01d42d7402798aa2ee40108c590022054458f8739005e12ec01380758356319c24b8c650c2214240ee829718d606842b083910651009e48a802718a500be02680ca804300440b880ab016602d4007804d103232ac1b38c610042245462980270b623b4447a8e830f3617f44fc4027816612ec2ab80471041008639c848d009a03540078b1f07520084633849718ca009c25d85130a32159475986e90e4e19247cd40279da223dc74185691d6500860d588f708fd004618a831718b232ac630400f809a2c7c0138021005e0044628800f18ca03cc6298115022e01d4246849f093a125c2488c6f18da319c634856b08c2193437487351ad206ac62a85c3019631ac18a830b062e05cc62c8c5d18c202b46558bb880eb03cc629801118a202a407f8021004e013403a8c6d014e038c6378157096a03540648c691dd6398c07a8c5518ba2ee40b882dc8193029c03a8c6d019206dc62c800f18ca004462880a9022231540f7815c8223003c2138c6481c7003c63281b718b2181403a8c6d014e03240088c5101520084013811103de31541d28d9511d22ee2053c1b718b2003c632801118a202a405381c718de18141448c6106120c3c62e8c5b0b8a33c463487ab0faa0dea053c0d3036e316403a8c6d001e31940088c5101fe029c07182fd18d2317409d830b060a056c6378c5b0f0a18140a641c7836e31640088c51015203fc18b831118c2316c0fd836d1c9506de0e3830d18b6020c054830718ba0bf40088c5100c20c4c63081fb1c1e37f407f81b718aa24244108a7d05462ee20dbc3a51772071c1838c5d05fa0044628831318c207ec1868c5b01060c5405f807518da03cc629800f18ca02a407f890902d205d47338433036e31a42e48d68838f071c0078210838f01d463680c9002231440108027009a31a46ca84a718aa03540f780f5177205c40078c650022314405480ff1212021421687d281930084013804d01ae038c06a84a718d101d603a8c59001e0324632407583da31bc0f08c5d0022314407f8075061231841b68e391cca286a03ac1e118ba003c63281ed18de18140088c51038e01d41b68c6107b6317a0f6c1e118ba004462881fd015203fc18582f902ae1d240f6836d18aa0f7c630415781e6314c017815683db078462e830b05f2004462881fd015203fc484817114fa0aac5dc41e185fa071e0088c5103fa003c63280a902bb180c08841578106021462d8c67095e19440df846082233b1c53b841e81e7009c0108011034e00bc00c89f503c101d60078c650022314407f8021004e013406b80e301aa31a425384a318da1ec4633400f963e04440078c590c26182c452400f80ea2ee40088c51001e07f4636850902b9003e0178027004200640088c5101e60db463080a9022217f40078157009a071c62e89f5104631a407185c118b60eac0f0c4e30231071e08881e10c0e18340e341e185fa003c0088c5101e60db463086cb18dd071e01780190042009c0168b1f115d055e184830f18ba316c17e85c080eb03cc0088c51038e06b40268111001e004462883a518aa07bc03a827f18d2038c2fe8b1f18be0aac1548c5d18ae3f9c365808118de314c30686071b7d01d62fe830905220c3c62e8c5918b60bf42b1400f82ae2ee4079801118a2003c03a81c798c20db40d6c46b18b101d60ab8bb9091a04440108027009a01d406a8925062e14ba03ac0f500ea31a42498c6c801f055c5dc83a518aa04442fe801118a200640b4817314fa01ec63582ab05460aa407a892f18ba316462b8c69001e31ba0abc111002200bc00c8021004e00b458f815702ea24bc637860d0c0e22ba0abc0ab016604442fe801118a202a407f81571b2627e462c861118de24bc0ae418398c2249462d413b802231440108027009a04ea088c02f0222109209dce9501f63184721836d18b1044607983670022314405480ff003200b406980c1091a12c425584a5052e31b46338c6918b207f404280e306da318462f890902d201ec1ee8bb902e23152079c01118a202a407f80f3091a12c425584a518da319c63481fd010a038c3a440f380223144054802f0032013421285fd022231a40798bb9074a09fc07a8c5500f607bc14881690cfa3162079c0f318ba0444634802f09c610940088c5101fe013458f815d0a1231b40fe815b1b2604ec0b4817118aa3bac2e684d11d26090209dc2fd0bfa004462880a9163e27e462c82210c2204546378c53094227da088c01118a20444636850918d623f41d2807502e63152089cc6d0a121124635411181c600bc21285fd09c6004462880a901fe2c7c0fe84930e9202043228c5318b2045411040f38022314407f802f01e60c1c184830518b2318462d84250bfa))) (q (q (ReplayFast.packedGroup 6 0x35c0058bb900be039c35e876c801f003462b800b177200ec0798c51000a035c039817118aa112c775400d81e6314400280bb00162ee4007800d02e23154775843f18c600446f5802f0106021462d89b318cd00be0058bb9000a03cc628817118aa3bac0ba80d71f2a31b4284820e802300140798c5100162ee4006817118aa3bac21f8c6300b600bc07b8c5d0002035c14282830bfa039c0088c650d96023c7d08c6e805f002c5dc843f18c6001405d80b9001e090c019843307e63192006c0010d7a003400ac00501e631440f78c551dd607f4636800b1772109c22488cb18c900360048c5d01e6314400587ff1771002600086bd01e6314400280f718aa07bc06b800b1772017c6744001800a035c0058bb900be03cc6288c6103f600047078e1b1bfa002462c836d002a00347b94009805e03cc6288c6103f6002c5dc805f000a035c000876d0eb6001c6318009006a00ec62b824b000a02ec05c800b1772003c01983f31235002601780f318a231840fd800b1772017c00280d70002003c0268de111be01aa003c00b177200f403a4001805e31840798c51000a02ec0078083010a00040048c5b18ce001c62b824d07ea318c03a875b0f4200541f68c5880eb001406b800b1772003c026843f00e63bac0554007800a001c035cc55015e3baa003c00b1772001c0798c51000a035c0b8861c805f03cc6288c6103f6001406b80bb00162ee40078367005e31640358083010a001c62d8c6704a601d463183f518ae02bc7758c5502e205546f68e3280eb00140058bb900ea317407d843f18d101d6035800706ce03cc62881fb000a002c5dc80751dd631540b8839d02a901d6005843f177101ae1b3800b1772112c00280d700162ee402f8c691dd603ec62a848518b900be079827d179d004600280d702b90016008800518d202dc632800b177200bc62881fd022500be00280ad18d100460028c6900162ee4008843f18c5004605b8c6507e6004462d808b000a31a405b8c6500da00bc026806b084a249406a8c61062203a2035c00b1772017c01782fd00d6316417980b718ca12ac63384b118da3cfc3da800518d212cc63786b3063d00460028c69002202dc632802f00d63164179800b17720bf402f82490b823d0c2fe87b3087e318c1f988911f42319c5ab8c6e800b004405b8c6500da00bc0358c5905e6002c5dc82fd009a1294002801f01aa0c4462d80a70b8217f42228074814f001405b8c6500da1294026801f01aa0c5c0544005816e3194252806d00162ee4017806b18b20bf402680050152249462d80b50bfa35bc631803d014e1f6c3af8e1b00e6039c72440a7816e319425280b50bfa10941f580a718ce31bc026806d000a02a44928c5b0c76004422a40b5814e319c63780b718ca1294026806d000a02a44928c5b0c7601ac62c8249005e0bcc67887a31c2e0afa002c0a718ce021405b8c65094a0044036802f00d6316417982fd009a02d42e08005030502d6017806b18b20bcc17e80a718ce02140058bb900be00443ba87a918de3b143da80b718ca12942fe842507d602d2002c011005e01ac62c82f300162ee417e805f001e0134421883d000a0d9c1b68de101923142054cc6103f607fc2c940a7816e319444885fd00d602dc632802f014e31840088c5905e6002c5dc82fd051205bc62840a7816e3194252801100da002c5dc802f00d6316417e804d124a316c44885fd08c6158c631844318d614442848c5103fa31b2008c0b718ca02a40088c6f09361f22008c04d016e319403680a9091a00bc0358c5905e60bf40058bb901e600440538c61124a14ba054c0a918da00bc0358c5905e60bf40058bb901e600440538c61016e31940368704815300bc0358c5905e60bf40058bb901e600440538c61016e3194036804d0926128424c8c6918de319c18b8e00802303cc628848d016e3194036802f00162ee4026892f18de02a46368493093231a46338e01112200443468e6918a902a605b80a881e702dc632800b02de2ee2073c367001e01340b4815311b9038e24b8c67086231a40058bb9085a1c6a035c06b01bf02bc634406b80d60c3462d831518de00bc17e800b17721ac41f68c57057a18ec3f6406b80d602dc632406b815e31a4035804d094a007c06a40b780160aea05ac2f7063e19d422a40af8016043a017c02f18b902ae46f8c54805f02dc017801f009a18043018c6f18ca0c2c5de402f80162ee4017806d123500be0558c6f003e002c02680b501be316430c80af1c8a035462d802f0612020c6788c611c36002c5dc844d18d6142449787eb18d9037e05a801f00162ee40268e430846246a064c16902cd02d60058bb9015e246c00584c1177102be00f800b17720134069843918ca208c07340ab803e002c5dc804d004e039a005c8710bc602bc637801f00ce02ac63480f5009a002c25280d518ae06b435882ef05fa0e9462a8601048a0a146ce8e1b059a1ee462d878f061e3182057c01f00ce02ac63480f5009a002c25280d505fa0c4462d85e30f5e315a005c0ab18d203d400f83a518aa019c0268c65015e002c63784a901aa0c54188831718b2316c6308cf11c361ee427488c8801731940558c690bc6315c3f38e5d08d6002a057c0f5003e019c02686030bfe316463783151c4102ae0d680ab18a202b62188c650a22) (ReplayFast.packedGroup 6 0x197403b82a1051a007c033812d00660464121862f05ca285c13085ba825b23ac0f38ae4823304ac403836081cf1b6436d811881a7153438e402d805a04b40278aed07e6109428f851701a6030403d816304ae0a5a016c04f07e60a740338251050a04b46a68863084a224406380d301a20a5c016825501ce07741da412d850a013c14e806707e60a243098aed09ae151c145812d04ae007c0194285809e0fcc033807b01720304212828d05090a2e47d828988360a1e3368ce0850b0fcc212860b1b2e2bb44574251809e0a1403d804f05160fcc1498251069e0a846b684e310b210944318407083a01bc4d2882b0a5a06542a6854b02323aec0d3828705120a543eb87e3055a18cc55042ad831e18cc55f4295889e18cc25e8ad285132a7c55e8bbb0e860052143c6290c562b645538ac51776163c3a18afa850b0fcc0278aed00ce02e4060834d084a0a54305828085071c442938d290dce0a0645e894684ff139c272803284f7003425789fc84d30b143e341e183c2174a131c0bd01a21342124c2491b09094e26f852481f7020c1788e0e81df03ec26840438b061324363848701de121c02184808127024c7028e10849f14c47ad424d84e2092e1978ac11d9e11dc176424990c634a2123c4d704d104761238af9023e0474517424792aa24ec091894c848718c427a422f8bbe2b6a115c631137505be07c816e82f3045c0bc40378dde00da0f6c1ed0f85089e3388fd0807b1c3401e42238c2218d2110c195106900a67b080288433152c4d042118e1a299a107c4af1065082633582c28407160c7a842018cc23a820ffc7090da507ee32f8aaa83f301fc54041f789ae2aca0fac3d5138907be317822e83db3ef460141e18af21b420eec4d71b9215ec0e041c780ae093a0dbc1930f4906a633583fe82f32fdc04c415d8ce20eb432389f482a7281c0a98072829f053c7e58a5c829f05e40a7815d0c5606a20a7c14f1be629720d6c58507321aba0d5c5851b7506a60038a54834323c417641838b0a2d420a7c14f106105be2548004827b04f4134414f82de053c52e416f82de152443641798c6229320a7c1790306263c1de814f13b1060e46288c302de160c0b98f51045a203a0bcc16f047205ca0a7c32f0cd6053c46188c50d8e1b0426784c70c5603543468a54829f053c515858102de08b40bac5430ba1053e52f86f502ea089c100822b131e053c4a5886b147105d60b781738b06267a0b7c4c90cd21afc25a8669118623142cf883a82bb27641de8099131d056e337832b0eb105660978d4d075d031602d80c504f5055e6878c8d05a2346206ec2d901ba0c6a0aac5a90351054e25489811e3603e4002414d8b0e13f209ec5cf1486174209dc2ad025f0c4c14b41178cc63582088c3c706962c82075c3cd01d63bd2087c23b022504362d38ef481fb17b474340e9896a0c5c109810f03ca02240f481090026043408b86f10dde03a46db87f302223b442ea80fd032e012a088c739021e084c08881e481d3045c3908013062e084c39c810f03ca07a404484b5025e1bb437787210de2032c5ec80e9091504be0d583ab1d21045e009810d021e29fc3934115877228b2089c33707d104460dc8e1e821f15fc2c284ba821b1ce41098d87011207947b0857f1c3d03fe1e88ac312f903de38385a101e71a7439d40eb87ca0f8c4b5873c80db01b441440e980b2088c20d40e7805a00c44d8841a81c704f4097821e81bf0d7470940d78cee2f22064c7070e7d02ee24c8eda816f043445c40b59cb621d41d740b382120702057c395113502b63928f6c815710a405486310c562b72054c42915d217bc2148504814f06543d2408f8cca0b141754075864e2bda039c66b111901ae20a846c80bf0f1c357404d89c21084293403d8bce108430a403b89921b1a017c67105d900861a1838b0712388c1f1401595a2163c579401186660f8a007c4d71591003633282c50cb5002e22e8ea28013198c3388098800f19bc1388ce0800b0c5c79b400382020db43a6400180023164487800b17723174001891a8003000400280bb0412037a001c00105ea31841788c5b05ee31bc1798c590f9a3562000c0050002000c0078eea800700040058015000a03f40038c6718aa038c63280f318a22ee40068c5900061d6c3be87a1112217f445f8820800f03cc628800b09361264004400398aa003462c80f318a2002c5dc8171002a001407e80110002038c63280d700e6001c0018c631ade17f407589f8801b23540798c5100162ee40b8801518ba001406b8e330eb61eb4010800d18b500863b1874f002a3174008800101c6319400280d71ab20ddc63740158002001407d800f18d1004600083670022316400a849318da038c63280b301e6314400280d700162ee46f7850902e900560798c51000a002c5dc8c691dd603ec62a881918b900461b380b301e6314400280d700162ee41f68c57001e3bac62a81711f5638ca007c0e318ca002c5dc849302250026637802118d90006000800901e631440058bb902e231541ee8c5e80130054004400d848e235a004c0010012316435e800501ae002c3fe8bb88013002c5dc800d18ae091400280d70002003c3ad87a1050600443d6800918ba235c62d828501e6314435e83ab050207d46294011801a315c122800f0eb61e841418001000a)) (q (ReplayFast.packedGroup 6 0x2b6c007828b07160922185c7110dda007c330859d04020e1c201834b061d00560078397002a09c413a828b049318cc3158bd314ad00561cb866d0726058c1cb85f7120e0efc007828b0492152c296830b0c6618ac5798abd002a1ada185c3970dda370a145c7110dda007c2ee829312f23ebc10884230f960a2c17283170cc20c2c353431784ee099c019430b861617e41d8832085cb007c670840304ee00ca145c71105263ebc2118979003e0e4c1be8317150e09dc2ce423d8e2a20e43f187bd08760d6203cc23d1ee20f942e8828b0ba9010e49c86ed003e17d437186dd076d003e1cb8667049a0e5c00781b500861bb42c18c8f00f1010e3aa840f158e199c26486c705be0f643aa805b0e2217741f686ed003e0b946be8042870f1bb42ef87ca851f09d41c541ff842e374a0b7c711070d042e1df83db1306200a009c01f0215003e00781ff072e199c00f840311de004c0b2810b80660c1c2078fd4802723bc33384030dda007c12480131faa0fcc20040d3803e17ec20782ac801f003c0ff8713072e06d4333801f0aaa24e4209858710b62abc2fa8201129e015c085830711160594388838114de203414640119fa6007c503807302de0042007c39701a6151c00740d3872e07fc0b186670dda007c06982491faa103c20b84030802004a124c5e10491034e1cb81ff0e221c4c333801f07a2103c20b82c308061d4c1c98033051e2c8427184010df6084c1448ab5096a21d42ef80d2880335bc7d086be87a3058c38881ff072e199c389801f155e17d410086e30dca17843a98381051e0a6442c86fb04260a2436284b510e90a2626684c501a90a0619c8ece83ff0e5c3aa8ac700b6007c20782c300b61774376801f04ce0a0203cc3d10cd213243c3804280eb19a403a801f00f207fc144886f01a90b8610b82e0872f0e5c1ffc3c70be50fde0b783e887eb135c29543f18c562b820aac4df02a90fb634584230c290fae339868b0d1a200c14480d5077e26121f0c01f05122bc406a43dd8c6204b21ecc65f0d061afa08ccdab01320462058c6c501620e6639086c68287050c1cc43d58a6a21720f6c66903d90f4633488d2878b1bd42c78aa287871c9436043b7838e14021d8c05b15250eb63188a3e875318c452943a78c622a721d2c63112cd0e761dd89c0873304cc019430d896a0c321cbc71301560e261e3838d11a10e161de8a0486ff292c1bbc3bb136d09664d783bb147d038e1ca889b068a368c132827313be1bc405b81cb04b2038c2f2813302560dda0e5c0b703950dee2708258822708fc0894377868a368c1ca82731b56226c084814686eb0b147bf437381961d1208bc58b022d0db63348efe86d71a0c77f403b8cd200ea123c543048d04f62c084d71eca150c09e41ad84723d840d68182869f1a547ce84ab1d810d361cf815283bb06a4377858903b90cee34286be866b19ac7584327873e3b5a02ec05d0e790c8605f831500f60ac218cc1b105f5082e2d580d481e71c242d580f281a3030c06780d10416081418c847b1ead019e19c83cd13f626140ff806681d71c241cf80ea863f27ec181c33706050c6e2b481c106a61dba141c23f01a9004e009828284ff004c13f40eb802603aa140c0130501034e00980d2838f004c0e3416f802605ba0d6c01303590576009815c82a7004c0a940b7802602da18cc0131f19087e009821e84b3004c12c40e38026038a18bc0130ed1019e00980668627004c700430f80260fda013c013004d00160098004861b004c5bf430780263c3a082c01302090c1600988ae8607004c727430180261fea17ec01315e90bee009832085f3004c1e842f180262792175c013149104a6009812885cb004c3df42d380260b4a16dc013100d032e00980ca85af004c29f42c380260d3215fc01317c10af6009837e8577004c4fa42ad802626c211bc013046d0a760098ed0852b004c6ca428d8026361a145c0131d290a260098db6838b004c6c440d580260352019c013006506fe33581ec8013002467341179af6045c011415f84be0cac0af40fd831a0fa204ac01314da06fc642845d0cbe0eac07e86591b0e133404a81c4850b0b1430f800c84c321cc31e400b80160eac536400b8cc6117400586590bca3a0a12bcc850dc615f422e800b075615ca12ac6931431094600984568487192c4274235872e08f41f242198cc632020f3c23107d107766478098837719a46ed419582e205ac57f415f814600ba0abc235080104b6400856713a9046626c8d52821f25fc1dd89da81d70f344fd80ea81ff0e7c08740e7872e3712069c6ed132a22ba03cc3d91585019e07f83d10b9100b6016861105423cca016c06700ee0a340698087052201e43058613005a108c06a80e7115e1c8439182191ad61202073c0d300ce01dc146808700f20a4421180d50c26182c07340d3851a0a4403c80770c16184c0338423003e035406980e780ce00cc271815f06a622bc0dd80e71152065429140d3853a1844150801f051a01dc305861300ce034c08c8ec10e4222ba08cc1df115e1c8417640d38c160a8c14e86110542034c01685f90cba04b408c863105ca18cc50485bb02ae22c416681dc82330a7401685f90546034c308860b0cba0a8409682e502322ba4505815711621ac40eec63b1a2d046614e802d0bf20a8c06986110c16) (ReplayFast.packedGroup 6 0x1a20b2c27300b20d920b1c143057a0d92035c347028601ac16d415f872a1b9c26e84db04a105562e485ab05f101761e6805c82a70f34064413f843616f2094ca450a6228b208cc4a90d4d00960128572822b0f5c561410b819e0b241e58ee881ff0f0c1f183f70d8d034e1dd88fe80cf0ee449a4013877225c2002c0050026019c38980cd968a02aa009c00500ce033400984ef000a019c066809900250336007866b05ce09b41978d4d05da0ac4157839b0091004e03380cd0cd21bc447782750806004c4dc83490dc61b741b18109178d03363158631000a0e144db409d8b2e04f2033c067000a18c4315809d019a292c48c86310c56292c069862b11c5027631586330c62019c002809d15ba03fc021c413008503fe002862b0c660e7404ec067013a06a408a409d813a001407f409d80ce1bbc04e866704f2042a04ec6311001019e08c80050c6218cc315806715ba295c54f866f04d609c456d85350bf6175c2f08407001e29ec1a086f9153e007c1ce8f6f0e2a135441c8abd0fc615fc7e484f312d2046c094809d1e5103fe335824d0c5618c41bb40678232019c07f41358dda2fda033c005065e281c03980670952396c7bf40ff800a03fc06981198c5618c4002811914962f0406686670662263431583bd13ad04663158633000a2f4c08ac62b0c62001408581150b0a23e41ab41158c56001409f410b800a18ac1ac837c81ff18ac318837e807b19cc0e84005800a00f4058c6711d61001600286330c6200f40588a0901fe096c0a940ff800a18cc318803d0162042c50440e38e7a02fe106831a816317741454005800a0cd401e40ad902e308c21c8d26800b001401e87550832199c49c85dd003e20bc01b4005815a00142778099000b02b401e80e7003e001419c84d3072a08b411f80bf01aa1a2c26386c4800b00f4073801f0672134c5738395040a36641b6800505fa03c415b82b5068a046405840ad87ba00f4056801f0672150c07f40ad81320f7201ec0e3000e038c5a2803d015a18cc08a89f0807b00f40718275026900f601e80ad0c66043c12e809882570524000403d8a6a04d412f80ad01c61774376800f003e18cc087812b14c6099c13b8099047228041df88030ce61c3401e8304825704ac0874135850e038a098c18f147504ae31f83b906420c3c4a1839f0a9606b2087c10f02620d2a056c0e30eaa199c376872708e602b2085c3bd045503fe04c8165030606ac1e483cb0539038e08586330c62003c00f80e3026a2a6453a86f901fe09b409589631e5e046c7138227156d03fe53a86f9149e03fc4b183bb10ce26ec5388ab681ff0c9c07f80f305f104d600f81be81c7007c07181348257007c09541358c6618c409a810b003e07b20a9c3b9149d042e08589df02c5042e0b181cb02160e9c1d483a50c6218cc575866b001e29e437c81210776389c4df8abb0ef206e40aa857f0b4a055c1f0410b839611d437a81cb02c618c4085863312c6293c54c8121077608f40af89ba8217042c51483bb04062672085cdd1107219ac41f88050fc61c34389801f140e01cc0a982030ce61a2c34684b70216221427c8a311eb6163410b80f905e2397c11685bd0aaa094c55642038cd6007c503815307d6042c1128a308397058c0e586310c66079c57541cb82c6072c31881e70c6614d454c41e7803e0d320e5c1630c620e7c19581cb0c66293c1dd81e71375072e335801f140e01cc00883330d1a042c1f3822905e1058e0b1816f803e038a05fc0bf0522142a095c39b0de20d146c8889b04ca09cc095821f0395058e0b186310e65058e124816f0492058c3198631077e200c339820306da293a101c00f0c62374441b87c1077e1adc2c688030ce61c34389801f10920dbc1a0827d06e2186430b81510846361416982030aa909260b186330c62092c1248a4e849718cc3188bc50493007c07f82d30d160db20b7ca9b07a9058e318863302c604d20b2c84b0131058e19c83e7025a08e404c40d384e219bc1254075881e2fe200ac2fb12c1003e03a8015072e003c14780cc801f0e5c00f801501a6135c0b2841908220b0c3cc830702de13dc5f8800f01a60de418b839681a7003c1968165072e00541aa807502c6034c138824881a71c4c2aa8397081e034c271816e82c70e5c185801502c609c4172416380ea00541aa8397001e058c337824882c7058c1c985f707a6241a069c66d01a501d603a800e82cb003c1968165072e19bc18bc01506160b96315835882cb0e5c2fd85f50dca178400f8317001e1c2c0b283d307010a2e2098bf8802b0e5c37685dd0f960a4c108866d05c9003e00a800f072e0a3c14580cd8c66033209fc3b90b710056319801482630d541dc810e80871624336885b155e04c402140158c5600541cb8413001e0ec400a84d7072e007c1dd89c119a204c409f83070c450ec6007828b072d017e1be89d7077a0e3402f898c870f0ee44f8430f824214e411e40158c660e5c007801505160a3c066c62b14ad00563198355061e0e5c00a800f05160ee431586ed019a283c2bc8ef286fb275c1de809913190d661dc83bb013225ea1a5c3bd13210c861dc8099021d033652b8a9f15e62af40668968861f0e5c00a800f05161c4c00f8555061e1b8c2f0816f055b0c5c156430f872e003c1458adb061e09d4124430f872e)))) (q (q (ReplayFast.packedGroup 6 0x7864a289dd024227ca0e0c94507720024033c0670c623f2c4a641758b0205d209cc58311f104c60e082e882570474095404b8092012a094c1290432089c117814e82530864113814f0cc2085410f86ed021e04e4094821310721f8c0f08130844f18dc002421f8afa37c410c421b85820f241d942198c62293a10ac219149e085437781168433010c10ac5870dde35ec08742139aa2003c5104067929232f404a806683e3085436483a103e227ac008871904261b7456d8a88842b2a4410a8631151108560f889eb0012289c09a856c84272a2c3108a8e83e300245f7415582aa39da0eac3b903e106a63c781a90f69072e16c80d8838f0b640f841098396026203ac07505590256376866f04e22abc1958094816b05b406c40a982122f3204ac72708fa0bb2044c00914b2084c04a83cd042a0224335892300e6281c25482d3038e21d204ac2150112281c054821501120ccc04a8aef058a1a1c0d6409581520024044821514620ccc52c89230c6e084c254884b044a025402380b507661b6c0ea40a9811201cc10a408980122964054821280433bbc1628a03050a2ac401086e10766228425783011aea0222054c215026a02a210aca11077208520eac09914620754612421580122962109c3bb1385082e4428631023903a61dd89bc810f0a3404380e8840b02640f2c38907fe0e4418580aa83af075c23241c187560792008c3a1002104266588cac809707a40f281090095059e1e6816702dd02de05b81c110ad080e2c782e083eb0ae42ed41ed84fe20b20f0c4070401075e233891e81170eec49d402b8116021c1744017802e00aa04fc41b037e027a019c45b0065072e331858b108e072a076c58b0ce21d5c7828d7b0db60f340eb80ed1dea0c3439e41db80e6011c503416782ce09a20e5c45d0c7904de09b82d2838f0b1409b413f897a04fa0ddc6710b061e0439386db0dae06ea005c45d001a0a14371800a83770b14777827b034b2284169415d8cbe0daa0acc5350ded02e64fd815907cd017e31883f0804317ac010401581720052022c00900bd000e0228002812b1a3c15f400b812a002c12b4089811205720a3c14707720eec4ba416f858a2ac423841658dde05920b3c2c5050a0ecc50184af06310596332827882bf057c2ea4163871a0f1c76b4159845a0a0a07ec4bd078903ce07980fc826304c4516414d877e28c20a3c9d1077a261a009c3bb0025050e0a1898881a7034c4934067828e0eec0334147927a0ef449b4143877a0eec4e9410d8e12043209dc5a301a9036606c8e9a8267083406a4041848a0102097c18b0a55044e34d869901a903f606e830081cf0f3c34f40d184020012052c0a50561023e051808e819b167400240cb85321b02015c02b0836255a05bc0cf10c102ce4488d6d0ca902be2e185cd042a032a052c04f1cba215403d406d837215fc272845f0ae9015e2aa83f8806f2d6c319863112c5008622d8ea280130e5444d80091b220a9c07e4009804200241ca86af0de204e40688021072a002470a86af06123d8408980d50b360dca004c0090043015c1ca88e500ae1c4401b83df004100de02b8037072a1bc403680a50a960692052c71106860e2c0e58299070501b62a18581048e18e439340579dbe09b476f8037072a2f740528f7107d208b4101805706c21b9c3708349068e0cfc1ca82bd084204ba02bc037014a2f7476f8057072a3dc41f4822d0406099405b812f0e1a01b2052c0af1dbe0d6c5ee803704ca02941ef81e0814b0c9401b83950226015c11a83e5045a03542cd813d028e0424281406d80da0cfa035c641141500de1ca8f77006e1c441e38020806f0e5444d8037072a05bc052813b04da01ac44883e307d22f740f681db0906133426282d2814b0ce401bc037014a0e540ac40a597ba01ac1ca8421014a0d941b08349057902960358037072a01b637882b700ae0d6c13281f50c160ad201bc06b072a03bc5ee803706ca0d8416f834900da120c1fd82bc806f00dc0358bdd02de2244192832b014a050c13a82731c7e120c131882280d700dc5ee816f00d619a47e8839509a60ce4573813b04ca09cc44d86691b02059464e80b70976223c6c6406b82de033201bc0b309ae039c1ca86f117ba01ac0a6850f197204cc01b8143038e0d6c1fe4143872a0d7c1a3812f064a050a01bc421006d02ce2c381bb01ce0e545ee806b029a32e4099816f1dbe09b413282bd025e0c9419b82df0166098c6bb816706260fd436e84048167120c22d84590165050e1af82b3068e0a5a01bc143006e0d241a3816282b3226c1ca820506b609940ac82b4840b0e5409d4165993a3604294406d82ca01b2101cc9d13ce059a085c10b089a11042238c3283eb22741bd803283c308641e483cb019602cc42b82c90b2e04240f041f18de61c7a0f6c6691bb611cc36340d184260342085c1ed087a111462540b3868a215c08580b283db34f42258c34837f016420d413b86be0d1c09d40ef894a03ba097c2b5025e0f8a09dc13b07c5057e25385d0829b13ec20681be80d7161c0af814d09fe1034099806b04a1018e122806313dd050e37285e70bd2050c1b041cb86be0d8402b8d7e837f01ac1b040dd8b5a082a035c6e700d501d62f0807480c70bcc06e400380c6000a0d6c9fb05d506ae06781f4835303940f8406981f2) (q (ReplayFast.packedGroup 6 0x52410580c915fe05c459c407192b618dc37686eb006e1c8c37787210de2070c04f81af00ea0144244820f01b601c42228b6f17422cb45c280c716f5036e5828b0715fa2c0c5878b0901b6031e17f876a80eb031c2228074818f031c58881771685039e040808a80ef0cdc19c80990dae1b5437582a10556186c211801f060601dc41a808b01ba012447b4077803e1bb4377807900ee098c71f8b9b087a2e52045c7230dda1bac37787210de2052404540e38daa03ca06fcb9b08962c32064c6ed0dd61bbc378820b166d0306211861a817f1c8c5a4895280f31c8c2a5807881330ce4047c6ed0dd602aa045c20b03ed016602c8e3e80eb2c040ca8b0280e70d1477483b5077e069c1714067809220d475e405d800e056c0fa808880af14d406f40278132075a00ac015012a009c00a8cbd0e121bb408683cd1dea038c4e54027802a2f8c65e87090dda04341e68ef50e7a02fc6d4835300e90056013801500ae026400a83cd13f62b54060405781da0052013c015010200541e682390b0a3d8442581050b42009a00ac10d002a015402b83cd02de1c240d5805c805f220c017405780aa011e0398333140e19ac04583cd035a21fc047804680ab00241ee404d8c6221ec02a40158c6205b402680f701ce0f340a989fb002a04ea026c3cd0c62039c38980c902da013403389fb06560f9c09f82950162015a033c631064e05b2026c63102da0c9c318816d13f61c1c39e86930f86088c064851b01ce0cac1f3813f052a142402680b10216220c15840558252262c03380550425041618f83e68107020c10681c481bf14ec0f84025804a06a2001c0250005033e01282dc8147009470740978cae0222047c6df10fd022e34883230d8101b6090823c80430f3403682550041021e04382d505b22e02043cb6905a22daa042c0df06ba1b3201fc177039a00fc0f9821c804f1d0401385d28107129c099401d9d5a03d400e4081819e0f2c0d88a2480ff27244e38677139901f6004806700fa0ee4058894480fb0024033808b038204d44b2896d00120ccc3358f7f0b16028c0d0822503b501b61e68167058a11c450180970766083408940538162052405188f0804b0094002805300fe0092029c081004a01f4004808100a600941408a6f0106001400780d102ba118c6b78477039e29ac0364083819a0092040c633004901fe315865f06d6073a03ec6311219014e46386a3077604d44494025804a014c004807d004a014c38b80090aa614b403f80810d42019c4408e85023e15e478f88b481031c5c00485530a5a1bac35d88d90102217c2ad88648103048478f83bb111101fe01280530e2e153c00485bf116501f635d855c80a7021c48886ed00a60094040808511b223cc03e87f500fe157c473858d0b020024782817480fb00940438911027224b403e8929010a020c40d86431e0e176c49886730b96073a043c05300fa24a40128edd103601fc54288e680fb01f444b8087077a22aa043c165004901fe03e8897004a020404287f507763b2446688f30de2236203ec02500fa01fc10f808712520b3c36b827b0cca0b1409b4087843e01fc1df80250b0a08e40428083079a0f2c1e383c91262236c37e8845125a309433583330db604c416b80971f0e021c361407f82aa0094425832b04290096012807f011e048c43b810500120f3446683bb1552225a082c02500fe023c0aa80850102009403f808f11e604144738ec90fea214c4988143024621dc08888db0dfa1cb4339895d077e0eec44b8231042a280c51889290f2a24b20a1c02500fe023c479858d0b1e1d1c4984123804a01fc04788f300122334091810511cd048e09085331e3d0416004807f004a023c46680b10429023e00483a3011e041409187170dd60eec2a28179110d048e38b85451165041635d87170a5a3c7c0828067023e13c44404105810a020476487f10fca1c5c2968f1f0dd62b2c091817910bd023e37588b50d760eec6b0888880ff009448188ed0e2e14b400485450746050c0f8886902423c7a012c02500121aec2be8e8480db021403f8c951905014e00486ba804b014c4948009040e225c2bf810d12620204042809903722e8c10d815711b61bf4036892d184a009436d8b5f115212b4082406d837224c4040808500fe020c3568677108a0efc05182610766083c63d405380122334103889700fa01b40dc83b911560b140478dad03f2014c15d421f8012233410ac3b91155081e1dd815580122332014c33902d200ec01486690d8d00a64c083cb07923c6c07c824100520a2201dc33900750376377855506522e72046c7090e8e0f342d385ad0b5627ec0d582fb01ba08ec43f4033811a00ca060c0c10e120c040aa869b01b907de5a08726827f081c56740558a7a04fa017c41b00aa00ba0b6c0090259031e6598bf302da3262060c0c1018e1a640aa41bb9e5604220b2c1650375060e32f833a825f04a453040bd825e155200ac0bd002904461c7811082eb135c7b2854302ea07dc0c18da10a49084e1098143842a291400881428427291c3188213147d0866195815b04e228ca10ac2151482050c003862f147d08561098625147d084e04a81438286291410a86291481050e109865f0286291c45d80fe842b050c3648a4681ff1bac3938339074203fa0a1c143197a0eb2109c0990285) (ReplayFast.packedGroup 6 0x124033803905da05cc244820f010e06cc59f8b4316762cf400085f1008100c64488480802f005c37580dd003e1c8c3908031172e10d42158431173a2e545cd80a71cda06240fb8b61169a030c0e48ec3024900c600b86eb01ba01c45c3801f0e461c840128b95088210f45ce8b9b014e14240cd81891ad607dc5cf8b61169a1ab407281f300c207243bf87851bfa1f643b3874f024a2cac2348b990f1e0fbc24c8b93017603ec5ac83ab1705009600f86ed0dde068a00bc01f0dda1bbc00b8b9b087a10c45ca81a3172d005e37786ed0e421c8c00f80f50952009400b85b10dae1b5437580ab00622e54061804f1cba2bb40b48b970c3610d418a8b9d01aa029c05f81eb03ee13ac5b040318dd6009437680ab003e03d4038842b08822e5c5ce86110a96142a012c4c900b5007e00f844d003e0094580805102c22bfc0bf8b0c804b007c2968151004a03b45884025803e14b437686d50dde1b640b0852700b22bfa00fc03f1632014c04f803f0dde1bb43908723002e2c640298b1300ca01c45858031003e1ab436386c108c6133458a828d092e2c3c0128b0d018e2c0a01fc03100e21bb4377803f088a014c5c78ba7028a0fcc28d8b33037e220c5a98b4700f22dd2029c509006100fe060803100e21bb437586ef0de210e45d68b8b00c6170c23b8555165e05a406c82cb05b203145b840318daa1b64029852100c6007c264803100a600fc22680ae807f024402980770062018c00f86ad00e21c8c37686ef0e4211dc1f98017037e220c017814b00ea2ccc5a38093007e0bbc0348b648123014c0188071089a2e3a029c6ef0dda024402986d90daa1bac031801f099202f41f9847708c635bc0fd8e3f003601c40178e610e4615bc36d80c71fca07a405b40918062007c0318053088a031c03886d50dd61bbc36c8b8916c6038426480bd0aaa14440b48197169e3c945a1407780a600c4031801f0daa1bac37786d900ee2d540488bb50a22132405e4091889a00c203bc07117221bb4377844d087211145da8baf1752031c0a283f316ce2cd4441817100ed014e00f806301221bac02984c901b9014e03883e90e461c84029818503ee05845ce4091806211141e0803100e21c8c37686ef0e422d345c38b95028a0fcc4418b2b037e2db40fb807985b202d203bc1cb16ed00c636a86d900ee149403b8b1b00c6007c1e084c916021bac3778555161a05a40fe806100e22c2c063819716062bfc07280910f0a37f43a78deb00e22c2c00f86ad0e421b0401885fd0d061a343088b0705e6287c678831d160a2c241658ee28063007c03887210d822c2c42c889100622c541c9877b09322c1c17980a280ef018c37586ef00ee014458c85550992007a028c07116161bac37787210de2058457f810700a2384c57e82ed038e2c1203bcb0d031605fc58c816115fd018e00f805b80e20e62029c07102fe05f41f4401f80a601c415886ed0dde016c0318b11003e2c5c44183f308622c4a031c01f00ee016e00f844b00b601e45d2405b803e112c02d86ed0dde007c0298b7d01321c8c39083f3028a220c5fe8b3116e617f40314099803e01c45c6844b1615014e047807100a62c2c00f844b1719014e00f809900a61ac435a8bb30c22007c02dc4391755014e04c801f0dda1bbc03c843908962eac5d28e3f0c22051402d8bb31662014c5b94099803e1bb43778b170d6a01e42188b111626051471f861115fa016c58e8b0500a70bdc049401f803e014c03886ed0dae1bac39080ab0562038c0b480ed01ce118c23b80c90caa184404c80db186d03b622084451631039e588844d174d0326390807105da0322071c05300e21bac37682b101560a4c01b801f0daa1bbc36c80e30c22027c730867a81c71bb437580ab003e014c03886d70daa1c8430a80e706d2038c29b82ed1632051405740e78dae1c842a080051632195423180ae81c7007c02980710dda1bac1b4806b0a6e2dd458c8b8f05b202bc23b8b3281bf18cc504401f80e202fc00f83e6819300140ef80870191036e038843901b22e2c16c8b70803f014c03882b7073e1bbc375801f0aaa130c26582d2810f01c40438b2916460b3459340c98dda1bac03540bf8dd61bbc2e680bf030a1552063c6eb0dde17346c540bf81f235e42e684d1094a0f02042c6eb0dde15542e183c080eb1bbc02b823280a7014c02d8aed017e0a6c37586d50dae186c37680aa80a7027c06380bf088a110458c8511073e02fc39186ed0dd61bbc37880370aaa173403a80530109031e05f86ed0dd61bbc588844d174e14441cf8b4f006e15540b885cd16c502fe0638b0d172a016c57680be818f111458640c3972a11dc59540c180de027a057c445174d027e04f81271625027e215843916210266597843915f901e62228077887a2c5a038c0990dda1bbc19c8325066e01dc038829f161a007c07180af1c86037c060842101de08b403c84450116027c5ca40c180e20a7c03b8b0d017f10e45cb40af8dae1b543908423069e2e5c0ce843302322e6a038c0990dae1b5406086db00e22094181407180ee0ce40618071073e01e413180de80e301dc19c86eb0dde01c413183290aaa2ec42258b1880e3026419b83250186038c19c86d70d9e1bb4375803704221b5430d80770e461bbc378822d0b3e02fc2e9851101ce0f6c15280af00e2))) (q (q (ReplayFast.packedGroup 6 0x53c4cd8009029e010c00283b90022284a002c005001e00d2002c013012a00dc00240138026005400b800901a611bc31983868027004c1b38038802b14d400280130df21c5400b83b906ce006c00a80250fd220dc6aa88390fc600b413b8267009e2f8c0f64013803a006c00b8015000a003c06880cd080e097c1dc801313c227a44f1804d007e08f4015811b0376000a01fc00f10fa00760c8801b803a0154276801d040a015200bc0090c6200fc00b801b025900de0f2801c8037006c00bc095001200fc0228227029e005c01b4045801207941c483ff008a189c087404f8006063c20380d0807f00fc0048633025100062c58000809b1bd437c89e8807b002401e804d00222b342d88042809b282c004862c8097000c020c57d008100060008e74809300046ad4043800205e2020c0011af500fe0008e92807b03a45284039806a00b4004801d0e2600e40ac827103a900e601a8015005a097c0128009003a1c4c319812f0c7e09c41c3806d0772250a01ac02d003a09c40128035001200de319810e806b010c00e403180021c9a016c0cd003900960028017803a177c56d801d0b3a009400e82010bbe202409c80570cce0024059802d002e19cc00a8a1d0402101c09c8f190e2a000c41c88370fc6355401840178bbe199c2ce86c503a6005a018c015031e07c40e8809a805b000410086671f7500ae413818f08a21f843bb8d550079009633085df0d06032c367401d8012007400d8025005618c400a812d0e660ee437a894113da219c00181e3021100ae0048631004a006c00e8015005616040968733077208e404089410a82150c09e815f0b1a2834082402b8c6200ac00480250036007413780150c62000c39983b9025a27fc0ee80fd141100ae004863100360274084812c804b0024318801b025a006c00e846f0c620ee406f401b803e00543188011003a0024015826f11c20964012801b000500966e8883f100a20dc6aa86f50b1e166407e8731042e0534026401b9ba220fc4028671003606f4319804c80370054318888511c200c46e888390fc6006c1278025000500ae004801d0022007c01680570062005431888e10dea19c4195802b073e001400583e307d2000c1df8202806318c412c402d803e18c4008800904b2007c00e8031006a00b40014035803e18c400e81bd077618cc4dd4031803e005431888e1003900b629d8dd1106e355431883c501fa074425b86730e0221ea012c0011b85007e0008bf6803b18c4004801d0c66293a00ec0090c6200140ae8bbe803716dc5144017854e02b2001c0170e2e152400081790005005e00b800500360cac1ba80028037005c318801b0012202a00dc0170006002400d81b50c6628ea00dc0170c66000c09a81b512ed00663398679012d005e0008003022e32f455c401180023572001c00900060eec0a38011012a28d2008c003077618c451e81ef00060eec3188a3d028e0eec45b866b01fd000e0a38003135a08644d380110c5e26aa001c1470c6202544d34001802e000c000801f0dda1b5c36a86eb01560a8c30b40038006006421a8b968033000c01284411729000e00080710e421b0400180010dda1bac00c85110ea202aa00cc001003e1bb436b86d50dd60062001c001003e1bb436b86d50dd6000c00b80198156185c1518b9c802f000403887210d81000e00180010ea201c439086c1011d000e2848001003e1b5c00b80190006240404282a30d9e0072001c019000201c400f8169033e06640018bb7171e2d4c5da8b6502020bdc25080ce8033006c00f801900e20fa200dc00100e21c843608017003e1c8c37686eb173a2d3405380bf006e07dc0b58b608033066c5ce40179202000400f87230dae1b5437586ef0782005c2108617084600b438185550ba60a4415182370115005e01287210e4600c2001c01f033e00fa000c017073e00640018017003e01c439186ed0dd61bbc39086f10552012402582ed023a01440958b3b167e0b641518001014a01aa00cc003002e007c03887230dd61bbc39086f101e20664154818d00f6012400d804f05da00040f0808706220b24328848880031c8403882ed0dda1bac59d8b3f168600042f882d91415000e00b801f0072085c0cc80030dde005400f806f0dda1bc4007863116ba2a744b38a5314f204840bd87891081000e339801700b2200c00f803905520664078818d00f6012400c8035009e0a8c00781810c6218cc315805300062dd45b780c7087a2dca001c07100822e245a58b3f16f21024001404185ea01040498b24808309144f787a30e96076201cc0410072163400a86730dda058427c8633000a18c402f868315d5010600b801f0082067c0c98b4700b314d4029c6ed0dde18cc00286310c562a643418a948083007c03887230dde1bc402482a90096014459f800116760a8c59e863305e6024a01fc193168d00e601f80390dde005c00f87230daa1bc436c80530082012a028c01f0dde1bc40c98148807f00e43778017003e1bb436a86d900ae00fc0298051174e013c71f852080a7007c37586ef033e1552028c6ef00ae1bb43788bb10b6607c42058258807f1bbc02b8017003e1b5436c81b7007e067c020c1870a4900fe37686eb0dde1bc42aa820b168d00e63778015002e007c03887230e421bc42e985d101ea067c11082a90546) (ReplayFast.packedGroup 4 0x4a00dcdf3001200660088044801b00040094003808200440588a37000602c4012800d0e120044109801900363bd4046858d0206013a00cc00d004e04bc09a8018801b00340208003004619c400580490425002e00580198c5e0012005c00b001e00640b1802a8033163c571884d102a014a005c00b001b00a4097400b8cca0b1435680390042008c00c81e500561bf40058003065600c450c85e50d2e1a540068451005e2134396872f0b1e0efc05c821280630b140ad8428805f1ab401c802f0042008a017c7ef0072002c00182c50022084c79081a71b5a0ecc10d86e5079609ec45080d4804f011c01d802f030600c437f8009004d00c6334802f0d8e05040c183cd13963bd419e89fb010500be08a802f0e120502017cbf5051100a6008801f0012079c027802910120ca42aa8333012a19ac01f814900620134654847d005e0fcc2398209055202a2026c009000a102c012803d87760052003c00700990016002803c8033001400c4053800a0172013c005004d0146002807e809f001403e404d800a0222022c00503ad00fe002811c807300144674037800a226201ac005136900b600289c8805700145114025800a28ba011c00514c9007600289cc803700144c94017800a265a00ac0051345004e0028023197a00f2007c0050012)) (q (ReplayFast.packedGroup 3 0x112003c009025e0eec009802c800b00240068019008600140278709001201141dd8ef500960cac01a858d159621fc29981fe800b003401e40038052007c00e8051006a00144cc81a70042044400a804f0012000c02582c71595001600f80350052014400780070572056c007801f0052014400382b90042005400b801d000a1764025858f09aa01cc57182430015001e00f801d002e1bf4003881310a21cb42c7804a800f035c2ed80070009008e16283af06a20d4c14280a10065008601180090041006e004801a8047151438b40218162006e022800d803e0032009c0010085004600480028003006c00080111be6) (ReplayFast.packedGroup 1 0x3f2c010801b0022006c00683bb000a001c0008003058a00dc19580310f8e286434a81a5004500160758004800f003400480070052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25471 : (runProg 6 (evenMask 217) (s25471,get4 s25471 0) p25471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h84 h93 h96 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z5294,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z6808 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2620 52)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4059,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,Z5507,Z935,Z935⟩,⟨(R u102 Z1971 102),Z6942,(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2850⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5962,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z7547,Z2187,Z2187⟩,(R u121 Z3046 121)⟩,⟨⟨Z577,Z4935,Z577,Z577⟩,⟨Z1390,Z6450,Z1390,Z1390⟩,(R u126 Z2386 126),Z3425⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z783 u32 32),Z5324,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u107 Z1805 107),(R Z6842 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u52 Z2667 52)⟩,⟨⟨(R u102 Z292 102),Z4235,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1002 84),Z5781,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z7079,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2872⟩,⟨⟨Z456,Z4703,Z456,Z456⟩,⟨(R u96 Z1210 96),Z6038,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2236 107),(R Z7743 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3204 126)⟩,⟨⟨Z594,Z5018,Z594,Z594⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6570,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,Z2435,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,Z5398,Z806,Z806⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6866,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z322 71),Z4295,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1051 93),Z5832,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2054 u38 38),Z7267,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z485,Z4778,Z485,Z485⟩,⟨(R u57 Z1239 57),(R Z6130 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2262 36),Z7814,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z647,Z5048,Z647,Z647⟩,⟨(R (R Z1574 u29 29) u32 32),Z6727,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,Z2482,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z5415,Z882,Z882⟩,⟨Z1923,Z6892,Z1923,Z1923⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,Z5856,Z1115,Z1115⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7445 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u107 Z526 107),Z4890,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1337 u94 94),(R Z6310 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3355⟩,⟨⟨(R Z699 u94 94),Z5212,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1649 96),Z6759,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 Z2541 121),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z5300,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1714 36),Z6813,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2652⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,Z5768,Z943,Z943⟩,⟨(R u102 Z1975 102),Z6978,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2856⟩,⟨⟨(R u65 Z418 65),Z4675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5982,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2220 107),Z7623,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z581,Z4945,Z581,Z581⟩,⟨(R u96 Z1421 96),Z6502,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u126 Z2393 126),Z3439⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z790 96),Z5376,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u36 Z1820 36),Z6849,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u52 (R u36 Z2672 36) 52)⟩,⟨⟨(R u7 Z305 7),Z4246,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1010 84),Z5787,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),Z7148,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2876⟩,⟨⟨Z467,Z4715,Z467,Z467⟩,⟨(R u96 Z1217 96),Z6058,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2240 107),(R Z7750 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨(R Z620 u29 29),Z5031,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1485 93),Z6618,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u107 Z2440 107),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z5402,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),Z6871,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2746⟩,⟨⟨(R u71 Z327 71),Z4304,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,Z5839,Z1072,Z1072⟩,⟨(R u102 Z2070 102),Z7275,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z2939 57)⟩,⟨⟨Z489,Z4793,Z489,Z489⟩,⟨(R u121 Z1271 121),Z6182,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2274 107),Z7833,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3322⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6741,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2491,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z5467,Z895,Z895⟩,⟨(R u102 Z1954 102),Z6896,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u7 Z344 7),Z4584,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),Z5860,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,(R Z7450 u28 28),Z2136,Z2136⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z546,Z4895,Z546,Z546⟩,⟨Z1352,Z6354,Z1352,Z1352⟩,Z2334,Z3375⟩,⟨⟨(R Z704 u94 94),Z5221,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6767,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u121 Z2548 121),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z5305,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,Z6821,Z1746,Z1746⟩,Z2658⟩,⟨⟨(R Z269 u38 38),Z4103,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z950 84),Z5772,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),Z7009,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2860⟩,⟨⟨(R u65 Z427 65),Z4687,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5998,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2224 107),Z7663,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z585,Z4949,Z585,Z585⟩,⟨(R u96 Z1427 96),Z6522,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R Z2423 u43 43),Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z796 96),Z5381,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6857,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u52 (R u36 Z2680 36) 52)⟩,⟨⟨(R u7 Z314 7),Z4274,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5821,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2021 71),Z7163,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u52 Z2885 52)⟩,⟨⟨Z473,Z4731,Z473,Z473⟩,⟨(R u96 Z1222 96),Z6082,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2254,Z7778,Z2254,Z2254⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u93 Z628 93),Z5038,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6674,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2454,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),Z5406,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,Z2761⟩,⟨⟨(R u71 Z331 71),Z4330,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z5844,Z1079,Z1079⟩,⟨(R Z2081 u100 100),(R Z7355 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z493,Z4861,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6206,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2281,Z3328⟩,⟨⟨Z679,Z5200,Z679,Z679⟩,⟨(R u96 Z1589 96),Z6748,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R Z2503 u128 128),Z3647⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4032,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z903 84),Z5492,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1959 102),Z6909,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5866,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7465,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z551,Z4922,Z551,Z551⟩,⟨(R Z1364 u28 28),Z6374,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2344 u125 125),Z3386⟩,⟨⟨(R u7 Z713 7),Z5274,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z6783 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2576 52),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z769,Z5311,Z769,Z769⟩,⟨Z1758,Z6831,Z1758,Z1758⟩,(R Z2662 u116 116)⟩,⟨⟨(R u102 Z288 102),Z4116,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z997 84),Z5776,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z7074,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2865⟩,⟨⟨Z436,Z4698,Z436,Z436⟩,⟨Z1182,Z6014,Z1182,Z1182⟩,⟨(R u107 Z2232 107),(R Z7696 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z589,Z5013,Z589,Z589⟩,⟨(R u96 Z1433 96),(R Z6546 u28 28),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2429,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z800 96),Z5393,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6862,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2731⟩,⟨⟨(R u71 Z318 71),Z4286,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,Z5826,Z1023,Z1023⟩,⟨(R u36 Z2035 36),(R Z7250 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2908⟩,⟨⟨Z479,Z4745,Z479,Z479⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6110,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2258,Z7800,Z2258,Z2258⟩,Z3257⟩,⟨⟨(R u93 Z635 93),Z5043,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6713,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2475 u46 46) u64 64),Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5410,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),Z6888,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z335 7),Z4358,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z5850,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z7404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z518 u43 43),Z4878,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6254 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2310,Z3341⟩,⟨⟨Z687,Z5204,Z687,Z687⟩,⟨Z1598,(R Z6754 u28 28),Z1598,Z1598⟩,(R u57 Z2512 57),Z3663⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4044,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z908,Z5498,Z908,Z908⟩,⟨(R u102 Z1965 102),Z6925,(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2830⟩,⟨⟨(R u71 Z369 71),Z4654,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5871,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R Z7525 u28 28),Z2175,Z2175⟩,(R u57 Z3022 57)⟩,⟨⟨Z564,Z4931,Z564,Z564⟩,⟨Z1379,Z6406,Z1379,Z1379⟩,(R u126 Z2377 126),Z3413⟩,⟨⟨(R u7 Z720 7),Z5288,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6789,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2610 u116 116),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z5296,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z6810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2623 52)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),Z5762,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1972 102),Z6965,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2852⟩,⟨⟨(R u1 Z392 1),Z4667,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5970,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z7549,Z2188,Z2188⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z578,Z4936,Z578,Z578⟩,⟨Z1391,(R Z6454 u28 28),Z1391,Z1391⟩,(R u126 (R u102 Z2388 102) 126),Z3427⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,Z5325,Z785,Z785⟩,⟨(R u107 Z1808 107),(R Z6843 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u52 Z2668 52)⟩,⟨⟨(R u102 Z293 102),Z4242,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1004 84),Z5783,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),(R Z7130 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2873⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨Z1212,Z6046,Z1212,Z1212⟩,⟨(R u107 Z2237 107),(R Z7744 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z595,Z5019,Z595,Z595⟩,⟨(R u96 Z1439 96),Z6602,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2437,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z5399,Z811,Z811⟩,⟨(R u36 Z1833 36),Z6868,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z324 71),Z4298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1054 93),Z5833,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z2058 102),Z7269,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z2928 u128 128)⟩,⟨⟨Z486,Z4781,Z486,Z486⟩,⟨(R u121 Z1265 121),Z6138,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2269 107),Z7823,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3263 u125 125)⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨(R Z1578 u32 32),Z6735,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2485,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),Z5416,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1951 102),Z6893,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u7 Z341 7),Z4571,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5857,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7446 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u107 Z529 107),Z4891,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1339 u94 94),Z6318,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2323,Z3357⟩,⟨⟨(R Z701 u94 94),Z5215,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6760,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u121 Z2542 121),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1726 36),Z6814,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2655⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4094,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),Z5769,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1976 102),(R Z6994 u28 28),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2857⟩,⟨⟨(R u65 Z421 65),Z4676,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2221 107),(R Z7633 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z3057 121)⟩,⟨⟨Z582,Z4946,Z582,Z582⟩,⟨(R u84 Z1422 84),Z6506,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 (R u102 Z2394 102) 126),Z3441⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,Z5378,Z791,Z791⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6851,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 (R u36 Z2674 36) 52)⟩,⟨⟨(R u7 Z306 7),Z4247,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),Z5788,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),Z7153,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2877⟩,⟨⟨Z469,Z4716,Z469,Z469⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z6062 u28 28),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2241 107),(R Z7751 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3231⟩,⟨⟨Z621,Z5033,Z621,Z621⟩,⟨(R u93 Z1487 93),Z6634,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u107 Z2444 107),Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z5403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6874,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2755⟩,⟨⟨(R u71 Z328 71),Z4306,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z5840,Z1076,Z1076⟩,⟨(R u102 Z2071 102),Z7283,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z2940 57)⟩,⟨⟨Z490,Z4795,Z490,Z490⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6190,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2275 107),Z7845,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3323⟩,⟨⟨(R u30 Z658 30),Z5055,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6743,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,Z2495,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z5471,Z897,Z897⟩,⟨(R u102 Z1955 102),Z6897,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z361 71),Z4622,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),Z5861,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z7454,Z2151,Z2151⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z547,Z4899,Z547,Z547⟩,⟨Z1353,Z6358,Z1353,Z1353⟩,Z2336,Z3378⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨Z1659,(R Z6769 u28 28),Z1659,Z1659⟩,(R u121 Z2550 121),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),Z5308,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1755 102),Z6822,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2659⟩,⟨⟨(R Z270 u38 38),Z4111,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z952 84),Z5773,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z7012,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2862⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z6002,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),Z7678,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3071⟩,⟨⟨Z586,Z4950,Z586,Z586⟩,⟨(R u84 Z1428 84),(R Z6534 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2426 u43 43),Z3449⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z797,Z5390,Z797,Z797⟩,⟨(R u36 Z1825 36),Z6858,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u52 (R u36 Z2683 36) 52)⟩,⟨⟨(R u7 Z315 7),Z4275,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5823,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2022 71),Z7194,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2888⟩,⟨⟨Z476,Z4732,Z476,Z476⟩,⟨(R u96 Z1223 96),Z6086,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2255,Z7787,Z2255,Z2255⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z629,Z5039,Z629,Z629⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6686,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2459,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z5407,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),Z6885,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2764⟩,⟨⟨(R u71 Z332 71),Z4342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1081 30),Z5845,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2083,Z7370,Z2083,Z2083⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z499,Z4862,Z499,Z499⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6218,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2287,Z3335⟩,⟨⟨Z680,Z5201,Z680,Z680⟩,⟨(R u93 Z1592 93),Z6749,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2504 u128 128),Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4038,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z5494,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1961 102),Z6910,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2825⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5867,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7469,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3018⟩,⟨⟨Z553,Z4927,Z553,Z553⟩,⟨Z1372,Z6382,Z1372,Z1372⟩,(R Z2345 u125 125),Z3388⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6785,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2585 u54 54) u58 58),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,Z5312,Z771,Z771⟩,⟨(R Z1762 u100 100),Z6832,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u102 Z289 102),Z4214,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z998 84),Z5777,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z7075,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2866⟩,⟨⟨Z440,Z4699,Z440,Z440⟩,⟨(R (R Z1203 u20 20) u32 32),Z6018,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u107 Z2233 107),Z7713,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3120 u128 128)⟩,⟨⟨Z590,Z5014,Z590,Z590⟩,⟨(R u84 Z1434 84),(R Z6550 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u107 Z2432 107),Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z801 96),Z5394,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u36 Z1829 36),Z6863,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2735⟩,⟨⟨(R u71 Z319 71),Z4288,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1044 u29 29),Z5827,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u36 Z2036 36),(R Z7252 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z2914⟩,⟨⟨Z482,Z4749,Z482,Z482⟩,⟨(R u84 Z1227 84),Z6114,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2259 36),Z7804,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u93 Z637 93),Z5044,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6714,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2477 u46 46) u64 64),Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),Z5412,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z6889,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z336 7),Z4363,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5852,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z7416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z519 u43 43),Z4881,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1322,Z6258,Z1322,Z1322⟩,(R (R Z2316 u46 46) u61 61),Z3351⟩,⟨⟨Z689,Z5205,Z689,Z689⟩,⟨(R u96 Z1637 96),Z6756,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u57 Z2518 57),Z3665⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4046,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z915,Z5500,Z915,Z915⟩,⟨(R u102 Z1966 102),Z6931,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2836⟩,⟨⟨(R u71 Z370 71),Z4655,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5872,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z7530 u28 28),Z2177,Z2177⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z572 u28 28),Z4932,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1384,Z6418,Z1384,Z1384⟩,(R u126 Z2380 126),Z3415⟩,⟨⟨(R u7 Z722 7),Z5289,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2612 u116 116),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z5298,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z6811,Z1706,Z1706⟩,Z2632⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),Z5765,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1973 102),Z6967,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2853⟩,⟨⟨(R u1 Z398 1),Z4668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5974,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2216 107),Z7613,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 Z3048 121)⟩,⟨⟨Z579,Z4942,Z579,Z579⟩,⟨Z1392,Z6462,Z1392,Z1392⟩,(R u126 Z2390 126),Z3428⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z787 96),Z5374,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1814 u100 100),(R Z6844 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u52 (R u36 Z2669 36) 52)⟩,⟨⟨Z294,Z4243,Z294,Z294⟩,⟨(R u84 Z1007 84),Z5784,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2010 71),(R Z7132 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2874⟩,⟨⟨Z461,Z4707,Z461,Z461⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6050,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2238 107),(R Z7748 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z597,Z5020,Z597,Z597⟩,⟨(R u84 Z1440 84),Z6610,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u107 Z2438 107),Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),Z5400,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6869,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z325 71),Z4300,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1058 93),Z5835,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z2059 102),Z7273,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z487,Z4782,Z487,Z487⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6142,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 Z2271 107),Z7824,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3319⟩,⟨⟨Z653,Z5051,Z653,Z653⟩,⟨(R Z1579 u29 29),(R Z6738 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2487,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4019,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5417,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1952 102),Z6894,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z342 7),Z4582,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z5858,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7448 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u107 Z535 107),Z4892,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1340 u94 94),Z6334,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2325,Z3372⟩,⟨⟨(R Z702 u94 94),Z5216,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6761,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u121 Z2544 121),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z5302,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1743 102),Z6815,(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2656⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4098,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z947 84),Z5770,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R Z7000 u28 28),Z1977,Z1977⟩,Z2858⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5990 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2222 107),(R Z7645 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z583,Z4947,Z583,Z583⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6514,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,Z2401,Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z794 96),Z5379,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u36 Z1822 36),Z6852,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 Z2677 52)⟩,⟨⟨(R u7 Z309 7),Z4248,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z5817,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2018 71),Z7154,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2878⟩,⟨⟨Z470,Z4723,Z470,Z470⟩,⟨(R u84 Z1220 84),Z6070,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,(R Z7759 u28 28),Z2242,Z2242⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z625 u29 29),Z5034,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1490 93),Z6638,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u107 Z2446 107),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z5404,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6875,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,Z2757⟩,⟨⟨(R u71 Z329 71),Z4307,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,Z5841,Z1077,Z1077⟩,⟨(R u102 Z2072 102),Z7300,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z2945 57)⟩,⟨⟨Z491,Z4797,Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z6194 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2278 107),Z3325⟩,⟨⟨Z663,Z5056,Z663,Z663⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6744,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,Z2498,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),Z5482,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1956 102),Z6898,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u71 Z362 71),Z4623,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z5862,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7461,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z548,Z4901,Z548,Z548⟩,⟨Z1358,(R Z6362 u28 28),Z1358,Z1358⟩,Z2339,Z3382⟩,⟨⟨(R u7 Z707 7),Z5271,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2551 121),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,Z5309,Z754,Z754⟩,⟨(R u102 Z1756 102),Z6823,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u102 Z286 102),Z4114,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z958,Z5774,Z958,Z958⟩,⟨(R u7 Z1987 7),Z7016,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2863⟩,⟨⟨(R u65 Z430 65),Z4695,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z6006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2228 107),(R Z7690 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z587,Z4963,Z587,Z587⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6538 u28 28),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R Z2427 u43 43),Z3458⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u96 Z798 96),Z5391,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6859,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u52 (R Z2688 u20 20) 52)⟩,⟨⟨(R u7 Z316 7),Z4283,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5824,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2023 71),Z7195,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u52 Z2897 52)⟩,⟨⟨Z477,Z4734,Z477,Z477⟩,⟨Z1224,Z6090,Z1224,Z1224⟩,⟨(R u36 Z2256 36),Z7798,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3254⟩,⟨⟨(R u93 Z631 93),Z5040,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6690,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2463,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z5408,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u38 38),Z6886,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z333 71),Z4351,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z5847,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z7373,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2949 121)⟩,⟨⟨Z514,Z4866,Z514,Z514⟩,⟨Z1288,Z6222,Z1288,Z1288⟩,(R Z2294 u100 100),Z3337⟩,⟨⟨Z682,Z5202,Z682,Z682⟩,⟨(R u93 Z1594 93),Z6751,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2506 u128 128),Z3651⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4042,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z905 84),Z5496,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1962 102),Z6913,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2826⟩,⟨⟨(R u71 Z367 71),Z4644,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z7471,Z2166,Z2166⟩,(R u57 Z3019 57)⟩,⟨⟨Z555,Z4929,Z555,Z555⟩,⟨Z1373,Z6386,Z1373,Z1373⟩,(R Z2346 u125 125),Z3390⟩,⟨⟨(R u7 Z716 7),Z5276,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6786,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2607 u116 116),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z779 u32 32),Z5319,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1765,(R Z6840 u28 28),Z1765,Z1765⟩,(R Z2664 u116 116)⟩,⟨⟨Z290,Z4231,Z290,Z290⟩,⟨(R u84 Z999 84),Z5778,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z7076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2868⟩,⟨⟨Z452,Z4700,Z452,Z452⟩,⟨(R Z1205 u20 20),Z6026,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2234 107),Z7714,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3121 u116 116)⟩,⟨⟨Z591,Z5015,Z591,Z591⟩,⟨(R u84 Z1435 84),(R Z6554 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u107 Z2433 107),Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z803 96),Z5395,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6864,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2738⟩,⟨⟨(R u71 Z320 71),Z4291,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z5829,Z1046,Z1046⟩,⟨(R u36 Z2047 36),(R Z7253 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2920⟩,⟨⟨Z483,Z4768,Z483,Z483⟩,⟨(R u96 Z1228 96),Z6118,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z2260 36),Z7808,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u93 Z641 93),Z5045,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6721 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2480 u46 46) u64 64),Z3564⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,⟨Z859,Z5413,Z859,Z859⟩,⟨(R u102 Z1905 102),Z6890,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z337 7),Z4364,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5854,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z7427,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z522,Z4883,Z522,Z522⟩,⟨Z1328,Z6266,Z1328,Z1328⟩,(R (R Z2318 u46 46) u61 61),Z3352⟩,⟨⟨Z691,Z5206,Z691,Z691⟩,⟨(R u96 Z1638 96),Z6757,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 Z2535 121),Z3670⟩⟩,⟨⟨⟨Z194,Z4054,Z194,Z194⟩,⟨Z917,Z5502,Z917,Z917⟩,⟨(R u102 Z1968 102),Z6939,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2839⟩,⟨⟨Z386,Z4656,Z386,Z386⟩,⟨(R u7 Z1145 7),Z5954,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z7539,Z2183,Z2183⟩,(R u57 Z3031 57)⟩,⟨⟨Z573,Z4933,Z573,Z573⟩,⟨Z1388,Z6430,Z1388,Z1388⟩,(R u126 (R u102 Z2382 102) 126),Z3422⟩,⟨⟨(R u7 Z723 7),Z5290,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2613,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z5299,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z6812,Z1712,Z1712⟩,Z2651⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),Z5766,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1974 102),(R Z6972 u28 28),(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z2855⟩,⟨⟨(R u65 Z415 65),Z4674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5978,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2217 107),Z7614,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z3055 121)⟩,⟨⟨Z580,Z4944,Z580,Z580⟩,⟨Z1393,(R Z6494 u28 28),Z1393,Z1393⟩,(R u126 (R u102 Z2391 102) 126),Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z788,Z5375,Z788,Z788⟩,⟨(R u36 Z1819 36),(R Z6845 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u52 Z2671 52)⟩,⟨⟨(R u7 Z304 7),Z4244,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),Z5786,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),Z7145,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2875⟩,⟨⟨Z462,Z4714,Z462,Z462⟩,⟨(R u84 Z1215 84),Z6054,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2239 107),(R Z7749 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨(R u93 Z1484 93),Z6614,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u107 Z2439 107),Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z5401,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6870,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z326 71),Z4303,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1060 93),Z5836,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2064,Z7274,Z2064,Z2064⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z488,Z4789,Z488,Z488⟩,⟨(R u121 Z1270 121),Z6154,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2272 107),Z7827,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3321⟩,⟨⟨Z654,Z5052,Z654,Z654⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6740,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2489,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z5466,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1953 102),Z6895,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z343 7),Z4583,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z5859,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7449 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z540,Z4893,Z540,Z540⟩,⟨Z1341,Z6338,Z1341,Z1341⟩,Z2330,Z3373⟩,⟨⟨(R Z703 u94 94),Z5220,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6766,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u121 Z2547 121),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z5304,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1744 102),Z6817,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2657⟩,⟨⟨Z268,Z4102,Z268,Z268⟩,⟨(R u84 Z948 84),Z5771,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),Z7005,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2859⟩,⟨⟨(R u65 Z424 65),Z4684,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5994,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2223 107),(R Z7651 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 Z3059 121)⟩,⟨⟨Z584,Z4948,Z584,Z584⟩,⟨(R u96 Z1426 96),Z6518,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2404,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,Z5380,Z795,Z795⟩,⟨(R u36 Z1823 36),Z6856,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u52 (R u36 Z2678 36) 52)⟩,⟨⟨(R u7 Z310 7),Z4254,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5820,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2019 71),Z7155,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u52 Z2884 52)⟩,⟨⟨Z472,Z4724,Z472,Z472⟩,⟨(R u84 Z1221 84),Z6074,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2253 36),Z7777,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z626,Z5036,Z626,Z626⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6642,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2451,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z5405,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1840 36),Z6878,(R u36 Z1840 36),(R u36 Z1840 36)⟩,Z2758⟩,⟨⟨(R u71 Z330 71),Z4308,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1078 30),Z5842,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2076,Z7301,Z2076,Z2076⟩,(R u57 Z2946 57)⟩,⟨⟨Z492,Z4811,Z492,Z492⟩,⟨(R u121 Z1277 121),Z6202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2280,Z3326⟩,⟨⟨(R Z674 u46 46),Z5198,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1588 96),Z6745,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R Z2501 u128 128),Z3645⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,⟨(R u84 Z902 84),Z5488,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1957 102),Z6900,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z363 71),Z4631,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5864,Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),Z7463,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z550,Z4921,Z550,Z550⟩,⟨(R Z1363 u28 28),Z6370,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2342 u125 125),Z3385⟩,⟨⟨(R u7 Z710 7),Z5272,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2560,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z5310,Z758,Z758⟩,⟨(R u102 Z1757 102),Z6826,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z2661 u116 116)⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,⟨Z969,Z5775,Z969,Z969⟩,⟨(R u7 Z1990 7),Z7053,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2864⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z6010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2230 107),(R Z7691 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z588,Z4964,Z588,Z588⟩,⟨(R u96 Z1432 96),(R Z6542 u28 28),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u107 Z2428 107),Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,Z5392,Z799,Z799⟩,⟨(R u36 Z1827 36),Z6860,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2719⟩,⟨⟨(R u7 Z317 7),Z4284,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5825,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2030,(R Z7249 u28 28),Z2030,Z2030⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z478,Z4735,Z478,Z478⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6102,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u36 Z2257 36),Z7799,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3255⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨(R (R u93 Z1499 93) u125 125),Z6698,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2472,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z5409,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1899 102),Z6887,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2767 u125 125)⟩,⟨⟨Z334,Z4352,Z334,Z334⟩,⟨(R u30 Z1087 30),Z5848,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7388,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z515 u43 43),Z4877,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u30 Z1305 30),Z6246,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2295,Z3339⟩,⟨⟨Z683,Z5203,Z683,Z683⟩,⟨(R u93 Z1595 93),Z6752,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2507,Z3653⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4043,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),Z5497,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1963 102),Z6920,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2827⟩,⟨⟨(R u71 Z368 71),Z4650,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5870,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,(R Z7502 u28 28),Z2173,Z2173⟩,(R u57 Z3020 57)⟩,⟨⟨Z557,Z4930,Z557,Z557⟩,⟨Z1375,Z6390,Z1375,Z1375⟩,(R Z2347 u125 125),Z3412⟩,⟨⟨(R u7 Z719 7),Z5286,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2608 u116 116),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3822,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z780,Z5321,Z780,Z780⟩,⟨(R Z1791 u43 43),(R Z6841 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2665⟩,⟨⟨(R u102 Z291 102),Z4232,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1001 84),Z5780,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),Z7078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2869⟩,⟨⟨Z453,Z4702,Z453,Z453⟩,⟨(R (R Z1207 u20 20) u32 32),Z6030,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2235 107),(R Z7741 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z592,Z5017,Z592,Z592⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6558 u28 28),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R u107 Z2434 107),Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z804 96),Z5397,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u36 Z1831 36),Z6865,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z321 71),Z4292,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1049 u29 29),Z5830,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u36 Z2048 36),Z7265,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z484,Z4774,Z484,Z484⟩,⟨Z1235,Z6126,Z1235,Z1235⟩,⟨Z2261,Z7809,Z2261,Z2261⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u93 Z644 93),Z5046,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,Z6724,Z1553,Z1553⟩,Z2481,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z5414,Z864,Z864⟩,⟨Z1914,(R Z6891 u28 28),Z1914,Z1914⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z339 7),Z4562,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5855,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7437,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u107 Z523 107),Z4887,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1336 u94 94),Z6270,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R Z2319 u46 46) u61 61),Z3353⟩,⟨⟨Z693,Z5207,Z693,Z693⟩,⟨(R u96 Z1640 96),Z6758,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2538 121),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4058,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,Z5504,Z928,Z928⟩,⟨(R u102 Z1969 102),Z6940,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2848⟩,⟨⟨Z387,Z4662,Z387,Z387⟩,⟨(R u7 Z1146 7),Z5958,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z7541,Z2185,Z2185⟩,(R u121 Z3045 121)⟩,⟨⟨Z575,Z4934,Z575,Z575⟩,⟨Z1389,Z6438,Z1389,Z1389⟩,(R u126 Z2384 126),Z3424⟩,⟨⟨(R u7 Z725 7),Z5292,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6806,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2619 52),Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25471 ok25471)
