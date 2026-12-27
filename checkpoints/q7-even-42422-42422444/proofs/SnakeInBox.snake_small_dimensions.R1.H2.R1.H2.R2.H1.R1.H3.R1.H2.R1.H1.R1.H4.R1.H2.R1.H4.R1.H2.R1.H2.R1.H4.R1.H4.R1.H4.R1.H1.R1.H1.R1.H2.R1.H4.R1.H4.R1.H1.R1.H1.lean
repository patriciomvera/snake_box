import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s27018 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634103130781108699160) (lf 155653) (lf 155653)) (node (lf 7449485359) (lf 7453151213295266594824) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 8191246172719034187814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800631)) (node (node (lf 113261375897744) (lf 136354475212896) (lf 113261375897744) (lf 113261375897744)) (node (lf 135801968320663) (lf 7231790286609372577804) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 8781650087062056714310) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 819742003801809042) (lf 131957099724906) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14295867589) (lf 6125039690877872898070) (lf 14295867589) (lf 14295867589)) (lf 125909316706469) (lf 3244369)) (node (node (lf 10625756950164884619280) (lf 8855464092651374805076) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724082829) (lf 792721502327144480) (lf 114912724082829) (lf 114912724082829)) (lf 110620845065368920025317422) (lf 3473789))) (node (node (node (lf 2483101701) (lf 1785946) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 7453205256490795139080) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 8781559999676346351658) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1693419988264583272)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (node (lf 516151) (lf 7674584201973245181964) (lf 516151) (lf 516151)) (lf 140202833862863) (lf 3244315)) (node (node (lf 101715631349911) (lf 9150548930943806783542) (lf 101715631349911) (lf 101715631349911)) (node (lf 1468229559387799623) (lf 101165136936982) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 135805726941383) (lf 3277151)) (node (node (lf 11476983971) (lf 9371972927815693402198) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 999887085186564128) (lf 6375989319) (lf 6375989319)) (lf 140203773485263) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 117661435084876) (lf 13221666949) (lf 13221666949)) (node (lf 1499315) (lf 747672311913824264) (lf 1499315) (lf 1499315)) (node (lf 1761493) (lf 8781560002974881234992) (lf 1761493) (lf 1761493)) (lf 140204243271902)) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (node (lf 21475344432) (lf 6493929535256949604372) (lf 21475344432) (lf 21475344432)) (lf 53332690051105) (lf 3260715)) (node (node (lf 1270064574955216914) (lf 9150539935839179931724) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1712265) (lf 828753601236353050) (lf 1712265) (lf 1712265)) (lf 66528037642341) (lf 3391851)) (node (node (lf 100617059360931) (lf 8855473106447699329120) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750395921) (lf 855785095276511268) (lf 53331750395921) (lf 53331750395921)) (lf 13577312605488510992464) (lf 8264961083723387158552))) (node (node (node (lf 112709673787525) (lf 136353669906516) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638307680279) (lf 7674755336560062316552) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 114361558171728) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 954846693886673028) (lf 139652607492186) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15235342531) (lf 792714905257377812) (lf 15235342531) (lf 15235342531)) (lf 15772459235) (lf 3195205)) (node (node (lf 6375858207) (lf 9150611993433217990732) (lf 6375858207) (lf 6375858207)) (node (lf 1053962173398221003) (lf 7305649331493499338784) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 129207784521898) (lf 3473779)) (node (node (lf 7046733833) (lf 792721503199559712) (lf 7046733833) (lf 7046733833)) (node (lf 15101206673) (lf 855785095410728998) (lf 15101206673) (lf 15101206673)) (lf 2023651) (lf 8265105198911463276568)))) (node (node (node (node (lf 548883) (lf 8634112137980363456536) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 828744803935240200) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879364) (lf 999890383721447462) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114800375)) (node (node (lf 3288473613) (lf 136354743648356) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 8191020978444014092300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825498701911) (lf 3227925)) (node (node (lf 963870386419851410) (lf 139654083887216) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14295801989) (lf 720658410730946582) (lf 14295801989) (lf 14295801989)) (lf 125909249589412) (lf 3424597)) (node (node (lf 123156108132504) (lf 9150621005030519259220) (lf 123156108132504) (lf 123156108132504)) (node (lf 936861435992506508) (lf 999900283084193824) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192090855) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1917034) (lf 4630618117) (lf 4630618117)) (node (lf 7583703087) (lf 828752500516749320) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 101166881767472) (lf 14430134471) (lf 14430134471)) (lf 16712130745)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (node (lf 8523341879) (lf 7674593209172499939340) (lf 8523341879) (lf 8523341879)) (lf 122610245099679) (lf 3244321)) (node (node (lf 12416393367) (lf 8486529194683838267446) (lf 12416393367) (lf 12416393367)) (node (lf 15503909063) (lf 855766399552307222) (lf 15503909063) (lf 15503909063)) (lf 1108016365720846534) (lf 3440993)) (node (node (lf 15235113123) (lf 9372026971011221946454) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 7010510435711887654948) (lf 14027448519) (lf 14027448519)) (lf 9372026984762366017742) (lf 136349643374616))) (node (node (node (lf 1677795333) (lf 126457528238156) (lf 1677795333) (lf 1677795333)) (node (lf 12282388627) (lf 7453277314084833198088) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 936853188446388286) (lf 2040023) (lf 2040023)) (lf 1148553160883421374)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 7453178241490100633620) (lf 1597507) (lf 1597507)) (lf 1585320401457348640) (lf 3408183)) (node (node (lf 14631002258) (lf 9371909871923351961676) (lf 14631002258) (lf 14631002258)) (node (lf 12175256455500821782594) (lf 792718203792261146) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1925227) (lf 3260783)) (node (node (lf 126455515504802) (lf 8855473108646722584676) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448525) (lf 7305766427282834440228) (lf 14027448525) (lf 14027448525)) (lf 16175186128) (lf 9371765728147973521432))) (node (node (node (lf 13691363460) (lf 131955757547606) (lf 13691363460) (lf 13691363460)) (node (lf 11437512784544503578646) (lf 936823496263729160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 882809987549134910) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (node (lf 1613893) (lf 101165002719252) (lf 1613893) (lf 1613893)) (lf 15504007363) (lf 3211591)) (node (node (lf 14966595743) (lf 9150639015030982262860) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921925) (lf 738678306798600224) (lf 44535388921925) (lf 44535388921925)) (lf 7584194661) (lf 3408249)) (node (node (lf 1400875) (lf 111063023394890) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 936849888703545382) (lf 5839167571) (lf 5839167571)) (lf 1859763) (lf 9150548914451132366872)))) (node (node (node (node (lf 1335429) (lf 9150638986443679940632) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 7453178234893030866952) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 936849888971980842) (lf 14295916741) (lf 14295916741)) (lf 17114783975)) (node (node (lf 5435957257) (lf 139653412798566) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 7231799293808627335180) (lf 16711622839) (lf 16711622839)) (lf 105784551419033653416149022) (lf 3227927)) (node (node (lf 18143619768329) (lf 9150503894947532996662) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182341) (lf 7453232285785140805654) (lf 125908377182341) (lf 125908377182341)) (lf 61029942616103) (lf 3359063)) (node (node (lf 1335331) (lf 8855419057754612645974) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 7305793446681575456800) (lf 1695823) (lf 1695823)) (lf 140203907735783) (lf 3539327))) (node (node (node (lf 9463472261) (lf 112162400469046) (lf 9463472261) (lf 9463472261)) (node (lf 16107577518) (lf 8191093033839028895752) (lf 16107577518) (lf 16107577518)) (node (lf 16577650887) (lf 7674701315354766327856) (lf 16577650887) (lf 16577650887)) (lf 2089087)) (node (node (lf 1543675923) (lf 123158993305676) (lf 1543675923) (lf 1543675923)) (node (lf 140200551833759) (lf 855785093665898508) (lf 140200551833759) (lf 140200551833759)) (lf 140202699579551) (lf 3227943)) (node (node (lf 10268876937) (lf 8855473083357955145782) (lf 10268876937) (lf 10268876937)) (node (lf 1630405) (lf 8191264178321450680342) (lf 1630405) (lf 1630405)) (lf 1108016365720617126) (lf 3391845)) (node (node (lf 15369281669) (lf 9150593986731289870426) (lf 15369281669) (lf 15369281669)) (node (lf 14966972619) (lf 747687705076613156) (lf 14966972619) (lf 14966972619)) (lf 9372026984762097385646) (lf 123155503644696))) (node (node (node (lf 10268778629) (lf 139651667968076) (lf 10268778629) (lf 10268778629)) (node (lf 1466517) (lf 936849886690279432) (lf 1466517) (lf 1466517)) (node (lf 1745049) (lf 107764488405060) (lf 1745049) (lf 1745049)) (lf 3252619)) (node (node (lf 46730922074131) (lf 126458199326806) (lf 46730922074131) (lf 46730922074131)) (node (lf 6644342851) (lf 720657311219318804) (lf 6644342851) (lf 6644342851)) (lf 123710025113761) (lf 3391803)) (node (node (lf 2214846487) (lf 8855419052257054507084) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 7453340374375221149722) (lf 120410416455883) (lf 120410416455883)) (lf 13355938164705535475754) (lf 3408241)) (node (node (lf 3288653861) (lf 9150666049822886068324) (lf 3288653861) (lf 3288653861)) (node (lf 16174948559) (lf 936838889426518052) (lf 16174948559) (lf 16174948559)) (lf 16174940336) (lf 8633995044390051610648))) (node (node (node (lf 647215) (lf 125358956118106) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 5682263784414951669772) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489179290) (lf 8191264200311683235902) (lf 122060489179290) (lf 122060489179290)) (lf 3244301)) (node (node (lf 10256777044238889312274) (lf 128658162139236) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11953940561512599404548) (lf 855765300040679444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8634112179769926238370) (lf 3342663)) (node (node (lf 12819095703) (lf 9150548947436481200212) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 7453232291282698944544) (lf 42336231399437) (lf 42336231399437)) (lf 62129856929895) (lf 3506553)) (node (node (lf 128654538793122) (lf 7231754255613330292744) (lf 128654538793122) (lf 128654538793122)) (node (lf 14698586323) (lf 7231979452087373643814) (lf 14698586323) (lf 14698586323)) (lf 958565) (lf 9150566928849641881624)))) (node (node (node (node (lf 1597603) (lf 1490998) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 6493974564656153624584) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 7453376411968333201450) (lf 117112082825364) (lf 117112082825364)) (lf 16577781943)) (node (node (lf 9731940489) (lf 139654620758136) (lf 9731940489) (lf 9731940489)) (node (lf 3422904347) (lf 7231844329804901122060) (lf 3422904347) (lf 3422904347)) (lf 123710025195727) (lf 3490073)) (node (node (lf 84122774184073) (lf 8265105215404137693238) (lf 84122774184073) (lf 84122774184073)) (node (lf 56630687883331) (lf 7453277321781414592534) (lf 56630687883331) (lf 56630687883331)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 11208532131) (lf 9371954913417183887446) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 7674755349754201849888) (lf 7449747535) (lf 7449747535)) (lf 140203907735727) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 131953610063926) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 7010510420318724866056) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 7453376415266868084784) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884563509310)) (node (node (lf 5570256915) (lf 131955086458956) (lf 5570256915) (lf 5570256915)) (node (lf 139650795946142) (lf 7453340366678639755276) (lf 139650795946142) (lf 139650795946142)) (lf 9371954918371161129118) (lf 3522857)) (node (node (lf 12416458905) (lf 8043735291414593568844) (lf 12416458905) (lf 12416458905)) (node (lf 1630345) (lf 6125039693076896153626) (lf 1630345) (lf 1630345)) (lf 7047274597) (lf 3359079)) (node (node (lf 6912532515) (lf 9372063002007264231514) (lf 6912532515) (lf 6912532515)) (node (lf 16040845519) (lf 828759099465662500) (lf 16040845519) (lf 16040845519)) (lf 62129856913489) (lf 136349643374616))) (node (node (node (lf 147335631970308) (lf 125358553464916) (lf 147335631970308) (lf 147335631970308)) (node (lf 12416491669) (lf 8191210127429340741640) (lf 12416491669) (lf 12416491669)) (node (lf 1117015867253227672) (lf 936859785516154954) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3449251)) (node (node (lf 14295408787) (lf 123159932829786) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 747678908983590932) (lf 14161584323) (lf 14161584323)) (lf 6913040483) (lf 3440961)) (node (node (lf 4228112411) (lf 8486511192379956658252) (lf 4228112411) (lf 4228112411)) (node (lf 129206509461699) (lf 6272631663363885400096) (lf 129206509461699) (lf 129206509461699)) (lf 129207851638955) (lf 3539313)) (node (node (lf 7046832167) (lf 9150666050922397696102) (lf 7046832167) (lf 7046832167)) (node (lf 14027432081) (lf 828759099599880230) (lf 14027432081) (lf 14027432081)) (lf 811091) (lf 8412670144302153367576))) (node (node (node (lf 1695889) (lf 125359358771296) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 6272559594774731063308) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 909834883848290372) (lf 6241869909) (lf 6241869909)) (lf 3162383)) (node (node (lf 100615985504407) (lf 128658296356966) (lf 100615985504407) (lf 100615985504407)) (node (lf 15369543875) (lf 909808495569223700) (lf 15369543875) (lf 15369543875)) (lf 107598678076773038304280644) (lf 3260747)) (node (node (lf 1318945) (lf 9150566961834990714964) (lf 1318945) (lf 1318945)) (node (lf 51132727140365) (lf 7453250305681208459296) (lf 51132727140365) (lf 51132727140365)) (lf 69826572574767) (lf 3375485)) (node (node (lf 1433647) (lf 6051198663690790535176) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 8191210143922015158310) (lf 14430134467) (lf 14430134467)) (lf 8121147479) (lf 8634085116382599184408))))) (node (node (node (node (node (lf 286725) (lf 8855464059666025971736) (lf 286725) (lf 286725)) (node (lf 3154468903) (lf 666607518621007880) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7674755353052736733222) (lf 1744981) (lf 1744981)) (lf 7986798679)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 7305577262904345001996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 8191291228506517274698) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 963857191877664914) (lf 136355146301546) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15369609413) (lf 6493974572352735019030) (lf 15369609413) (lf 15369609413)) (lf 15369781444) (lf 3342673)) (node (node (lf 123705863905425) (lf 9150611997831264501844) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713566560397) (lf 855785095008075808) (lf 112713566560397) (lf 112713566560397)) (lf 110621361578709332567638062) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 720650714149552136) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 855785096081817648) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1693419988264583272)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (node (lf 516143) (lf 828753600296828940) (lf 516143) (lf 516143)) (lf 140202833862815) (lf 3277083)) (node (node (lf 10805780631) (lf 9371909859828724056118) (lf 10805780631) (lf 10805780631)) (node (lf 12027736550504854511682) (lf 7231979443291280621590) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 135805726941351) (lf 3318163)) (node (node (lf 12013854883) (lf 9150621006130030886998) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1071944679627227168) (lf 7449731143) (lf 7449731143)) (lf 140203773485231) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 119860458373196) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 7453250292487068925960) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 882809992917844030) (lf 14430150809) (lf 14430150809)) (lf 140204243271870)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (node (lf 21475344416) (lf 828744804740546580) (lf 21475344416) (lf 21475344416)) (lf 53332689952801) (lf 3309867)) (node (node (lf 120407194820755) (lf 9371900864724097204300) (lf 120407194820755) (lf 120407194820755)) (node (lf 114362498449544) (lf 7453232287984164061210) (lf 114362498449544) (lf 114362498449544)) (lf 7584161893) (lf 3441003)) (node (node (lf 127005875298467) (lf 9371981940512506298464) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 936849888569327652) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13577312605488510992432) (lf 8412535036313332006936))) (node (node (node (lf 9664831620) (lf 139652204838996) (lf 9664831620) (lf 9664831620)) (node (lf 34638307581975) (lf 8191264170624869285896) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 1071971072872398928) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178761)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 855785094202769428) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3227973)) (node (node (lf 10805829787) (lf 8634112166567665778764) (lf 10805829787) (lf 10805829787)) (node (lf 1053962173263995074) (lf 7453223284083444187168) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 7584194667) (lf 3506547)) (node (node (lf 7046832137) (lf 87968782811168) (lf 7046832137) (lf 7046832137)) (node (lf 16174948497) (lf 882806693175001126) (lf 16174948497) (lf 16174948497)) (lf 2023635) (lf 8412679151501408124952)))) (node (node (node (node (lf 548899) (lf 8855473066865280729112) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 7453160220494521352200) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879316) (lf 8781650069469870669862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712130791)) (node (node (lf 5435957261) (lf 139653278580836) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 666609717644263436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 52232909938767) (lf 3277077)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (node (lf 15369543813) (lf 7010501420816051503126) (lf 15369543813) (lf 15369543813)) (lf 15369535652) (lf 3473749)) (node (node (lf 123156108132496) (lf 9150639019429028773972) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362968260748) (lf 101165808025632) (lf 114362968260748) (lf 114362968260748)) (lf 140203907735787) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1966192) (lf 2483200005) (lf 2483200005)) (node (lf 925745) (lf 7010501413119470108680) (lf 925745) (lf 925745)) (node (lf 14430134423) (lf 7231979457584931782704) (lf 14430134423) (lf 14430134423)) (lf 16712122552)) (node (node (lf 14027202705) (lf 116561923440716) (lf 14027202705) (lf 14027202705)) (node (lf 4228309039) (lf 7453250294686092181516) (lf 4228309039) (lf 4228309039)) (lf 140202699612367) (lf 3277089)) (node (node (lf 88520954912905) (lf 8855464076158700388406) (lf 88520954912905) (lf 88520954912905)) (node (lf 127008023044291) (lf 7453367393773962166294) (lf 127008023044291) (lf 127008023044291)) (lf 1108016365720846502) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 9372062999808240975958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 7453232293481722200100) (lf 14966989007) (lf 14966989007)) (lf 9372026984762366017710) (lf 139648178307096))) (node (node (node (lf 1677860873) (lf 128656551526476) (lf 1677860873) (lf 1677860873)) (node (lf 1515699) (lf 792708308187611144) (lf 1515699) (lf 1515699)) (node (lf 1761433) (lf 999903583229689918) (lf 1761433) (lf 1761433)) (lf 3162371)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 6493974571253223391252) (lf 4765294659) (lf 4765294659)) (lf 1585320401323032608) (lf 3424567)) (node (node (lf 119857371898002) (lf 8265123241897275113548) (lf 119857371898002) (lf 119857371898002)) (node (lf 12175328513094859710530) (lf 909828290133966874) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 59930565173291) (lf 3285391)) (node (node (lf 126456052375714) (lf 9150621013826612281444) (lf 126456052375714) (lf 126456052375714)) (node (lf 123709085573325) (lf 7453340379872779288612) (lf 123709085573325) (lf 123709085573325)) (lf 16175186096) (lf 7896125281440327368728))) (node (node (node (lf 253969) (lf 136353804124246) (lf 253969) (lf 253969)) (node (lf 11437512784544503480342) (lf 999873891047030792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410684874907) (lf 7453376422963449479230) (lf 120410684874907) (lf 120410684874907)) (lf 3326217)) (node (node (lf 47832447049751) (lf 136354475212896) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042086981) (lf 7231979442191768993812) (lf 55531042086981) (lf 55531042086981)) (lf 15504007331) (lf 3227975)) (node (node (lf 10671579287) (lf 9150666036628746534988) (lf 10671579287) (lf 10671579287)) (node (lf 51132727140427) (lf 6494001599448057430048) (lf 51132727140427) (lf 51132727140427)) (lf 7584194637) (lf 3424633)) (node (node (lf 1342130966160039970) (lf 909831586185822270) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 6107603027) (lf 999900283486847014) (lf 6107603027) (lf 6107603027)) (lf 1728691) (lf 9371909843336049639448)))) (node (node (node (node (lf 1597573) (lf 9371999915328597213208) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 6051252706886319079432) (lf 12819243183) (lf 12819243183)) (node (lf 14295916693) (lf 101166479114282) (lf 14295916693) (lf 14295916693)) (lf 17114783959)) (node (node (lf 3288604689) (lf 136355146301546) (lf 3288604689) (lf 3288604689)) (node (lf 16711622809) (lf 7453160222693544607756) (lf 16711622809) (lf 16711622809)) (lf 105785658228184424664121374) (lf 3277079)) (node (node (lf 18143619751945) (lf 9371864823832450269238) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172895966150788) (lf 747680008495218710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731273252903) (lf 3424599)) (node (node (lf 2617548835) (lf 9150566962934502342742) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 882793494874718240) (lf 5436465227) (lf 5436465227)) (lf 132507192058063) (lf 1245208))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (node (lf 131953275027600) (lf 738665112659066888) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430036119) (lf 855780693203468336) (lf 14430036119) (lf 14430036119)) (lf 69826438225983)) (node (node (lf 1812111379) (lf 125358016593996) (lf 1812111379) (lf 1812111379)) (node (lf 105015575691422) (lf 909828289194442764) (lf 105015575691422) (lf 105015575691422)) (lf 9371954918371161194702) (lf 3260711)) (node (node (lf 12416393365) (lf 9150620988537844842550) (lf 12416393365) (lf 12416393365)) (node (lf 13356277897) (lf 909809595080851478) (lf 13356277897) (lf 13356277897)) (lf 9076870067985174806694) (lf 3424613)) (node (node (lf 125355399856260) (lf 9371954915616207143002) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 6494019616045590200356) (lf 16040714443) (lf 16040714443)) (lf 9372022478413690945710) (lf 125354526933016))) (node (node (node (lf 10268844169) (lf 117661971955796) (lf 10268844169) (lf 10268844169)) (node (lf 12013838485) (lf 101164197412872) (lf 12013838485) (lf 12013838485)) (node (lf 2040033) (lf 909835988728627270) (lf 2040033) (lf 2040033)) (lf 3318163)) (node (node (lf 46730922074117) (lf 131955757547606) (lf 46730922074117) (lf 46730922074117)) (node (lf 5033746499) (lf 7010501419716539875348) (lf 5033746499) (lf 5033746499)) (lf 15101206689) (lf 3350935)) (node (node (lf 4228128799) (lf 9150566957436944203852) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 855768598575562778) (lf 120410282221763) (lf 120410282221763)) (lf 131407411962059) (lf 3441009)) (node (node (lf 2617548809) (lf 9372026978707803340900) (lf 2617548809) (lf 2617548809)) (node (lf 132506252353743) (lf 999889284209819684) (lf 132506252353743) (lf 132506252353743)) (lf 974947) (lf 8855355973274968883224))) (node (node (node (lf 1216014783430770704) (lf 128657491050586) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015777091735) (lf 5903624713299868942348) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410617757850) (lf 909831585313407038) (lf 120410617757850) (lf 120410617757850)) (lf 3260685)) (node (node (lf 10256777044239291973655) (lf 131956697071716) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 11953940565911115702276) (lf 7453367392674450538516) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1876069) (lf 3162443)) (node (node (lf 14966579351) (lf 8265123246295321624660) (lf 14966579351) (lf 14966579351)) (node (lf 59928551710733) (lf 7674593220167616217120) (lf 59928551710733) (lf 59928551710733)) (lf 69826572574827) (lf 3539321)) (node (node (lf 15704899755) (lf 7453115184498247565320) (lf 15704899755) (lf 15704899755)) (node (lf 14295916739) (lf 7305766428382346068006) (lf 14295916739) (lf 14295916739)) (lf 958549) (lf 9371927857734559154200)))) (node (node (node (node (lf 106663500726404) (lf 1671244) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040452267) (lf 828750301493461000) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 7674755355251759988778) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 10805715085) (lf 112162400469046) (lf 10805715085) (lf 10805715085)) (node (lf 172627486720042) (lf 7453205258689818394636) (lf 172627486720042) (lf 172627486720042)) (lf 140202833862875) (lf 3522841)) (node (node (lf 101715094462613) (lf 8412679167994082541622) (lf 101715094462613) (lf 101715094462613)) (node (lf 56630687948871) (lf 855785094336987158) (lf 56630687948871) (lf 56630687948871)) (lf 131407143526599) (lf 3473755)) (node (node (lf 11476967587) (lf 8486529212276024311894) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 8191264183819008819232) (lf 5302214727) (lf 5302214727)) (lf 140203773485287) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (node (lf 450611) (lf 7453232278088559411208) (lf 450611) (lf 450611)) (node (lf 135804653068439) (lf 7674755358550294872112) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 136353133035596) (lf 10134659219) (lf 10134659219)) (node (lf 1144019320927797406) (lf 855760901994168332) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9371954918370892693662) (lf 3162411)) (node (node (lf 12416393353) (lf 8265096220299510841420) (lf 12416393353) (lf 12416393353)) (node (lf 1712325) (lf 6493974574551758274586) (lf 1712325) (lf 1712325)) (lf 66528037642343) (lf 3424615)) (node (node (lf 6912598055) (lf 8634103170363527299168) (lf 6912598055) (lf 6912598055)) (node (lf 1712209) (lf 7010555471708161441828) (lf 1712209) (lf 1712209)) (lf 62129856913457) (lf 139648178307096))) (node (node (node (lf 1207006482650996740) (lf 126458065109076) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1351829) (lf 855758702970912776) (lf 1351829) (lf 1351829)) (node (lf 1794139) (lf 999910180299456586) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 10268876933) (lf 128657491050586) (lf 10268876933) (lf 10268876933)) (node (lf 15235326147) (lf 7453250299084138692628) (lf 15235326147) (lf 15235326147)) (lf 7181475939) (lf 3522881)) (node (node (lf 6375596059) (lf 8634085144969901506636) (lf 6375596059) (lf 6375596059)) (node (lf 129207314768067) (lf 6493992592248802672672) (lf 129207314768067) (lf 129207314768067)) (lf 130857656139978) (lf 3359091)) (node (node (lf 7046750217) (lf 9372063008604333998182) (lf 7046750217) (lf 7046750217)) (node (lf 132506252353741) (lf 7010555472807673069606) (lf 132506252353741) (lf 132506252353741)) (lf 811059) (lf 8486457120597125791768))) (node (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 6493920523659648335884) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 7674755370644922777670) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747289283) (lf 999880488116797460) (lf 117111747289283) (lf 117111747289283)) (lf 107598678076773038304280612) (lf 3342667)) (node (node (lf 6509830175) (lf 8486511196778003169364) (lf 6509830175) (lf 6509830175)) (node (lf 59928820162573) (lf 828759099197227040) (lf 59928820162573) (lf 59928820162573)) (lf 69826438324327) (lf 3391869)) (node (node (lf 3288719403) (lf 6493920521460625080328) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 855775195645329446) (lf 14430134419) (lf 14430134419)) (lf 8121147447) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 548869) (lf 9150611964845915668504) (lf 548869) (lf 548869)) (node (lf 4228243499) (lf 6051207670890045292552) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 909818391173873702) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 1140957193) (lf 126459138850916) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 7453151215494289850380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1071978764487688286) (lf 53332690034775) (lf 53332690034775)) (lf 3178773)) (node (node (lf 963870386017198226) (lf 139653681234026) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13758931077) (lf 828750302432985110) (lf 13758931077) (lf 13758931077)) (lf 15369781412) (lf 3375445)) (node (node (lf 88521290481808) (lf 9371972926716181774420) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912724033677) (lf 909828290536620064) (lf 114912724033677) (lf 114912724033677)) (lf 110621361578709332299202606) (lf 3539325))) (node (node (node (lf 1409392645) (lf 1867876) (lf 1409392645) (lf 1409392645)) (node (lf 401455) (lf 6125057697579801018376) (lf 401455) (lf 401455)) (node (lf 12618104419007622332438) (lf 909828291610361904) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 206716307161204)) (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (node (lf 1040447) (lf 7010510422517748121612) (lf 1040447) (lf 1040447)) (lf 122610245099727) (lf 3178785)) (node (node (lf 101715094462601) (lf 8412724203990356328502) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503777987) (lf 7453340372176197894166) (lf 15503777987) (lf 15503777987)) (lf 131407143297191) (lf 3375457)) (node (node (lf 15235080355) (lf 9371981935014948159574) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 6494001601647080685604) (lf 7449862223) (lf 7449862223)) (lf 140203773452495) (lf 128653061865496))) (node (node (node (lf 7231862348606289805445) (lf 123158993305676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466515) (lf 828759097586614280) (lf 1466515) (lf 1466515)) (node (lf 1843415) (lf 891817192172601406) (lf 1843415) (lf 1843415)) (lf 140204243140798)) (node (node (lf 12013723795) (lf 128657088397396) (lf 12013723795) (lf 12013723795)) (node (lf 175926021586976) (lf 7453160227091591118868) (lf 175926021586976) (lf 175926021586976)) (lf 53332555735073) (lf 3326251)) (node (node (lf 10604470418) (lf 8634040108973627719756) (lf 10604470418) (lf 10604470418)) (node (lf 1663051) (lf 7453250302382673575962) (lf 1663051) (lf 1663051)) (lf 8121032805) (lf 3457387)) (node (node (lf 127005875364007) (lf 9150639026026098540640) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716465226540220432) (lf 101166076461092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 13577312604388730732592) (lf 8486322012608304431128))) (node (node (node (lf 112159850864772) (lf 123159664394326) (lf 112159850864772) (lf 112159850864772)) (node (lf 11437260579116744491030) (lf 909801898499457032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066955) (lf 122058139566174) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235375299) (lf 909828289731313684) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3342661)) (node (node (lf 10805829783) (lf 8855473095452583051340) (lf 10805829783) (lf 10805829783)) (node (lf 1053962173398212802) (lf 7674584212968361459744) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7315742821) (lf 3252619)) (node (node (lf 1333122667527847972) (lf 101166210785318) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8855446076609906966672) (lf 891813892429758502) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023603) (lf 8486466127796380549144)))) (node (node (node (node (lf 1161964990027153412) (lf 9150620972045170425880) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449600047) (lf 675614717875765256) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 7453277332776530870314) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130775)) (node (node (lf 2214731785) (lf 131956831289446) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 8781316788803793485836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364451415) (lf 3162391)) (node (node (lf 18143619768341) (lf 8265060179407863906358) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377247941) (lf 738672809240461334) (lf 125908377247941) (lf 125908377247941)) (lf 1892455) (lf 3490133)) (node (node (lf 1008894837821472912) (lf 9150666041026793046100) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713499443340) (lf 7453340377673756033056) (lf 112713499443340) (lf 112713499443340)) (lf 132507192090831) (lf 3441023))) (node (node (node (lf 4630683653) (lf 2031736) (lf 4630683653) (lf 4630683653)) (node (lf 7583703057) (lf 7453223270889304653832) (lf 7583703057) (lf 7583703057)) (node (lf 14967038151) (lf 7305766433879904206896) (lf 14967038151) (lf 14967038151)) (lf 893021)) (node (node (lf 7674638256168252833928) (lf 117661435084876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 7010555458514021908492) (lf 8523341879) (lf 8523341879)) (lf 140202699612319) (lf 3326241)) (node (node (lf 10805780629) (lf 9150611981338590085174) (lf 10805780629) (lf 10805780629)) (node (lf 1035945575865442498) (lf 7674728322658879438870) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1071983720075411622) (lf 3514795)) (node (node (lf 1351717) (lf 8412724223781565628506) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 7674593222366639472676) (lf 16040730831) (lf 16040730831)) (lf 8855513644349823500462) (lf 100065759117336))) (node (node (node (lf 1188963496839159812) (lf 131955086458956) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12416606373) (lf 855785093397463048) (lf 12416606373) (lf 12416606373)) (node (lf 1843413) (lf 104465953521726) (lf 1843413) (lf 1843413)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 828750302298767380) (lf 5033730115) (lf 5033730115)) (lf 15101321425) (lf 3522871)) (node (node (lf 1302559) (lf 8412697194487219961932) (lf 1302559) (lf 1302559)) (node (lf 12175328519692063694914) (lf 936849887898239002) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 61030076604459) (lf 3309935)) (node (node (lf 126456052433063) (lf 9371981942711529554020) (lf 126456052433063) (lf 126456052433063)) (node (lf 132505178595533) (lf 7674701308757696561188) (lf 132505178595533) (lf 132505178595533)) (lf 132507124760752) (lf 8412634115505134338072))) (node (node (node (lf 385041) (lf 139652339056726) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 1071931485487693832) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489244874) (lf 891817186803892286) (lf 122060489244874) (lf 122060489244874)) (lf 3178765)) (node (node (lf 10256632915856673923090) (lf 139653010145376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 55531042021381) (lf 7453340371076686266388) (lf 55531042021381) (lf 55531042021381)) (lf 15772442819) (lf 3260743)) (node (node (lf 12819095707) (lf 8412679184486756958292) (lf 12819095707) (lf 12819095707)) (node (lf 59928820162635) (lf 828753601639006240) (lf 59928820162635) (lf 59928820162635)) (lf 7315693645) (lf 3449251)) (node (node (lf 129204361715875) (lf 999903578733396030) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107619411) (lf 101166210678822) (lf 6107619411) (lf 6107619411)) (lf 135255098540210) (lf 8265123213309972791320)))) (node (node (node (node (lf 1335443) (lf 9150666008041444212760) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 6125039683181291503624) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 7453340383171314171946) (lf 117112149942421) (lf 117112149942421)) (lf 17114783927)) (node (node (lf 5436088337) (lf 136355548954736) (lf 5436088337) (lf 5436088337)) (node (lf 136351858475160) (lf 7674521151578461880332) (lf 136351858475160) (lf 136351858475160)) (lf 105785658228184424395685918) (lf 3293463)) (node (node (lf 1261025489527685128) (lf 8412670160794827784246) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1630279) (lf 7453250300183650320406) (lf 1630279) (lf 1630279)) (lf 61029808136231) (lf 3490135)) (node (node (lf 2885984291) (lf 8412724221582542372950) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 7453376406470775062560) (lf 5436465223) (lf 5436465223)) (lf 132507192058031) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027600) (lf 6494001586253917896712) (lf 131953275027600) (lf 131953275027600)) (node (lf 122609976631495) (lf 7453367408067613327408) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884563640414)) (node (node (lf 1812127763) (lf 126457528238156) (lf 1812127763) (lf 1812127763)) (node (lf 139650796011694) (lf 936849886958714892) (lf 139650796011694) (lf 139650796011694)) (lf 8265145767599913156766) (lf 3309863)) (node (node (lf 101715631349897) (lf 9371981917422762115126) (lf 101715631349897) (lf 101715631349897)) (node (lf 1712327) (lf 8781559988681230073878) (lf 1712327) (lf 1712327)) (lf 62129454243941) (lf 3457381)) (node (node (lf 1368103) (lf 9150612001129799385178) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 7010528450110397169700) (lf 14966972615) (lf 14966972615)) (lf 1974385) (lf 128653061865496))) (node (node (node (lf 83572548509828) (lf 119860995244116) (lf 83572548509828) (lf 83572548509828)) (node (lf 1515685) (lf 7453340364479616499720) (lf 1515685) (lf 1515685)) (node (lf 1843353) (lf 108864000032838) (lf 1843353) (lf 1843353)) (lf 3326211)) (node (node (lf 1243006692703223812) (lf 136353804124246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5570617411) (lf 828753600833699860) (lf 5570617411) (lf 5570617411)) (lf 123709957996704) (lf 3375425)) (node (node (lf 6375612447) (lf 9371927886321861476428) (lf 6375612447) (lf 6375612447)) (node (lf 129206375243971) (lf 909811794104107034) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962027) (lf 3457393)) (node (node (lf 7046750245) (lf 8855491124144743727206) (lf 7046750245) (lf 7046750245)) (node (lf 15101206733) (lf 828755801064947750) (lf 15101206733) (lf 15101206733)) (lf 974931) (lf 9150503878454858579992))) (node (node (node (lf 1302673) (lf 131956025983066) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 6051198665889813790732) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 936853183077679166) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293453)) (node (node (lf 10256777044239291965458) (lf 136354743648356) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13758931139) (lf 7674728321559367811092) (lf 13758931139) (lf 13758931139)) (lf 59930162520133) (lf 3195211)) (node (node (lf 14966841503) (lf 8412697198885266473044) (lf 14966841503) (lf 14966841503)) (node (lf 51132727140421) (lf 747685506053357600) (lf 51132727140421) (lf 51132727140421)) (lf 69826572574823) (lf 3187075)) (node (node (lf 15704875170) (lf 7674476113383164837896) (lf 15704875170) (lf 15704875170)) (node (lf 14295916691) (lf 7453340380972290916390) (lf 14295916691) (lf 14295916691)) (lf 8523817079) (lf 8412724187497681911832)))) (node (node (node (node (lf 872488965) (lf 1736788) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 7231844327605877866504) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 8191264189316566958122) (lf 47834326425623) (lf 47834326425623)) (lf 9372063017957162926262)) (node (node (lf 11879456909) (lf 116560447045686) (lf 11879456909) (lf 11879456909)) (node (lf 172627486720026) (lf 720652913172807692) (lf 172627486720026) (lf 172627486720026)) (lf 123710025195679) (lf 3162395)) (node (node (lf 10268893333) (lf 8486466144289054965814) (lf 10268893333) (lf 10268893333)) (node (lf 1468220762757849154) (lf 909828289865531414) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 131407143526567) (lf 3162463)) (node (node (lf 12013838499) (lf 8855464093750886432854) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 909815092638990368) (lf 6375989323) (lf 6375989323)) (lf 131407411994831) (lf 119856968712216))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (node (lf 3691405347) (lf 7674593206973476683784) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 8191264192615101841456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310388959)) (node (node (lf 10403094675) (lf 139651667968076) (lf 10403094675) (lf 10403094675)) (node (lf 1144019320927797406) (lf 7674755338759085572108) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9371950412022486253726) (lf 3195179)) (node (node (lf 6789122479188201341064) (lf 8412670172889455689804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14027366537) (lf 7453205266386399789082) (lf 14027366537) (lf 14027366537)) (lf 7584161895) (lf 3457383)) (node (node (lf 6912663591) (lf 9150612004428334268512) (lf 6912663591) (lf 6912663591)) (node (lf 53331750412365) (lf 7453277329477995986980) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849) (lf 7822239225953552613400))) (node (node (node (lf 1207006482650996740) (lf 128657088397396) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 101167016476820) (lf 7453367386077380771848) (lf 101167016476820) (lf 101167016476820)) (node (lf 52233044189211) (lf 111063023288394) (lf 52233044189211) (lf 52233044189211)) (lf 3514795)) (node (node (lf 14295441557) (lf 131956025983066) (lf 14295441557) (lf 14295441557)) (node (lf 13624729795) (lf 7010555462912068419604) (lf 13624729795) (lf 13624729795)) (lf 7181492323) (lf 3547567)) (node (node (lf 4228112407) (lf 9150593979034708475980) (lf 4228112407) (lf 4228112407)) (node (lf 981897982156300482) (lf 828752502127362080) (lf 981897982156300482) (lf 981897982156300482)) (lf 130857656139946) (lf 3391859)) (node (node (lf 3288637449) (lf 9150666053121420951658) (lf 3288637449) (lf 3288637449)) (node (lf 123709085556881) (lf 7453277330577507614758) (lf 123709085556881) (lf 123709085556881)) (lf 679987) (lf 9371900836136794882072))) (node (node (node (lf 1695903) (lf 128657893703776) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 828743704692031500) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 8191264204709729747014) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 6125012669280108625942) (lf 125907840311491) (lf 125907840311491)) (lf 107598678076771388835266596) (lf 3178833)) (node (node (lf 6509830169) (lf 9150593983432754987092) (lf 6509830169) (lf 6509830169)) (node (lf 51132458639373) (lf 7010555469509138186272) (lf 51132458639373) (lf 51132458639373)) (lf 61030076833839) (lf 3416479)) (node (node (lf 3288719399) (lf 828743704423596040) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7453367402570055188518) (lf 14698569923) (lf 14698569923)) (lf 8523800679) (lf 9371954879332323426328))))) (node (node (node (node (node (lf 286739) (lf 9371972893730832941080) (lf 286739) (lf 286739)) (node (lf 7449468971) (lf 6493929528659879837704) (lf 7449468971) (lf 7449468971)) (node (lf 51132995510293) (lf 936839988938145830) (lf 51132995510293) (lf 51132995510293)) (lf 7986667575)) (node (node (lf 2214731789) (lf 131956697071716) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 7674512144379207122956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701915) (lf 3195157)) (node (node (lf 963870386419859607) (lf 136355548954736) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 15369674949) (lf 7453205264187376533526) (lf 15369674949) (lf 15369674949)) (lf 125909249589412) (lf 3391829)) (node (node (lf 1008894837821472912) (lf 8855473099850629562452) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 936849888300892192) (lf 114362968260804) (lf 114362968260804)) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1884262) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 6493992579054663139336) (lf 7583703087) (lf 7583703087)) (node (lf 14967038163) (lf 936849889374634032) (lf 14967038163) (lf 14967038163)) (lf 206716307144808)) (node (node (lf 11879587985) (lf 136351656640566) (lf 11879587985) (lf 11879587985)) (node (lf 4228309039) (lf 7453232280287582666764) (lf 4228309039) (lf 4228309039)) (lf 140202699612375) (lf 3211553)) (node (node (lf 10268893321) (lf 9371954895824997842998) (lf 10268893321) (lf 10268893321)) (node (lf 15503843527) (lf 7674701301061115166742) (lf 15503843527) (lf 15503843527)) (lf 135805189808295) (lf 3408225)) (node (node (lf 12013887651) (lf 9150639020528540401750) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 828753601907441700) (lf 14027448523) (lf 14027448523)) (lf 140203773452463) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 125358016593996) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 7010555456314998652936) (lf 12282388643) (lf 12282388643)) (node (lf 15101255833) (lf 909831590682116158) (lf 15101255833) (lf 15101255833)) (lf 140203706269886)) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (node (lf 21475229728) (lf 675621314945531924) (lf 21475229728) (lf 21475229728)) (lf 1585320401457348688) (lf 3359031)) (node (node (lf 14631026843) (lf 9150548943038434689100) (lf 14631026843) (lf 14631026843)) (node (lf 58829979623499) (lf 7453277323980437848090) (lf 58829979623499) (lf 58829979623499)) (lf 8121098345) (lf 3244399)) (node (node (lf 100067236438178) (lf 9372063005305799114848) (lf 100067236438178) (lf 100067236438178)) (node (lf 12396716473473078771728) (lf 7231979450987862016036) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507191877809) (lf 8855256894083166552088))) (node (node (node (lf 13691388045) (lf 125358687682646) (lf 13691388045) (lf 13691388045)) (node (lf 11437512784544503578662) (lf 8781559980984648679432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 130854232637544) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 47832447000599) (lf 128657893703776) (lf 47832447000599) (lf 47832447000599)) (node (lf 8338874188302428700867) (lf 936849887495585812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772475619) (lf 3162439)) (node (node (lf 12819112095) (lf 9150621000632472748108) (lf 12819112095) (lf 12819112095)) (node (lf 1679437) (lf 8191093047033168429088) (lf 1679437) (lf 1679437)) (lf 7315742797) (lf 3375481)) (node (node (lf 1333122667527831560) (lf 909823889604427824) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1728595) (lf 909828290939273254) (lf 1728595) (lf 1728595)) (lf 1859795) (lf 8634040080386325397528)))) (node (node (node (node (lf 1204357) (lf 9371981900930087698456) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 5903651732698609958920) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509764628) (lf 909828291207708714) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16712130743)) (node (node (lf 3288473609) (lf 136354877866086) (lf 3288473609) (lf 3288473609)) (node (lf 12416639129) (lf 7010438364923710062604) (lf 12416639129) (lf 12416639129)) (lf 69825364418639) (lf 3211543)) (node (node (lf 13745439023113) (lf 8486421108292781178934) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289221) (lf 828753600967917590) (lf 117111747289221) (lf 117111747289221)) (lf 61029942616135) (lf 3539285)) (node (node (lf 123156108083344) (lf 8412697199984778100822) (lf 123156108083344) (lf 123156108083344)) (node (lf 114362968211596) (lf 855771897110446112) (lf 114362968211596) (lf 114362968211596)) (lf 132507192090799) (lf 3506559))) (node (node (node (lf 4630814725) (lf 2080894) (lf 4630814725) (lf 4630814725)) (node (lf 11879694480) (lf 7674584199774221926408) (lf 11879694480) (lf 11879694480)) (node (lf 14967038103) (lf 7453340386469849055280) (lf 14967038103) (lf 14967038103)) (lf 208914994790492)) (node (node (lf 1204243) (lf 119860458373196) (lf 1204243) (lf 1204243)) (node (lf 140200551833775) (lf 7453277316283856453644) (lf 140200551833775) (lf 140200551833775)) (lf 140202699579599) (lf 3211559)) (node (node (lf 101715094446217) (lf 9371972910223507357750) (lf 101715094446217) (lf 101715094446217)) (node (lf 14027382981) (lf 7674755344256643710998) (lf 14027382981) (lf 14027382981)) (lf 1108012517094375590) (lf 3375461)) (node (node (lf 15369281699) (lf 8486511200076538052698) (lf 15369281699) (lf 15369281699)) (node (lf 13893198023) (lf 8191102056431446442020) (lf 13893198023) (lf 13893198023)) (lf 9372026984762365821102) (lf 117657945423896))) (node (node (node (lf 9731907717) (lf 136353133035596) (lf 9731907717) (lf 9731907717)) (node (lf 1466533) (lf 909828288926007304) (lf 1466533) (lf 1466533)) (node (lf 2040021) (lf 909834889216999492) (lf 2040021) (lf 2040021)) (lf 3195139)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (node (lf 5570601027) (lf 7453205263087864905748) (lf 5570601027) (lf 5570601027)) (lf 15101321377) (lf 3359035)) (node (node (lf 2214846491) (lf 8486484170782192386124) (lf 2214846491) (lf 2214846491)) (node (lf 113813212455107) (lf 101165405372442) (lf 113813212455107) (lf 113813212455107)) (lf 13355938164705535475786) (lf 3342703)) (node (node (lf 1035927981531652258) (lf 9150639028225121796196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101206735) (lf 855774096133701668) (lf 15101206735) (lf 15101206735)) (lf 132507124760752) (lf 8486421091800106762264))) (node (node (node (lf 385055) (lf 123159932829786) (lf 385055) (lf 385055)) (node (lf 101717107957911) (lf 5534689831825006821388) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244826) (lf 7674755366246876266558) (lf 122060489244826) (lf 122060489244826)) (lf 3195149)) (node (node (lf 10256777031044749778962) (lf 126459138850916) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11953868503918561476612) (lf 7674701299961603538964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15772442787) (lf 3293511)) (node (node (lf 14966579355) (lf 8486466160781729382484) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 7010510433512864399392) (lf 44535388921869) (lf 44535388921869)) (lf 1957999) (lf 3473785)) (node (node (lf 11678343330) (lf 5460866824533992112136) (lf 11678343330) (lf 11678343330)) (node (lf 14430150867) (lf 1071957877524906022) (lf 14430150867) (lf 14430150867)) (lf 991349) (lf 8412697165899917639704)))) (node (node (node (node (lf 1597587) (lf 9372062965723380514840) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 6272613635771236352008) (lf 11745452199) (lf 11745452199)) (node (lf 14295802005) (lf 7453367404769078444074) (lf 14295802005) (lf 14295802005)) (lf 16577781975)) (node (node (lf 5436219409) (lf 139654083887216) (lf 5436219409) (lf 5436219409)) (node (lf 4228210715) (lf 7453178237092054122508) (lf 4228210715) (lf 4228210715)) (lf 123710025195735) (lf 3326231)) (node (node (lf 1261025489527668744) (lf 8486457137089800208438) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 47834057990211) (lf 7010555464011580047382) (lf 47834057990211) (lf 47834057990211)) (lf 65427854647335) (lf 3359067)) (node (node (lf 2886000675) (lf 9150593984532266614870) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 891800694129475616) (lf 6376005711) (lf 6376005711)) (lf 140203907735759) (lf 112160387203096))) (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (node (lf 16107577488) (lf 828753600028393480) (lf 16107577488) (lf 16107577488)) (node (lf 122609976631447) (lf 882802290967740464) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884563640382)) (node (node (lf 5570224147) (lf 128656551526476) (lf 5570224147) (lf 5570224147)) (node (lf 139650796011678) (lf 101164465848332) (lf 139650796011678) (lf 139650796011678)) (lf 9371954918371161194654) (lf 3457321)) (node (node (lf 10805780617) (lf 9372062982216054931510) (lf 10805780617) (lf 10805780617)) (node (lf 14027382921) (lf 6051252716781923729434) (lf 14027382921) (lf 14027382921)) (lf 66527500755045) (lf 3506533)) (node (node (lf 3691307043) (lf 9371972930014716657754) (lf 3691307043) (lf 3691307043)) (node (lf 16040714439) (lf 7453250307880231714852) (lf 16040714439) (lf 16040714439)) (lf 62129856946225) (lf 131951596797976))) (node (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (node (lf 1515669) (lf 7674701293364533772296) (lf 1515669) (lf 1515669)) (node (lf 2039961) (lf 1071965575314260038) (lf 2039961) (lf 2039961)) (lf 3350935)) (node (node (lf 10268876947) (lf 139652339056726) (lf 10268876947) (lf 10268876947)) (node (lf 13624713411) (lf 7453232284685629177876) (lf 13624713411) (lf 13624713411)) (lf 1859683) (lf 3408193)) (node (node (lf 2080595991) (lf 8412724216084984234060) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 6125057710773940551712) (lf 129207314784459) (lf 129207314784459)) (lf 131407411765419) (lf 3482023)) (node (node (lf 3288653833) (lf 9150639029324633423974) (lf 3288653833) (lf 3288653833)) (node (lf 16174948557) (lf 7453250308979743342630) (lf 16174948557) (lf 16174948557)) (lf 974899) (lf 9371864807339775852568))) (node (node (node (lf 1433745) (lf 136354072559706) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 6124985642184786214924) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 999903577860980798) (lf 6510321755) (lf 6510321755)) (lf 3326221)) (node (node (lf 100615582834835) (lf 139653278580836) (lf 100615582834835) (lf 100615582834835)) (node (lf 14295802051) (lf 7674755343157132083220) (lf 14295802051) (lf 14295802051)) (lf 57731139018789) (lf 3244363)) (node (node (lf 8191210140627843104918) (lf 8486484175180238897236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 6494019613846566944800) (lf 44535388872717) (lf 44535388872717)) (lf 62129856897071) (lf 3219847)) (node (node (lf 128654538793122) (lf 5903624711100845686792) (lf 128654538793122) (lf 128654538793122)) (node (lf 14698602707) (lf 7674701309857208188966) (lf 14698602707) (lf 14698602707)) (lf 8121147495) (lf 8486511163792654336024)))) (node (node (node (node (lf 1409359877) (lf 1753174) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 7305631303900850290696) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 909820590197129258) (lf 52232641372183) (lf 52232641372183)) (lf 2039929)) (node (node (lf 14026940557) (lf 117659958689846) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 7010501415318493364236) (lf 1564735) (lf 1564735)) (lf 140202833862871) (lf 3195163)) (node (node (lf 88520954929289) (lf 8634040096878999814198) (lf 88520954929289) (lf 88520954929289)) (node (lf 1468229558850871362) (lf 936849887629803542) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 127008828350631) (lf 3244383)) (node (node (lf 15235063971) (lf 9150611998930776129622) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 8781559994178788212768) (lf 7449731147) (lf 7449731147)) (lf 131407411994799) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 116561923440716) (lf 11074183301) (lf 11074183301)) (node (lf 3691405331) (lf 8191102041038283653128) (lf 3691405331) (lf 3691405331)) (node (lf 15101255893) (lf 909823888732012592) (lf 15101255893) (lf 15101255893)) (lf 140203773386943)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 4228259873) (lf 909804097522712588) (lf 4228259873) (lf 4228259873)) (lf 1843297) (lf 3244331)) (node (node (lf 1269787) (lf 8486457149184428113996) (lf 1269787) (lf 1269787)) (node (lf 1613961) (lf 7453223280784909303834) (lf 1613961) (lf 1613961)) (lf 8121032807) (lf 3359083)) (node (node (lf 10847144912193109418018) (lf 9371972933313251541088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 62128917192781) (lf 792723701350400036) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665) (lf 7896026202248525037592))) (node (node (node (lf 147339658526733) (lf 131955623329876) (lf 147339658526733) (lf 147339658526733)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 999913478834339920) (lf 52232909905947) (lf 52232909905947)) (lf 3547567)) (node (node (lf 14295408773) (lf 136354072559706) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 7453277320681902964756) (lf 14161600707) (lf 14161600707)) (lf 15504023779) (lf 3178821)) (node (node (lf 6375596055) (lf 9371954907919625748556) (lf 6375596055) (lf 6375596055)) (node (lf 1053955576194228418) (lf 7231862355198526914592) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 130857655943338) (lf 3424627)) (node (node (lf 7046832165) (lf 792710508083281932) (lf 7046832165) (lf 7046832165)) (node (lf 16175079633) (lf 792724800862027814) (lf 16175079633) (lf 16175079633)) (lf 13651122103079349665842) (lf 8043744270026546003992))) (node (node (node (lf 1695919) (lf 131956428636256) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 7010429357724455305228) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321741) (lf 999907975907491910) (lf 6510321741) (lf 6510321741)) (lf 3260687)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182403) (lf 7453178242589612261398) (lf 125908377182403) (lf 125908377182403)) (lf 107598678076773038304034852) (lf 3211601)) (node (node (lf 6509830161) (lf 9371954912317672259668) (lf 6509830161) (lf 6509830161)) (node (lf 114912724082885) (lf 7453277327278972731424) (lf 114912724082885) (lf 114912724082885)) (lf 69826438291503) (lf 3441021)) (node (node (lf 4228259887) (lf 7010429355525432049672) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 7453376409769309945894) (lf 14698569875) (lf 14698569875)) (lf 8523800663) (lf 8486529178191163850776))))))
set_option maxRecDepth 524288 in
private def p27018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b863bb86e08c5f1e14317477f8f0618ba3bdc77b0c5d1de63bc862e8ec71e0431747618efe18ba2efc7630bbd19563b085de801b1954006464f8c9e0032325c64b00191b9e05a86e69aa3059c6a84d8b8236362a6a6c2211aad00c60188d4c9bff02240128d729bfb37945eb4dfb89da006a6fcc259176d1a1e3bb868701a937de0eb8a109beb096459f4df382ca061208fc165023e04026f8c1d9183d378e1cb83a1183135fe0ec8b54997f378c5a34c1998320cdc60d46bd82b2098c6bf469189a232fa33dc259179501ce35f86bd0eca1ddc348867b00e603ba6f7c25915ad37b601d809b00c537ae12c8ade9bd305a426781869bcf134c0c44de583ae290a039c48b00e5378e14b8c0c9bc3133c0c44ddf8b16191a6bbc29717ad1a8e6bb86a29bbb30940eb8a4e963b2f9c1318b1c9197122446546fb8da61bea66dc03519b537160198dc49bb70f5c1c3469d8eea1a726ecc0b1021a03b26ebc017062537560b78dc89ba705940404dd1833206ca6e7c0310e3919fe33f80729b9b00d438e4dcb81560ea40404dc98156371e1d580809b8b046402a4dc381aa1a2e3a5868a8cfb01cc33e87650d22368c0764dc18b7a0f126dfc6510cc536b632b8dac8eb31d6436e86db058d36961698da49b7b1ba437ac7770de934a610780808dd701cc69480ee8cf301cc33c867d0eea1d9433186eb1b770134002831c9b7309f415e4db7842202026dac159016a36ce1318d469b6301e411a4daf803a01726d6c39305a60c7a6d5c6fd07891a0e34180729b5309641434da7822203ba6d2c54d0699368e12f81c69b43130c6584d9f8cce1c026cec6570641366e33c80728ebb1df43ae85de9b330a3c1434d97804601326cac07b1a19364e26183c69b2334ac35046c38e461b0a6c7c2150b6536360b9842f02051b8e3b286e29b1702ec6a946f18da61bc26c4c67b00e532c603983c7196219e26c3c2150b91361600f808d1ab301346ac80d49a4b06646924d83810a01640268d818cce19c26bfc0b501d935f624289be83cb358c0f286b70edd358e2f78d629af70a941604d798f161b463be86d09aef1d2c3604d758e061b4c33b4d7383d6016436187230ce935c604e822e9adf027469e4d6d8ed61b626b5c211038d188e3118d698c5e1da43be877a8d6f1d5c35b4d6780ea34ba6b2c2111a19358e2fa86228e331df438c4d6184560b023b5c76d0ed51a0634080728e0f1c54396878e8d9f1df43834661858219843674d5f8bfe122431c4c9d8a6e32726aec23b055a0a726adc09b1a251e1e3c487871a01356634387770cc9355e1d680809a6b026469a4d5580ea344a6a9c17104e604026a8c1351a9f02840c246bb8eea1aea6a6c09900a9352e0cb8515037d1ac63b286b09a931aa4333c7650ccd351e0398d2901e935163c486ce994702a4269818c8cdf1ddc337475b8bbe18bc651875a9a8734fc31c4d418bde340469fc62f19461e1a69ec03b00c534ee3bb86bc9a73053c69bc07300b619e43ba866c9a6b00c403146578de201cc32b86829a6719f40394d318eca1baa191c2d3083e0c8a697c03300a934b61d380809a4f349c0394d2b8eca1a42694c6910eca19f2693c67f19a203b2346c7750d1934560398d150cc5349610e8271038d348e3a586a28dcf055c076469f8eee1a7a0fbc19b03ed19463ba86e68c9b0e540ad80730cf219f432686510dfa1bac1e184850639348603a822e8d6702ec08046938d261d2c3594d1f8d1a1dd433146b58eee1a1a329c6530d69347601880549a371e2c3a0c77d0e81346610c81f29a2f030c0a54d158eea19e2689c03900c5344603a80770579343e10e8d0d8332071a685c21d0eab06640e4465b8cb61d52684c5f50c6e341e64a862099330eec1c342b78bea326215ac2b700f60ad2366c5910c85197e32f86cc9a0b068c0d285ec9a0703ec1444d018bea18e2676cced0d9d19663b586590db20b0267fc223058133f60ba82b919f701fc25d4cf9999a006a330c6610da933de11588f299eb180431c4cf38daa1b1e3c486c699e30eec2e446258bde1892677c0e704d11d7e3af85de8e131db438446998c12190a32ec65d0d311c5e3c4871699db1e243b34ceb814e08ba674c6590d9609a2388c7890e21339e00a801709e1339610c81ee99c7085c0f84ce185de003436f87750c95337e1ab83868e53131c3b5876d0e51337630082a904cd10e60cd81ee886b10e421a80cc99b7028c02a4cad85ba32b266cc3af05ba0d9266bc9410a8a24f266ac07900fa061a669c6ed19a31d2c3494ccf8c5e1ccc3b6877e999b06740cf85ec99970ec41b24cc98142059408f8184998f17242e88cc5842a330e1dc8080998303042004cbf875632f60b484b49977094c2f64cb98142059408f81868e3b028409a8054831f1dd438e4189831e01d40c44cb780f6062a65ac3c319671b9c658c7750df932be10a85b0995b0ebc1ae44b785ae32b2259c4b700fa12ca656c37f19570e9c1ae4ca98c5e0b043bd877d0dad329e0d881af00353296231862f0e2e328e3c487789943086c0f94c9f834207ba64ec5ef0c4613ec64dc7690e631df439843e1879e0f840404c998c46325e31b8c958ece324e3c48786992317bc2fc8624991f17bc2fd8624991b0fcc1fa801a991708ec150829a991311dc2428c8787da118a310c5ef0c41) (q (ReplayFast.packedGroup 6 0x53c0ab8b0680072a9c1018073177a2d445088d35152e000c57f8c2f167e336c0928b4a800734d454b812b167a080c131812f15921d7c347866f1a76000a097cc35167e336c0978b4a986b07545aa412b8256332457f412b84c6057461a812b159130d61018197016203b43478d3b03d52ef65538073177a2ffc1018c2f052e2f2c66d813b188d30960928cda981b08541174c05824a1d5a5decbbd17ff0a5c52a4bdd852e311a5decd3516330a5c55c4ab382b2053c5c64aa7956628ec58c8d67154d2eae337805896ff084c6754b47852e2fd258ccab3147601cc6b78bab03c2301257cc02100992b7e0ba82b2956701cc5a18bd7052e29245fa4aaf842605d46e446c182ea1b02532c2cb063916362c680809493028c145c213045d01ce039828b18491e0e0b88d4c851701cc1458c0e8d871204317400b80160c7a360c22119851aee2708560851701cc5a586bb032e07f436081eb0d860224039828b029e37dc34086bf0052293c627833d18b20e541998c528d8301cc5328ab2862f35240c040738f0630fc0398bdd168e303455782030d822dfc0438c2f177a0c5c5248deb1bfa1d9218bcaaf17ba080c5bf8087185e2ef412c8aaf17ba080c5a38b7f010e30bc5de803515be009418b810b00aa029419f8339187630d461c83770f2b0e543c0431797ba080c0a7819701662ef401a8bff0d1a1a7432586f302822be418b80ef163205c409281070f4a01543ca8077037a0af43d1848b8c260ca42cd8530862f116c1c8841b062e122c61c8c3d066e05d425e8c3b0c7e0e646204af984be09cc0768b188d83354452481d304aa2ef235fc01d010a35ca039cc3f0f061aec6f28d7f03ae01cc6f8467586ee016a039c0730d7e1b0433a802503b22be46c58b328d831afc04981fd021a1b044f98a010e4b30bc70746c18cea00a40ec833f18f11afe0fe81971bee19d60ec8abe80e7065c0a7809303fa076470380731bfe2afc012802903d61b0469d86c30d56362433a818100be0ef457c8d8b16560cf4597407383fa065c0ec8e070002053c0498abf03d61afc3608d3b0d8634ac69186ab1b1219d407781410302017c03983ed08f6118c1de87178e2e1c942634e079bee2afa6ffc9f3141600946c58a009bef024c6b94de58d761e0c6f28b3d1aa237da6f2c6bb0f060a2c5bc8d511bc91aee5a186bb17ad30fe69a8a6517ba30fc5244dfd8226044456f8d8b163130fe0ed8c3e9bb309342f64a659a6a29946fe412182420612532cdd91a6a075c0ec8a649bbb33340d94dd98d762d0a6d5c41f01e9369e3798daa9b2304bc02a4d8581de36440a04a6784e60aca531c39714ce18fc5314b639c0e0aca516c63f05690a2e35d819703f61e0c0e8828b145a2a6c5b18b85011207ac361867504b2369a516c1d903ae07440cb8d85025628b412c8ddc9b0b07ec6c28ab31bfe2b926c2c1fb03d61b0c33a8d8501122afa6c2cd511bb10a2e0ec8b9d0516076462e428b83ae07446c281350515384e31882b49c23106c286832c97372e641cc8397173e18fc5cd4e0f84b228b2706c03500a9382e31f82b89c130ad415986131c0f08843204e0598ba144c6294e038a263806165831e89a313440c54def8c2619026d3ca9b1b4e2b3a6ecc9f31b4e28026d6c3df0ba1369e01280589b070f5c2e84bfd8ad21cb238ac6fd07851aee3c186bb16e22ff451d8be70e2a044c6d34d67803a360a38acbfd1476077438a4c038d52199c026471597ce2eac3b28dee8bbf108438a85de97ff1a1406a4bfd97fa2f9a001c059000607aa5fec093029e07ec6d68aa7185e2eac01a8d67021601540528c03067e0ce45fe8bff00520ddc1ca8d369acf07ec0498dad154e30bc5d58035029e37640978d8b1ace01545888077014a300c7008059000600a40f58bfd1a760ccc6c4839517fd380605a814f0ce234ac076825f056537660498aa715ae02cc6e0c0251b6b0164338868901a936b609d80309b4f2b5c0888d8b162130be01381951ae51aee0fd8c2f154e022435d8a3b03ba2eac12a8be68d7704ac56b802500b219b435d81eb032a2eac6e68be68eb715ac3ad4d9b8c5e0b6e36d82c285b30b6c16c85ec9b27056c3794c2f985e28ec0ee8ded1755361604d8d7782ce061265fc613093e1902617cdcf17cd1e0e3c18c2e825702840958d2e8f071e0c65f8df09a731dfc39584c6997f1e0c0ec8b550f060764639c29718e51e163c28102985f32fc6174d1d82221b9a3c4c09f00c51e1630d8284851737b45164283850617941454783968635dc5fa407382be01ca3c0c0871a711df604b8dc08ef70e6c6d6477781220f0a3bac3971b251db61048db486470e741914765816636123afc1511bb11d5e0518d1c8e9f05446d3474d872a0c7a27ec5f109f9103e2f9840e881b17cc206440b8be6102a313c5ef0c4d10262f9840889ff17c427f44f98be213e227dc5f109f51d2e3b6875e8e771db439d47138eda1c4a365c76d0d951cce3b687328e5b1df43bd46898eca1a22379c7751b35192e3ba864a8dbb1dd437946db8dba1b6a35cc6dd0d711a6e36e869a8e571cb439547158e5a1c52386c72d0e191d163ab87448e7b1d5c39e47358eae1cd239fc7890e7d1ce63c487388da71b4c3a747038da61c0a372c6d30dc91c8e391874c8e431d2c39046ab8e961aaa327c7770c9d) (ReplayFast.packedGroup 6 0x28466b48624940305b402549eb8e8a1d8a4f4c4e10a091e063b586248eb70ecc2d647578c26192239ec09b0101195628c873d0ca91b9e01e80648d7f0d841b282d7071d134605484d08cf719bc374467582d202a46e34323883e0c8c66980f48b07139c2ad451780460c7c252cdbf0099117610a85c7075a16b2170c4a507ee11b216ac16b0186051214cc5b90a1e1602137c0c9028904ae0ae826301d904860b1814480e7022c0148674809705140a380cb08d9000e039800300962f5c0958a4302422de40898c0f04de2b6a090cc0f0256290c090826f83a637e2090c12b14862b6c0878b15014e0482095cb450dce2de4607810b19b62edc0518a630eae2b6c02a8aab021a00ac0078037162a354c6c68c1706820ce460a8aed183608241bb87808097000c095804b0256000c085807304de0a645088b3d010e1d5c54b429984de04ac001807305320b54527812b010628ec00142d58106298c51080871a2627ca14cca010216020c3ab828b163109be137800300e6042c524426f8256000c085807304de05e404a8a9b0eae2982137c12b0006042c0398aa714421d5c54d412b85c2000c35f8aa702562cf45a581131592074c6fa412b954e1afc1708203032e000c0858073158a09bc14c812b05aa02ec6c581710202040c62d8b8504be10cc0aa8c5307421a043298e05037d0b564f58ace8257042c559812b13d605d410980ab15ca11742168b9507460b5222ec4cd075605d425d863f173e0e8c19a8b94853301cc00182e10d7e2a9c14c8ac485ab282c5cf4299852e311c0e9867a84ff13bc6fd426f84de09fc03a828a84ff09bc56282030216160c52a80bb1b1604040818c5b170a31644f4827904fe106c2158155072e130c21985ed1a661bcc33f8c5309ae34c437e87210642145c18e84910eea0f0c16a829908ba1d6a52ac213040604ac5678111165e295459886f30dfa1dd42da82308b072b140858583156702ec6c6458384de084c101812b15661a043918ae502220ae4318863f0462160c59a4ae584061a043918213057218c431f8231173e160e2da85829567084c55981111c162bfa559c21317360ae2137cac504062acc137807b00ea2b940b9829718de2e34638839709861bcc37e82330b6a0f1a576caed072e0e8463d4aed99060e5463e49eb8222076c599474b802e02fc060832d08bf146c29085ec84df2acc10181970216088c57280bb0202040c12f841b0c362bb414b8c6f171a27ac63883970986311c34086f30cfe09bc21584330ca61bf439085ed18d606fc24884d71a96145c289829908be1d2c1e383c30ea615ac2e14aed82163632572c297171a04445924acf83b62e72562cae5158a299c14b8ace95cb2b940898b84959f2bb40898b8c958b2b3c583811315892b3e0878111159d2c4627885ec95ff2cbc1cc8b3495af042c55fc0a703092956597839716611c9603d81848d7f0b840018073154e1afc5088a010e4a2842505c5c704691c96527829714aa080c145809d0e4a27ca500ca21140204345058bfe8d7f01cc00186bf05c128ee0858d2e8d7f28ec08586be9477080c51d810b19b62cf45648b3f021a2bfc5a58c05185e2a5a51dc2030216336c0518757052e0a2c51d4ab98c2a1902524c0a7030a062403d8a48954f01cc001810b0d0d28ee55c8c2f17951a1e053818500f608ba170c00316861a1c51d8aa716e2044c0888be715ae2c446c58b4685bf0b8416f85ec954f01cc001810b1686029c6bb8b468d0f01cc3438a6317cd1afe0518d2e8d0f01cc00180a316862b5c3438b71021a2f9c588829718722fd2343cb43052e2fd46a88be6800701cc55380030d0e1afc52180851556074c6b78bb68d7f1a1c0018073157e2de40438aab0d7e303a55fc687154e1b9e6078dcd176e075460f468780062a9c0398687010a1b9c6398a968dcf000c3438085154e1b9c0ed8abe957b2c7462346e7800601cc5ee8687154e01cc0e986e68d0f000c5538687142234d454b8087167a2d2c6e68c35167d1a1e001807317ba1a1a54dca9b010e025455e4a9b9536022c5cc4bdd8426020c1174687800601cc5ff868716321afc5ee4b19852e2ae40438b8c8d0f2f74039800317fe020c09a8687030a062414b808b00f631bc524c3df04691a1e5ff8dcf1631000e55380030d0e29246074b558b2e1902524c1d304aa2eda35ec07b1a411a1e001807314862924343468f814608ba343c0730006290c5538c15181e2d140518a630d7e2b6c55580b3004a2d54343815904121a3c6c486bd07222c546f1808102e630725aacb450d7e298c56d80b302b2082410a8c211556298c56d8b551b120e641d18c1896ab009434346bf82761d5a001caa700e6000c35f8b5498f30ed419646bf8406065c63c81db0d7e2afa69dc3970de5330e04e8d1298f3084c6b84c3f803a01325aac003187e2a9c0ed8b5498e7074c6b78b3e893f184c24f8644989f00741bb804d1883360402d4c3f80062a9c0ed8c728243059409046e7852e1b9a61eccf305811b9e6b78bca80072a9c03980030dce29245084c3b8b421902531c0a3025d1b9e14580750146029c0558a2114c2282c0a7821304060acc15c825f0dce334433f839914c5282e5058a67149d30e60928d53177b003c02a4b5189c2140a533c1710426299a3afc58b0abd04be0198d908257))) (q (q (ReplayFast.packedGroup 6 0x3b462fe85750c693b3e30585289d9b33042f64ecb87f617b2764c3fb01fa2c72763c4871cbd3b1603d818c8f0f1e1c3124ec386061422760c3d9060a0e3a75fca49191d3af63b58d6298fb15d463e4ebb8436173a75cc16301013ade39687691ac53ad63b486209d670cfc09e4eb1866a14b2757c6090c893ab60b1818a9d3b086c2d747398a6a1ce26ddc0911b750c8e0af832285330e8c14c474b876e1d2a3bec3990ef91dee048877a986b159461a405d804e0172720c2111c8135ce1d18d7298f7084c63d4d7782d235da627c08b189d1dd604a87749b4b0e6c6d2476582261d920d1c1a31d393a161c98e84897305bc25c46af82de1aba736c0251cd936e60b88db89c7f030c71f4e198ac638625c6c0a31719311e29a8c469d570aa467a4ea988fa2dc2268c16909a136be0428dae9d4f086421c4c9f842e327a752c36106be0fc416b84189d470ee410d80809d4308440e64e9f842235c274ec26d03953a6e0cc81ca9d3317a42974e978bd60a2274ac09f00cd38c60cb8e3098bb129c5a3484388f2210a609cc5d18ce15346094c3585d630d2421c4811085276e30185f90bfe276a749c61909be14a2748c0a304692a5654a85c29d1f206c41282eb10393a360cd81b29d170fc42374e8982de2b9269bc08b073234da743c4eb0035341e2fa8d070c693a1616683690691338e0d08ce29d0700bc27b82f095730ae455c82b289730ec423484b89d0313b41aa855a8b5714b429482810c2e04222d4c5a900fe16aa39cc4d9188e15d439c4cb183fe025c2df8cb0807b00f40314e7f85960e541bb802900e634dc33880e51a620c7273ec56d09f139ee23c83eb081139e631a8c950c4939de32c8626981f303c2654e758b1214b2739c4010bd939c62f185eb051939be0af841f01dd39b6043805a9cd7140c734c5e70831399e1868e1c9ccb30742e04e638c2e10f2510c483144139860728d369cbf1e1c6b14a6194c20dc44fa4e5d8aae07c272dc41701c1396626d856509f5395e26f85049c9339245204e5589be1422357c469029514c637a86ae8a5b14c42f0852c9673054459c4e538bea18d2728c3570ab535361528d00990b0b4c1a44c8182ae353263fc023009a0bc4370866498170fa42044b0584560b1a28bc2cb0a2d2b3637082ee941304345044ac3959a04440898ac2959b2b340878b04980331fc6048c010a1e302a63fcc8518fe14446404c858a2614546424e4f855233d4726c2c11c971b6c3c84e4983a2292a5d6c1dd144528be5d681db145d391e304862a9c8b075c0e98bb894d3074c5344e4389be14ba720c0550022071a6ddc6690dda36ea2acc5570ab214a2679ccf3058538fe0b58433024e040a71ec59d09ce14a26dcc21d1b7138ee16b835c9c7302cc0a04e378c2a190a71acd05038d38ce17285ec9c63080c0df4e2f82ba03d2716ca490c4d38a62228e289c570ecc2a982e506bd21d643a847910bd38a62fc88d28e371d1438d4e278b22389630886409c4717dc3104e2187de176630d85ec89fb136c27c44058bb2101427e4b4589c21aec5a2855a9c3f0d5c1c64e1d89be140a70dc477090e118a70cc57109ba153a70bc2f90616006a6ebc00f1bad385615482c29c1f00f40344b2d97aa2f9c2a68bee952b1ccc3a946cd8c221b32548cb2d152a0da45484b2d86de0dc45964e0b8c1618aa703cc0f0991381638684089bff16242e54dfd8b0a37ee3918680856f17bc15682b69bef17bc6fb4df989b613ea6fbcd69162933be3038cee9beb1d8c32d85c09be31d8c6f5c73509f134fe69f86369bcb17ec6f24ce999d21e326f2c2690c4a197e32f877295572aac3b04de3967a1022311c5ef0c45373e10b81a10391347e6cb8d1f01d9364610887549b17069c0d485ec9b03322424287190e4e13226bfc1fb0d0135de26784ba8c97064c3254d738a2a0c826a6c0b50dd5352e5a383649a930e743794d2183c62fb2641c54903e131f62fe863698f7029c639c167010131c60538c6f82d20202635c20f0871316e0b38bd698b3005c5cf8c8d01c1314e0508e0c988f15a45bc47878f0e1d9a61ccc9b0c4130d626d84fc985f0dbc1b48a80984317bc6b48c8e983f170c60ec65b0edd1296252831c801b1bec0064c1b876e1902135c0a901362a1a132c2650bae09aa60cc01d06de016a60bc46106911b1636986c48ce7348c339805a982b08741594c0f8e561dfa602c21901012ffe2ae8cd8896f12dc5424bf5843a071a5eec0b1016a29c25ebc21305652f2e0b382b2976f010c00d4b9f89d22e7630c85ec97370e8c287831e973305ac0618108972b05b410c82b2971b08441194237813a0192118c23700ee08c25c2c5750a7a170a5bcc4d909f52dc61f4840a8e73146439c872e96971cac3c74b4787ee11ba5a2c21b08711d0e39987429687027c0324b3f8bc2141259ec70d0efd2cd6243847709912cce367873109f217642044b3187e21062583c5f509c20d5c2368b070ab52c961838418963b186c21e4b198c360a1a58ac5470c412c1e2b784830c692bfe120825c95db0c342844ae5817a051256dc61b01f60a1a567c4e10ab52b261ab846c958b1c9c2634ab38e1a1dc43124aab8e12102a553c5f50c492a6e27284e300352a5e1f8846c94ab05b40a24a4f8b320202524cd6d0585290e3c0874294770eec510c17909a9) (ReplayFast.packedGroup 6 0x3eb60b580c30201264e4c98fad134d3f9e17184009fcb0b5c00d4fe3816203ba7f0c2e306b93f7e144828502e2040a7c1cf2f1f923e0a35ac0d50d6a1bfa4b8c07512e13f762b7855c9fb70a14094828c9fb308740e44f6d9eda11ca640c41f190124de15089369faf01fc15c4ed38bde3b4a7eac2a505853f4e2708acf0ac2066c7e34f2f848217624bcc353070d1e163c2828287bb0f7479789789fa3186447085ec9c8b3ef42f64a45948a28a47228ba69f9f0a247e6c0c70bd93f2e03b807505713f2630d8eca9f8f15842c781ee9f7b090c122801a942317bc7b58a1091c3091c7e345b380ee01e42d948d791da238424288d6948b3ef45224fc78492006a7e2c5b30b993f0e6198a5b03ae2fea7e0c21f0391325e2fa8c968c770a9431d4e798bea39e27dfc4891325250e23e847f12853ef60ee81d1146d3eee5298c2903ae2fb2681c61b07f609242f649198c36340a3f6c5eb05091f8676e89188fbf1f7c3f6848d0fc11fce3f984850fd529165ec8e45148903fe07f8b1c9f7302fc06085ec9f6f059c15c4fb59f662f640ed8a44934b17dc4d24fb383b2078c51b4df78ad637da7d8c3fd06bd1afe10a8232869f0e2c35f834f199526a62fa85f913513ebe26d854e9f5b0d1c4a3499187d60fa44c84fab84260aea7d4c6190a553b5615482c08e0f17c476a46358bfe1c1c31a479185521e4476e497180f212f24a9c95308f211ec4a0495392f212044a943dd87d60fb44b843cb87ba0f2c0404fa78bde3b827d2c6170bda3a1e2748e869bb70c046ed4f439e86006a7d1c48d11990bee17d84189f4317fc0738eab0e0f1c1c21147878bea1e1a3c0cd5f0f021e327cfc0431bb93e760858294920715944814f9b9aea0f0a7ccc5911c4e172c55785c89bf337e43134c358be230d26fccc9b1bf12666300860713313c8615485731e413e5e194852c952b15942a1822b152a37e27cac733188d3e4e1df8c0e91e323c42b1856511e5232e24388ca8fbf121c24487de8aa3136c2a84759999e13f22e2c7590b893e460de851886a312ac1a884709f1f0ec425a4f8d876638cc1b24edf87923b7a38dc71b0a9d3c0e00c8400986b30d43b04f019e023c0a7c5c5d119b60d0a7c4c2df06593bb62f88eec9f0f0bac39b4e35843e38d27c2c0790975325e64b86249f070fe46534f81877212d27bfc6110c8532661a28c98983b30742e24f7d821a13227bdc3f90bd93de635a86e89da312247684f77853e3aba7bace170a053dce1d8835e92e7165c1e885c892970ca47784939929624e2394c7290c4924ee4558567118924e649d847f08ee24e249dc93b08f625ca5cec4df17393ca62418f289ee3239c2b388b0922f17ec2fb89169edf0eac1a883869edb0ec425d4f6b8bea17ec2fb89349ed317bc5084f6780f212d26d8c07f1b613b96772838c9ecb0b5c1af4f63920a159c45e4c89920a158c4844717890a1c5c6444f4f9e9e159c2b188b89ccb39946b14f619206158c4834f5f9206159c45d4f5d9c9a18da7adc56311d13d6660f8d629eaf3b741548e4c9a0f12246834f55843e16ba163c72d0dae0b1a7a9cd3506853d4617285029e9f24042b588b691e324042b488f090e711dc4394f4d8ade172a4c7c487131d3d2e1548d5e9e93165429682110b953d1e26e89ca9e8b3d1423d847712b93d164d8847f12a53d0e30c8f4189d617b279fc48d090e265a4d9c88108ee21da4aac9b308ee11fc4aa49b392be11ec4d94f3d891a26524e1c5f713853cee30b85ec9e7315944124f37909e11fc4404ee38552323c77187670982324c67a4f3590f211fc4234f33910611fc4284f0b87e2010c01f841892ef25dc23d893e90af215423b88568cb319643104e058e52358a61cc565187213f268dcf0b1a363ca239bc4fd1c0a1cda798c3eb1e5f0fa44c9494d88f212044a64f2d8ada3cae1758de290df11e423e886e9e5315ec2fe863496670bac599494b88f2120423e894a9e4f0f7c2e64e418146390277bcef70e6d3c9624486349e4711f441a4c9d89b217dc64e4f0f8ade3c3a6c3cd870ba13c867268edc9b1f363c2e84f1f8c320a226f1c5f31bc53c7604e85cc9e370f6c26a4f198e1e1a6c08b4f1787b6172278ac3d70b913c4e30486409deb3bd41af4f11807601a2787c2230b9938ce1718e329e1b395c29685cd1d263592780c5651e013bd603f80791de93c2e26e857b0a9d3c262e485cb04223c1e055822e9e0b0f7c2e44c358e6630d2781c8f10ada22da780c56711653bd61178ef4908b211441f847f10ad2116240847d10893bfe01d80649dfb0aa46cd4cff8db633fa77dc01300c9255e2b3856512ad3be62b3856512c13bde386840e968f04fc5a34ef5874e0ecc2e74ef3874e0d7a59ecb3d081d3bc630b85289ddf0b741d7835e8f230b6c3c84eed89b6159427dcccf09f53bae11085ce9dd3184c2f645338c2e14ca773cc890fdd350e2428e06969717fc2468d42898f2d2c2634ee586ca0e9c1c7498f8912263a3c0c5f50f013afe1508ebe9dc70aa475f4ee18bf2284276ac5691da93b7e1ec80809dbb180415486369db71c3439b4e198766086c70c4ed985ca0b5c2814e1983e200641b24a438bee290c70c4ebd8a763b4475e878c9daf0c0c70e4d1782d6345a265c72b09953b562a08ed38e5a1da43134ecf89be3b3a206c70d0819)) (q (ReplayFast.packedGroup 6 0x30be15282a111512ed615082a50f9124de152893682ef06240a4817695eb30bc57a4af7976a2bdc1b88a86976b0ddc1b48a849767442c5d981ff1769442e0fd8205177503ce08880f2a21300640d285050625441e1658b9aa20b0edc7d7852500320cb2881c0b11a4d44062508b54a1ff010c189506f86d241ba4cdc41f1335416e2c4905aa1fb1bac32b8fbb80120c725e2ca29178a2fb40e98a5294533eec0ed81d514513eee5d381e1146d3ed67da8fbaa1f70d045124bb1946a2e965ab81db142528d60f081d51429289e108822e944b2ec451a8ba5144a2ec451a8ba5144d43e61508922946b2ec40ef81e103aa28d2512c1d9144943de7fc90f58b1e172a79dc3ef1e7543ce181850aa1e30a3c57f4f9388fe3e4a676cc8f19da322a38dc3470ace1c6c23150ef8b223c12876c5e50bd214a2875cb8302222c6a5d2c1db03c607845d250e98676140a74cc5e51d31439e1488e46a1cb34c418f503d8c22139c81e50e387ee11d2870c3d706060e3c2858d6f1b0539a61868e6915d93d063088f40a1bf005c1fe8ac188e62b0423650dd90c211f444050db88fa2162439c87310f937be2538dee81df02c40af80eea1b311a465e40f1816203c26dfcdbf2095435e32886dea1ab0e5465a904aa1a705747f150d18122365a3acc5650eb129262fd8a48a19f12bc5aa50cd8a76200a865d01d0b9143261f185d08fe716542e547df8fbe1fcc3fe50c78c320a32299c3290a654316273855c9f2318147c850c38b16172485785caa18341cc75085caa17f139c85ec59b0ab942ee0ba84b4a1730a8465450b788ea0b5421e50b585c611941b250b39f72006a744c4731d1211b281ec59b0a51404e809801aa03b0ee480e44b18c2612c43224e49855a17ec29f8bbf0cbe358a5efc6110b3614aa5dfc1bd20792ec65d88e4914652ec65d881d703a62efa5d8cbb103ba2f7a858c44d062542be7898aaf0d3142b62438e52a15700940438058968700ec5a150a9855a429e11d829aa14b17ec58a500389ce400a060c0bd018211ba851c3db070d42862c48582a13f31142898be08fdb178c3f6509d8b5216b41dc8644977318140de90348cc3322c15086609397272c5e28c2903a22fb24e5c9cb03be07545ec49cb977207645d344258d961c4c13485dd084927264e5853f0a8a151c4e449cba13a274429e89caa13b14e42a189d8a13708842d75099839a072413b8d04a12f02d40775095816a05026c5cd8b03dd424e1d884691c7542461d88e3aa11f362c672508d85a60e6c18f508b818e04227b2c3a71ec9422611d829c958305bc0a24a0782e6041a4fdcac1140e27ea843c3771cda3a0c372c6e50ced421643d817d0f45420e0d08217038d420682781cd018e01ec080460d8c1618340e6807b020d3fce0618ff2a0ff02840c6507d875e0b741964e4d98fa08ac7264883910605f43d5507b9e3211cc237850705ae3dca83cc3a50b0d41de1ab8472a0eb126c237411b823602ec0825073843e0732838c171020d41be1c983c4a0db08ec3ae506b852241a6307862aa0cf137c7c18e56a0cb13a4195852ea0c717c431185d309f541862148342a0bf17d47b44f198bce11bc23982e51ee5103e78c840ea0bb0ec41ae505b89ce14aa82cc35b08d93d662b9822b1eb1415e0218fe49eef1cb470386d709063ddc1615033a0662a9a82ac461168133a63008ce919e9414e4e7856d12d141460b180a91a5907ce10d855703e5413e68281ca8d3f007c059808d02821a7c026504d86d23a0a6e3c0a502ea371a825c39b05a60c720d4c1f303de06a42ad4dab82be36aa74ec5571d392b06089811115814126270855ca08f162c2e550458b161572821c5ff19d2357a820c3450ab540fe2ab835e816f02dc058840aa07b08ec133442187d2108281dc3070a0540e6087810d1445326e5bc8c9b1c4540de20f84a4a06b08ec1508266a0671da4818c6cf181540be1838e1ca05b086c815cd8b03e13ebe2928fc08e7317f439c4dbb872a36ea6c0c4771b011d3e086874e90df15947d745518aca154242bc86f10ad38662ab8e1889fb159427e405d8112017262cc01918b11d3e0a88fe2894b04446dd8cd10e9e002400084a4a05300d467c4b3d8be62cf2813c47b0ec1169e30885a70c85307660e8b14a04b08ac654502389461352810c63f09a9407e0548d56979719043228221179529265248620949f165c527501d842a31c280dc49b09a9363e6c785c8a033121c67a501780f601f42d75015873a1184642501391c23f22808c0f70511403e2f185e50199403627182ff0a05281e089810d140d402e2f485e1050d1a7e34f8664a013148c2f64fbf82ea0ae279fc6190a5d3b1603b8ec493633cfc7df89b0a00f2f840e98a4c9ef713942824d37805234da4edc61b1ef526964ed89a4958709045cf4a098b1e3fe42e749fd9586286c50489fc8e2f11dc38b500585fe0fcc20c50038b121572765c6171d952b16396848315893f760f48fdc92ff25fc4be847f128125fe23e848112b916ce2d985cc9287250c4bf848112bd4006152829c9fff23842ec4ffd875612ea7fdc20f03e517661fb85d89fd701fc7f54ff9841e08542ae4ff789c2395c2c48c6b0ab93fd610781ee9fe705ac0814ff18086140a7f7cfcb05153fb62d98c0c921b0aa44864feb80f208ba7f4c19b03e9) (ReplayFast.packedGroup 6 0x34a41098a7714f229fc28a815321ca44d2896c3bb06850636541839515021b4c09a81f3014e27bc6db84cf14ee145428b810b031944561d883bb026a0854887d13b068542661db81351f5f085489d4d57842a355a74eccb114f5380e3298e309a2b0ce454146d3812202543694135826a2a0c68a833913dd068e8968a76826b068c53b813517bb44b44f7420b809a001418f41359f5e2a1c1ca813514de05340d18a7702ca29cc04a817114fe08246998d310e4104d67d78a87072a068c53b814d026a29cc04a820b083e2a240ba816f14fe2f7410482631a66349c69881111b3b27bc390c33f1516380c540420b9f5e2a1c09a8a73012a0e540a6910f1b3a443c7d78a87026a29cc84c8a7f02ea2a242618395012a12944f781a314ee053403e820b04062a3453c833f06422a043768d310e421c0424a83c3078e18c457b85b51d39443e0d1913d14ed42667d78a87026a29cc1ca8095034629dc104913d000d04d67d78a87072a068c53b813502c605a40b389ef14e22a2453f8091083e1db27d7cd15068227ba7b2c1d914ed345654581a303b629da5c6c4e70aae14aa3a3c093011e1b4e53981f313dd19e68888a7e896f0e8433c41a380ea01ec0d18a6f0da612dc3a381c70022282e88780548e8f068c89346d3834629bc03a807b02161b4c4f780550022445c0e346d3834629bc03d8a7d0da609d468641a380f6282c12f874713de12dc0d18111151a29cc369816302d206643aa8bdd15123ebc2868a831b56107c1d086970de20c82505c07500f6071c00881991416042c02a86d313dd282e03d81c7002201d47b284b68e8f01d45458a2714f6077c53e8a75006a0a3c02a44b7951627bc03d81e103c629d453e8a7b1a1a09d41388a6f096e33ac53946d3a29229d22c2c6970de219e20d1ca8b14fa042c2b7807b03b629dc0d18a6f04ea071c0e68b8d034a10cc7784429866a2a1a0d1c11114e605a454483a514fa16140488a871516068c21487471a6219e419a8a828cf3107c190458582ce29fc106816915120e940a686830da62a2c214c16714fe08340b48a890c660e9403a807b034616142da85bb046b08d453d41a380fa01ec286850f0392068c84c8a83034a10a488a44b793de023453f814d00f63454546915b03c229d453e81991a1a3644505827704da097c286851d150617b433c8a8902de29c45ee8d1d1a3e1a5c6688a810de219a45db804d07fe00143a6831f150e0e6c25b515ba2a627ba68ac9ef1a2a454e0f18a7a9a2b27bc046915314e205bc54483a522ba29fc0a6807b03c229d453e81991a1a19e46c8827704da2a0c28f85ed01962edc5408d151b2d282e03d85250ea919e6046814d00ea01ec20f83a10cf2129410681ff150e2a345058a7aa2a745744f7915315060e8c8ad915ea2a727bc8ad80b522ba27bc8af8399150e454c0a6807b13de343412f8d1f065e2a028afc0b5029a01ec33e515d93de081c1008a7914f631ac8a9515b8332454a8acca870156077453d4f659eca01528abc3b7065945560b88108a2a7078453a515183fe083453d8a8d01560eb46db4dcd821603b40a8813914e5289e0518a26971b071c00a81048e3b029c6e9433787260b341a541f394fa0cdc5418a8b1b9a29d40f98341150d0cde09a8a8b14fa373438e8a7500220cdc0ef8faf14f617245c6511b8b7e41ba09aca771516446c53d813519b6075453a5131866e2a1a6bfc50d0a9a2a1c10b8a79042229ec10f8a8d03f235fc39191310b0a16ec545513180fe01ec318863322622a222a6c21714f2084453d821f151a07e403f807b012e0e642de86830da616042c2854d0c6218cc5428a89097a11a414b8a70800f05741318d331a8e1ac400381bea29f106c28683291b3a2a0a8a6c15102a629bc13e8a7ea2972a2c03c807500ee45244f7913b223945260f08a8aa28f03147e64da1872e36828a2c9ef2287078c545514182ea18fc2ab8473097944fe0518a7b151607640ef8a771a4b29f46928a74a27b144c545513b8146020289cc15303fe1bca89bc14514e144d61028d32825304a453e5133875a18fc898c4cd097544be0eb8a76a25b076c545512b83ae29ea894ca7d04ea29da5dbc2d9176d449e53e827514dd449604b870120de16fc545512382e6040a890c0a103ba27ba88fca75223b077c53d4dc78742371c544511b94fa37340e88a74a09b04dc6f441f383c2077c4f78a7b067e2a0409b8cdb14ea00bc88d901d15120b2c1ca8abf02c605945388a6f016a107c18e86e90dc2193c8268195150a07cc53c511b826e02841dd8a8d053229ec66d8a7503aa29dc10885c9046904d609a8a7ca233025c2df83c699c7155c671511784ea29f2362c20703d61b142c051158bd6178c286850f1f122a0a85ac3b12169444e07c8286a22309c453e4f65827629f21bfc37f1ec9371e1ca8dc7150d369e2348cd894ab030c52a4cb183b22a2a5cdcdcf14f1195e0ee8a74853308042de8097072a078c0ec81df13de29f453b8a751b9a34945398a7f02a6195c5cd82c905a61a0c6588da7150a1b4c261836705322a242a48f728caf077c53a81e313de29f46e68a7303b229dc6928a7f02a6025c10083950cad309654581d514ea309453e510f824a29f2886c081149e2d541d585cea21715b445e4935854224d2218c2a1125d10a621884290bd9)))) (q (q (q (ReplayFast.packedGroup 6 0x320a140c21b1cb906fe15e81bf151a0a0453b812514de055c1cf8a83001202bc09a8215041610d4040913b014e02ac4f78a73150e04441ca8c811a4e2a2412f8722886b06fc546812514de055c1cf8a8300120e441d983b90d062a1454486f105a6107c18e42bd824a29bc1408a77057a098c53f825f0d02282a15eca7b0d020a0453b839f15060af453f87211b8e10d2390ca7b057a29fc3a381bf151a0a0453b812514de055c1cf8a83001202bc09a86831a8e1bc420d841f15120ee4360863f226635dc39080ac857b1a043a381bf151a0a0453b812514de055c1cf8a830012005409a8a671b121db414b86f50836107c53c8a89057a07c42a48557150a0b4c1a6845b096a133c671c2bf14e5299e1cf8a83026a0e441ca8081150e029421a4681837e2a34110821b14cd06fe1408a771d3a06fc107821314cd06fe1cf8a83050229dc28a812514de04d40df86810646320e13182b314fd1a060928a6f050229dc340826314fe06fc5054681873e2a0c1d1812514de055c00486830de21a04329828114ee145400541bf873e2a0c1d1828114ee14540928a6f02ae002412f83230d021a0c32986f10017002c0df4323873e2a0c0928a6f015e04d404186d301022a1c1d583a715120c8c54242818502085c10e8a6794f20a5c53f4281850236e2516c4cd09691d2607989ee85030054140821d0a9b44440e344298c7e25c2140ca8b14fe04fc1cf8a83024a04d4214821f0a9a0e441ca828101011536092839f027e10a410f820b0a1a29bc0ab8a8300121a0c378831f05a62a1414b8ce314f110a680790ed0a52179c066439f824a29bc1cf854d14ee098c53f842913de097c09a87490565282e09a82b28e93084c895454d885227bc1cf825f002a35ac0794429885214341cf825f024a29bc00a81f314e605443a48a7f04c629dc0e383290a991d262148135064e44fc5458081042608747b28a7a8a9b1534898472384c628b453f46f9824a29bc09a8aaf015629fc6db826314ed10a61cf825f085200540e54429885229da1cfc12514de00241cf8391076a0ebc1d483b715122a145438a8d02be1b4c341870306622a0454585b920dd0e7e19c89ef085229dc0798015026a0e7c10886f888530ce45ee439f824a29bc00480af002e1c8c1088213041e29dc53f8a7902ba0e7c69986d308511a4e3498e308e4704945378009015e04d4040913b0106029c4f78a730222054469346f997362a3429281c88b0f084400a8da2873f34ac35880f51c2238c20e7cd4704be072a092c125039e29ec1088a77184a2f720e7d145024a01dc0078a0a824b049453f81cf14ee32c453e8a6714f50af61c88015076e0ee41d98a8315122a1423082d3057904960618a71001200540ac81250416161c1c883b707720ecc3418a8315122a1437d846105a60a5c1cf834c8b0f073c2c2ca771516149e09a81d903b629ec89d89ee886b075c4f7420b826a020c3698081075a2a1a092c0c314e205640e78a77001202bc00a8135151a049404186d301022a1c1d483ab074e2a0c5448a850a2a18cc230820b0e921be483c8da5073f15240f88a7884171b4c54383ab15120e9c54284610327348c0a04125951a030c5388159039e29dc0048585073e34cc6988125083610cc6b98a82824b030c538800902b2073c53b839f0d021c8c0928a890326144454541938c66002483c85490a4d04961cf801718f22a0c53e81cf14ee14540618a710012056469986671a62064c503810b024a082c4f74193839e29dc28a80c314e200240ac86810ca6097c71881bf14f2064c6588a7518d629ea1cfc0c501860e941d1839f15122a0c542843520f9161654680c3026a161430b86110a4e161c1c883a507322a2454383e10975161e2a4850d151a29c40ac80090d021c8c15285868a4f030c53880150a4d16160618a71018e031400a85ed09ce149e0f8829714f1073e88b81ce8a3f147c29385ec857b320c1a6400983f200548a18009038d0a0654380ab014a456a004c2bd151a0a045418009228601c4057813504be0924816850d0a3a166c2ce90091f92031c1ff8a6f097a2a242c28daaa05b450c0fc8db9802a072215ed14303f200540e3820d057a29fa140d143050219e412480092286005c1068205151a29e429285551f92455a15ed11122850a068a181f9039f00540e34009a28607e400a81c722860024546820d0cf100268a181f9015e00548ae83b707720ecc5418a89150a0af40e7825f001229bc20f8dab19a6412a004c015228607e415e81cf018e0a0413e8a7f205a002215ed15d0b4a14341d98a8507722a241db8a83228607e40578015026a07c453c820514fe0af46dc825f064629ba8aed14303f2005409a808103e229e41028a7f2297452c69251498392402628e9008a28729dc1048a7f040629e400a8ce4a25b19042f0855a9b9705546d04b9b87320e8c5438dcb150503ce8a18a7a8013081453c400182ba1b4c0888001000a198c33386510d1a03cc076841b001244b4546910515060e543a691350a1a2e6a002c6d3009900060ae86d3000a000401080ed14ea1a5c6958d910de214343a68a830a4a2a34896c399041a34ca88aca83222a143c545511595060b2c1ca831f1a621c043ba85b9151506365408a8305960e54369813507624454546818d14e644b4051913b1b6e) (ReplayFast.packedGroup 6 0x8d40f9850d041e2a0c0c68a8d026a0e54075821f01020ecc1058a850e020b4c872423583e614341078a83031a2a34545800700ee028c0528a7b150e0e5411a8a770a46077c53a8a7d006a34340cc826d003640245db82c905c62a0418f8a851a62449211ac319151507ce545823514ee07cc18cc07700f2149a0f9c20f15062a2c11a8a770a26063454681f314e604d418c80eb14f6032c10a82bd150e0204542839507720b4c544831f19661dd218cca8b046a29dc2da829903b229ea14cc18d0d7e2a32131c03700a908d60c68a8d151607cc5398135043e41cc6e78755229a29e453a826301020eb454382990b6a16fc11a429983e629cc0c68a8d075a2a1c1dc8a890da636840fd8feb14f5098e54580a32239083e545818d151a426453d843504c62a2c0c68a8d213229ec10780770eaa3d92131ca8b031a2a3484c8a7b0a4a3d92107c18d151a426453d83b7151604d4103c081043e3d920c6ca8b031a143c68a418d831a2a1c19c8a8307460cf454082cb063e1bbc329820714ee083c0528135196229ec6128a6f04c629fc10986930101083e0528a8b026a38c40ec8a7914f634a41078298840f0c8c19c8a8307460634543833d15020b2c18f86f1014a07cc53981351b9e29e41038531229a1a0c3a3831914f514c65458ea11d36447a21ac1df14e90c8e19c8a8307460634543833d15020b2c18f8d310ade07cc5398007026a14b419180350332006c27485290b5618645378d652106343c0a88a7b14f229fc3a39134864715bc19c83230a590e7e1008d3286472a2c0c68a87014a04d488f83199b6e084414cc3d10465063619c8a8315160a6453d85b90da607cc539833f1502085c88a8d3115121c040c6906f15090af61d98fae842f0e54700420b83e629cc1ca83b91512130c88c8a8a839f0ed45459153026a06e46db41bf8222449a0dccea1014e29cc0558a87000329f412f827504e229bc0008a7e824b138428440f5811a29cc07a813914f903d63698a87026a02346518a7281cb05546a440cb8156355a005c1350e9208546e440099a1a195a003c017073e2a0c0df8a710192032c003839107460e841cd8395151a2a245428a8708d20d941ae85530bda18f41ea84b8800f082c5448007057a002c0df8a71073e2a0c0928a6f001202bc00780e514f6375454380f514e6054425289ef0146015408586ea81eb001c1058a8901ca29ec7f58c7081cb0394075ccb114ed001e00580e514ee0e7c541812514de002407a80eb151a145400381cf14fd03d603f800b01ca29dc1058a89073e2a0c0928a6f015e01ac3698747150e29ec37c8215041e03d45468a790d2a145470140eb8016039453b812514de0024057822114fe05746d9400b81ca29dc1058a89073e2a0c09a841b00161b4c3a382bd150e29ec03f84cd0df2085410784b5151a29e428a8e310a62085a005c39f15060494537841b01ca29dc1058a89037e29c4057800b02a205740758a7314fe07cc267868113de10d45468a850a2a0b4c0dc8675150e075c3a68a7b0dda31c46688cd51b9a29f20dcc4cf00ee3ab2005c0e514ee06e453f800b039f084c74e400b8016097c0dc8a0b14fd002e1cf8a8301ca29dc89e800a83730e7c541812514de039453b8009015e098c6998d891a4e34c4005831901ca29dc1cf8a83015e06e432780491b39002e0048d330d6234c40728a77073e002c54140e581ca073c004821114f61d1c0928a6f043a29fc0ae914f1afd073e072821114f6087453f81cf19c5085e0df8a71073e2a0c22d84691b4a2a120e7c0e5042e29e4004821114f61d1c0928a6f043a29fc0ae86830df6087c546807f04162a240df8a71073e2a0c0e7841b099e10d465e8a8508b636920e7c0e5042229ec3a3812514de087453f815d001202bc00a81ce81cb03941cf8a83024a29bc05780151b72143419086ed19a2071c12f8e2f0cf10396191820b151206fc538839f150604945378009002a106c2a680e50e422a3433e89ef022229cc2678435150a161c3bd4721837e29c406580c9002a452233ec39f15062a2c513829914f515360928a6f04162a2415e8009015e005433e815d14fe00542a64681877218fc6bb443587624362191c20b15120af40928a6f001202bc00a8135150e19d41d58a730102054405289ef022219f215ec13501061b4c04083ab150d082e00a820b14ee0af410e8da3041629dc15e821d024a29bc0af839f1506107c00480af1a8e005419142bd841629dc00a8a7f057a10d43a38a7b04220c8e19185878a1a072221aca7f073e2a0c057812514de0af40af841f0012351a15ec20b14ee161c53d874704be0494537815f073e120c0df8a71019600540e581c71cc635fa105c12514de082c13182bd14fd082e6588a7b073e2a0c1058a8d0a2a1a040928a6f02be107c00480af0646351a15ec2bd14e632c453d839f1506082c54685150d02120c0928a6f001202bc09a825f14fa0aec789843501061b4c0468081150e27bc349c3d11d2110d60af841f1f3a1baa15eccb114f60e7c541820b151a1454340812514de04d421a82bd06451a061cf8a83024a29bc057820f042629e453f82630d2636aa21ac39f150632c453d812514de057c20f8009015e04d456b86ea841732c453d812514de057c1cf8a83083e00240578135042a082c6a382bd84be)) (q (ReplayFast.packedGroup 6 0x35ea695c5451115349e1d9835c9a4b0ae41098eea97a308ac44a42c3858635b46b142778bd2179c07e80cc843b09dc10e8bd09a4711fc43f4d1585424222104c4a718ba184c322851b04112b4656890391611343e2f481f28ff31fd42b287f899f30d041c74aa187b6174228dc61b07ee129c6f78c5d0c8a2a8415782b108da0ecc16a82e51c56154c0a28b1d002a146c27890e10b59147e28f8288841305b43904205841208145ea47a58f4a21f260dce2b08d92aa67e5818a95430fdc2538c5d0c26191477489f582da09ba218c2a508610dce2c58dee86db17942f5902a8007159c001837306da27d455481d3154112be2578c1a99c703148aa4c078bf617d449149b9936226e2541c14f180d29ee2b68a82815302a453d469f829e1a7a659c1752265183e2ff8f2486a70d4c86f460d8c1e1832658cf990d99328e0eb8d20990b0e6c642433786d20cda641c39514c91bee13e86fa8a63185c298420b82ca082a5efc4e717bd30fe0428c3e9903185c83249a58c3e2692639c613219d31be2f98ee0986b09247e74c258aca3e1a60fc56d1869305e2f7862e8e6f159439b49a58bea2692030c0611d81305604d86e6853311a414c4c09807e33e2603c08703012f760ab909697a7086c2ab81f697a3178c74b4baf82c218cc6fe4ba587a2164c1938f0c97370f54181838696c708740e647a582fa1e925aac2a115152cce3658266965718145df4adb839236447bd4ad789562d52555c60b1d9e390c72b821f1a192a366e1867e950b137c7218529043e2a12545c23b19dd2a262f98aaa8c7317fc1528d7b1c9618e2543cc1f0c412a161dc85ae950712045994a818bde3ada53fc6db1da929f626c8f9094f70eb40754a7987e23c2c6ee4a77a1d629323c2c7850201012e025847094eb166c2c14a7387be1162538c3030a0529be1ab8e8907fe038402080391c3d29ae2b0855b043616c2534d0cb0ba107ce1438289043a07ca533cb6d161e044451b4a5f97aa0a5c5f04a5d845630a251fc2411f0528f62538a3587ee2b22518c73b1f2128be1ca83c48dcb00a417786e500b5289e09a85e720ed1306152905f154e1e1c3b984c10db63f5250ac0f50a55282e78385c893df05cc25d49c7854a357a48cc42f1fe512961ca84a48ef705440c0469f82261a7a3b6c42f140d091e2f48249048e3dd204fc4e1026a049470f819b0076027a3a6c611094216943204435876210d23a4ca5f06de29723a3ca9116551c96008801501c11c8e03b87248e432d8c32246fb82e2305237cc39d182d1bbe12086eb95863d0a032c03900c91b4e6ec862a8d630ffc1fe8ca68d2b162c30986428d2726c44e34681803207bc0fa821b1d0119f61ab875e8cf313bc09a46758cea19e450c81d316d519e60ee81d1142919d65ad8a1303ae2d5a339c029010e19cc0a04657802a003c0d9465399b22e3480145ab8b56194c5d28657098628ba32bcbaf03b628c2329ca3503c2075451f84c3147916ae2d58b6917a6130c5e845ab8b56194c0e98b7509863022329ca23098629aa2d5ca69180d163e2c586428ab342848018cad0ab116362c7858c8b0f0bac73e430f861e10622c2c241051e036c12e454d84820a3c56d453189d20cac294452784820a3c48c45238652390a24ac38f071610d616b8364876f241c47583bf11750e7e1d88c6e87230f541c74323963e2b9c18cc10f14a10a660b78f8e84ef178c2f5828684db3f042ae426b8ade412211ac9e920f5083e1f482eb090210220e7c33d19b617420d1c545137d06360ba84ba826b0d5c2b0409f80c601dc04f8cdf03e103ee1c38789071903d62f485e1050903ce1cb81610de503ae1108c728043024c1cf400b812a34ea004c5a90b620ecc2b04007811a40da002c3830dcd000607a807900ee16140058a73000e01c407589ef026a002453f81ff22a229ec54380010009002e07a80a714f6001c0ff8a7f03fa29dc8908d24800f008400380f500f201dc0558a8700161612010c00700423a7453b402181ea03ac4f7802114ea4564005c00b150603ac4f7839707322a245468525039d002e075839507460e845438a8d00162a22010c19901ea01dc07589ef039203cc07a8077026a02ac5cd8a87151a0e542928a82800f083c53b80070013452c07a400781d627bc0d1800914f6001c53f800581d627bc6b28a75004203d407d8a6f014e29cc08880ab150e0574041908314f244d43338004801303ac4f7912f0012001e53f820f14ee097c07d8a6f02ba03d404180eb13de34cc6958007031a03ca003c0fb14de03d407589ef000e04d41358a731a3a44da0dcc199176d063607a80eb13de029c0c641298986125207dc0f501f604a407589ef041e29dc0dc8617085634146b59129041f03ac5ee40fb81d627bc53d912f000e04d407d9117020103ee09480fb14f6002607a807701d600244f74129800e04d409481028417048c08142079a62085a0dfc367069503d607a80eb228903d653d80f5151506360008a7281eb03d4286818c81eb03ac4f78007026a076c0f0818d14ee29d453e8db71aca066413b839104da03d45db8a81064e2a0c28b810b037e2afc53941f39a0a07220c6c0eb13de076c0f08a771b2229d2075c135031a2a340f9823501d629ec10a82990b260202075c235031a2a34545813501d62a1c1d6820681d7) (ReplayFast.packedGroup 6 0x85450a4249849240422ddc2a50b753b3e0e18f3e9d8315ac7c945bb954e1dcc36d8c970b760b02377ca910ddd3ade2a388f2986b30d47ef47818f02219a75acbdf1abb327c85f4d45a1b621e267acf0f1da933a61fc8fa4817b02f40704b47968e357227ac3eb09e90ab6073823b055a33a4677459f855a324c6a2859f19e938f6073904299d31b2467486d10b3f120c844813f1d1516762ce859f010136062ce8e3d075e160a1a3c3471b011d7e2c585c88e7f163c3af86408e5f427432145518e5e1cfc2a84ead81ba43c2187c0cd061e006a750c5ed1f1a10441c34cb780ee32da55cc64702ce2ae26dbc165020d298603c807d030927ce2308db68e931d24530836906ee27ca251c4a30c8933ce15785a695170a840be8cf315153a7604e80669d2f126c564467d893641d47d884708353162c1ab867d1ca206a42f082190b1d3a062c58ddf0c82178c2f0861508de2e548224e038b16126c6f58e031bbe178c30a9045172a41d273ec27320e139ae6f185d51ed1398e53d8eb49cbb11f43114dd98336411261dc5e50bd2090c2c78ce5208913d683684f51cf51d7e3af8219035230ec847475f8ebe37648224e4ba08e38e42e44aaf8b161724823912d0ab62abc2f0858e9c73185471b8aaf0c8138d61f487369c6300547814c3b8bc63f8462f8c3a9c5f168c0f74e1f80721062708c357140211c2704ca9120b2006a701c49b0bce178423685531bd5380613f85ec9bfb060c80d4deb893619022c3c5871db6083a6ecc4ed20b937560e18fa89b9b02ec08149f1a28e040a3a4c74913e1372616582ee94472ec45b48a2303a62dd26e3c0b51b8d0c761ca831c950f14ec5434dc788b605026e1c5eb08312a1e2fb85630ae22a1a6dec0d51ef2085a6dac06b0099366626c8dea9a9f08ac6114d3d8ac615c42e04d239ca2179c5644cc987e20c0420c4c9588aa0a52632cc651e0131be2f485e50bd614bc71a90ec98cb156c2b0821b1b150db610c836c98ab0c347354bbf89ca066428244b1856212c232fc2a1177e197c6a4400798ca31541d0800689fb13f43a1c74310dd001e62a8b8b18c22c840038a5298c70ddc01482cb042e435c178467b8cf6085a62fc46507623f82342c4c30d0929762a38a5c98b70e8c1904c399106366a608c5f10be6260a603c5f9180d2e1e646841893b7276c8094b7f867e00d45c38c1116fe066401a8e9b01ee06cc613ca9b0a0530465c38c111d3606647ec833f006a06cc147900b0a05304619f803516fd2f0e30c8ac297573f64597cfc11c6d2b0e1208d98952717b4548c3ff07fa006a171c2e315851d1e548874715260ddc5974b87806a015403b8755067e2dfe70e8dd0969b09541434b398c8612f2420c83f109e21044218c6e963f2eac3744b0185ae0c0c824835e95fb0e642de83c695cf1054660420388f613742b8871a83d701f41ae4197832e080c0f54ab5956a053c0ab8b00956b2ce457e4a519a46213238ac3b3207d1a2e04b911a8cf719ec03946858726025407287148cff3cf44df43238bee30e218ccc8f192a3b72095c0332165047e4308481109d01661f883ff01c100ae573805905aa2d34059802b04822bfc0958ab5004a0c6406a86850d121a2c34e86710646047c6138b7f21562e1a191cc4902b20a5c71c8c1108b631ac64f84390436309c142807b00fe07e46318e370112186c33f84bd074a317a18cc10b06322e1c0898a5119b6309c6308323057e3122191c6fb03b22fa218cc2d5169a05946648723030a294421c80a71822309c14b83188057016416a8b4d15ce00ac062825d02562ad4191810b163e05c4838876d1c112c7e08582d5169a312414b8c11185e10e410d86470c8610ec5034323823e309c6358b1f182205c414b8c48823f009404483228057016408f810b0055047e080810502e212c46178c4880572b9c02c82d5169a00ac12e812b156a009408f4b1f98d6304414b8bd7189100ae02c82d5169a093c1218bc300562ad469a8a5103ba309c7fa8c11052e31240b88bd680572b9c02c82d5169a2f0c015811f8646021c0428b87023e2942191c0b31b6901661918c2700b234f46f68d3517860774528432380b234f46b7825d15fe179462d8c49185e190c80e864480b334f402c8aff0646309c40c82a118b63122191cae7156a34f402c8aff163e36f440c83230542059c62440599a7a016461380a70462361c1174059956a016469e43238216353c191405981122b9c0128b1f01620164338868901aa042c62983229a7b2b9c58f80b1170e043469e8ab51b8300946acc0871b6934f65c38d3514a202345738a51003e3562095c03b00c6026c5c3809914a20274613812b163e0afc18ccc4903ae1bec5f4412b95ce0264528801f063202c469e807700ea020c04d804d170e198c0a887650d1a03b45a6825f028a00540e382b3025535665288ae7163e0c8c0588d589b7b02c40448dc082572fa40958c489b7307ec6994db7990a36f48254db387b617441c5809d007936ae24082eb1dee161a6d2c5e50bd214aa01ec38b007a0e1a6d1c8f50ada22ea481c90311e936862b6881a9b3b180c4474d89876638ea6bfc615093619126b9c3570b052ff62f88bfc9adb0a8461e8bb88eb317c43ac4d6b82de051a6afc5891e29355e1818b509a9317dc29f86209a8f0a941614d3b83be))) (q (q (ReplayFast.packedGroup 6 0x6bc6ea85031c2e03dc06b8f6493870a3c28285851ba925ee70b8c26927f25ec29f893e92f725ec240853f12b1132e2f784cb1ec6303c4e144cb954e417c3b884cb1ee13c4e6c7807f03923c4a7c9c50b1ef6385a4e1c9c31ed13e1e28589e90676363a7c2c4e5039203d27b2ceb31eca32dc7c2497b8a7e25ea4b7c53f12dd3e167598fb705053e0e03d86bd1f89375677b80f71535165630f804f1cae16548178dd508b1165602784df0b2a387417c8e570c320a3c65380d701ee3acc7db8ac28b2b18642ca81c50a553de61998b7f1c8516ce1818b5107ae43cc76b81b1071e018c6b785b29edf41f41c44f6583922dfc65b813c9def17a477b4f4395362edc2814f099f823c2277bc5e11c953bc665384e3147d3ade2728ee89c970a24725828689773dbc25d4e4b977e3f620c5c07900fa062a6eac4df147d35066738fb88947185415884a29a730fa479648498902212267ecde312dd24fe23e847f127d335e2c58e4a98b301a4056404f8a8a013c58cc53f11dd273600c8013036526b624487288d9b151436649438a7e1ffa33fc67f1359215674583b10ab11b3629f89cc8ab30fc474441a3991a17b207fc47b10a902a603a8f84809f013c228804f1d6e02a407f81a301be036474382410b2231646ea8ee88347090406f80d91d0e18640d140ff815209040278eb701fe1564366865385620abc1e845598c32068c2f3830f8676106207fc0ff0152013c75b8cb1089a110467e40ff8152090402786191d6e1b3407f81a39816068c1f785ec8347113425940ff8482013c05484e709d211342758eb70d9a110407f830e8153090402786190152037c06c8e8702ed03e612b828881533adc4a183d70c32013c1208e2701f2194c2ac8f0107c60cec20c83ef0bce0f7c1dd829f0bde0cd41a085291e7e02a43c1827113fa1f7c4f78d391a82068a4f7c5451e69105620a85ec92873adc71380f91fde1742329c61907e23a2c54b8c0b083205b427383011fae3a920bbc4130bd903e630c804f0482250c60581771d6e03e46ed8301071e00c41a18cd90ca6327c80140f9809e250c2208eb702ee113471385d10c32013c1208c0b1d6e15647808f79044618943b986db01f23da24a1ceb7009e11040bb824112863a2c7f989ef218d250e0278eb71c4e11040bb844d13de139c02784e91ef23adc2f78ef706ca376c31287690ee61b6c4a1822301f22c624a1c5d11d6d12a62c485c882ef3adc7138241009e18641ef83d7128615bc2c48441095205dc605c3f10bd905de7bc817712ab0a9464b44a9809e0cec2f384eb0951250e02786191d62070c19a833b0a52179c254c4e904f73ba420c417792aa09ea07ccd7b1e65013e75b804f089603e4254817502ee1644157859387a217220bbc4a902ea250c2c98176928712a40ba89431e123bda4a1cf05097512a614782410c321b34561828502e605dc2c98f0882ef115425d4119851e12a487840f99d6e013c2258e271ef203e414f811908aa18943b486cf1286335c784856f192e3d940bb81a308fa3aa460580cf05d243c4640cb7f0685250e75b804f1c4e04642e485951e85046675b804f089603e414f8e271ef20f7c1eb83e302323c242b78c970b12250a08cc28f0482186414487831d6103e614782410c322b0c14280f9038a0f4466b8c8116fe04648784cd7a20a3c22640c0f704820d0c0dc811d21e10f461e883e301012ec6818878a89532dfc09e443d8c323f6a0bbc5451309013e75b817719ae187c22c8241087a013c25483290c3214a42139008895312a421e8eb713df14742e444a9887a07140278cd70c323adc1eb83e3010212c42548559176110f60278cd71d6e32044f7818d1de2164421e49ef848227ba778c18d02ea3a66157808093df186436689ef0519320675b83290a5a3a642c88595085e3efc863404f99ae187c02784589287250c13d4c39a006327c82d49db8cae100213dcf011ed1013e75b804f02ef0f4407fc5930b91013e194804f1d6e186413d80ff0a3a070c7138cd70b12276c2ec8f8d02ee30e45d8c5ef17621da45538d2a98730c141c4803106852ec649c8b199e021cb20bbc04f1d6e1864194827b01fe14747138cd70b123cbc21585d90ade0f5c49c817716320a7c78085ef192e30e20bbc04f038a3adc1f180810c320ca413d80ff0a3a335c797842b0bb23b24138817681ff0ca40e28ef10bce03fc040843d87c6172213dc5eb04f610f2027ceb719ae0ca47648e270c32416c640852d1e7e16542f38e8701fe02041f1804f0686010c182835f1e0211b40c4885720be220c5d84cd799ae120c75b8f830b2215bc73c8d2a99af3adc1ef84d51d6e11147c182411f0e165467585930b121644550900919ae3e461fe83ff06be04842384f8f802631627c3ceb71f06164c2ca83df0b22186426a824107be3edc146871d0ba13de62fa8f7899af335c5538c911ec93e0e7828eb69ef317e47b2c54513413d0e14782410c320a14144817105713ba606f8ee89e7b05bc239430f8bce12cc25d817302de0c3c78c4f258912233a789c2b90519335e7808cd69e072a8404e834e99af187c2f787690ed63c0c66b8f0da04e2152781c8430e593bde2c983270a593bae0ba80809d6f151475b40eb830603aa17ac2f5070d3ba606c801a9dc3179c2954edb88f221c250ac6190426) (ReplayFast.packedGroup 6 0x2164195c481108d0a764c38ed719620cac7b1804f053a26be6038f6886570cac2b789548657261c0278e1d0656395a18ccc8f0ee61b6c67a831893530e945d749879962247482f8d2a92df00fc00d49518ade013c64b85450861247679c8828906320c423f8834864f0c9c25a46179066120441845238c2e148a426c04f0a8a24523f9c5f90bf62472283c5ef0e5910f623d847f135d091e2f0824687a321c423d8846879f1204426429d9cae06bc70e804309be185c14e85ed07f62eda195c5cb1aca1724197852c85b735943f981c6853b31bc1958fbc80a702ec891404f809e0f3c02986d9060e185412081af036232342f684e304f5091e2f3849b183637aa0c1d15718f2190208cc2b12225014e1e78615009e09040298ae70232014c1e784a304820a7430a804f03060b6c123850113e22aca123c053079e013c08c818305b60a740d882410c2a140c21e85e707a20a740298247099625447b485f90bee234221ec3d5072200c428343d18482185483a8ff315650b6e0d782410c2a0a3c16d8501176e3f3472542db836226a20c1c053048e013c879843d079e0a744e181190bde261c174818312a21d843b583d1192225ba0c1c615093637ac19d864509aa0abc53085ac80a704641e78615009e1d340298a750b362d446f583031c75014e02783cf0c2a0a7472b8f131ef204642518cf307c2091c118874d01023b5c0d88069015a05e41208b9d0d62254426f805313e2060c14f8f4f05b5060e12086151699014e029818318b12b9e27089e916a217b40d782f906062edc358826d018e0a3456dcce51553412435d89918b420d7208cc04f079e1854120861f053a04644c88aa90bda06c40d7897b018e2ace12a8e4a955306c4280845913530a3c5544991853a187c02781191386116208cc241079e18540278b9d023229d44f48b511b020b8c358830306b904660278241173a264408c89390d62395a295cfb901c104660278241079e2e7430f829d1cae1ac44d4829f036206bc12389911e9e185470e897b05f22b9c06382db02f2116408c852a9353013c12083cf173a395c0d881af0c2a25ec0638b4c93233b5c0274951908625424b1c0c7050d25462a3885e87a3210c7354247853a0f3c30a804f0c3e32c44a88597048226440d781b11e123d0c00b852b135232c430a89510b2e3e2449f864512c6091c0b9808107a2443c86449d5848209541424991879e013c4a8859719620a7430f89c3132226a6329863f0ba231ec26a84589323013c28583cf12a214148798e2b1f2632c42728f0905d209042cb893f19ae0a7430a8645051a07c47078173018602041e890c922763c644c888430a7e25da4c8c99112de24ec7d349919cd6000e001881a848f185428082470bda24fc658864512c6031c0b9810303723f6a4b1c755051925462e48e390b950a76220829c8db30c1c28544cb8a7e132a14ec04f053a264477880fd147e095477b44cb899623ea14ec04f130e0c2c14e80fd0baf2a6c282429d93220a7402789e9088a270c4b890f3087a175c14f8f7105b70b6c60b45d7879e264414e804f13d2261c18582f911c212c630a872f12a2190a14ec991079e013c258893f07a2174456d89a912c6013c1e7893f132212c41e885d115b631cc04089a90146088c12385030686179c7788c81178610cc12c829f019a04fc16086d70db21b443b586250bae0a724d4c93f09620f442e482470c2a14142858f930bce03f4146863f06622c724c8c3cf0c2a013c26f83291a06390c0e18e17147e39524b1c501147d254610f828c887b14fc21e89d50ace259249fc2af0b3238da47cc56b1169141e1a1907d1f120e2403c80628997158c47c443d8ac615ac4b143cf887a11342658ec90a8e013c265843d1cae06c40d7897b079e137c28186191dae090454982e9118e132c4d48991156639ec204848112a10f3e49f86190652141c7498e43079e3d527c1c259170d3dbe30f84589d6f138c75b4f658a063d9462a423380ea08ca7b2c5e10bd2179c0f980bb020601ec0b88f84887b10f42658ec98a8e14fc47d4dd584623ed25e1c2410c362f0c1464c818482186c613c289178703f47784aa99baa140a542cedf1ede0d0a4e0c34300f20cb24c3c50b009d25c62a3853f130e11f44e0443d809e40bc30f804f09962aa42838459009e3c4c26f8619087a3de4282443d809e3c4c18582f911c2132c30c8971087a14ae1478249194d10f630c8e4309be14ac19389e9213610f24b8c619009e137c789830b05f2070c00d80f71f72309c4b88bc302ce0462283c4df0c320ca472181c30a0e385c49f8a851d91141e64085069e2738740274c279cae013a2d7c1c50b5d2aa602784df21d125c665380f7051e035c5618aa90279224653084d4899725c42658f051b5a0f7c2b78d8719d613542418e790a7e22424b8c04f099636b41ef8d87045e33ac1238e1d0c32395c26f830b035e2a4c222897109a924fe2708d028997013c2658595860e40ec80685e709ca09ea265c61f009e165461384cb13d2138451f845884db373c13644cb809e187c2ca8c2708b2013c2ca861b048e3d940d881af12f603f461385b3127e3dc426583bb1e2601f47c14f718a7e42127b2c61f009e16546138459009e16547c98f7b01fa1414285833b0bc2091c789807d1f0d309e14789c30362)) (q (ReplayFast.packedGroup 6 0xa8468a90351bca053c05a81410d46065a714c32b0c2e17ec40e8e631035384640e84791041320624d8e971c223202498ce291ed10c461888569137205f475f88a4925317dc2fd89290bee17ec383893086230c443db42ad855a21aa78bc62d1e2d3ce61118f4c924f0a944934f2d8f722a2c46a492d900a24b4545899e9e47162478ec4e71295289e0f4813f144d3c5e6d08f689e2705f44404f0d87ae2542781c90b1e0617c447a4f03926e283447e872d0f1631f44834ef79cbe3424241856f1a4621242ba83ce993b120c2b78d22887b327421e4dc3808200e41c84d9989023cb24b4c11f12d12bce02083428e9334d419f83908e8f2bcc3a4810f0e8d2cf65788b29021a2e3a563c4e7193e40242ae486790ce20da506c9070ad223d2501cac7141a280a287c7631b32143a599c58920063fd42e549b98ad223a23accce910550c462b487b285ff0c4417f443585ae0dfc21a889106c914462b4882a8a1f1d644eb44e98a22143c5f942e789d20b9c2944681957631d41bb8c68880b1d8c59e8de30e6a1012276c4ed0d0226e2493c2a1124d16c603b80790b61230615290f88c03180431b8b330f1922ae460856d1155269e6e188609317178473e4969931625a469c89a69ddb158410d855a96971a4c25989ed10d622645a588769dc317c42f987d89db714d440a4ecb80ee018a73fc0b90f7113ee2f884fa9cfb3f1c2ad4b799cb2311c4eb496589fe2de417589649cf316843234d7d86b61562674c569104927764ee8eed13a126de6be89b6986f07bc0044af786b62b023cec79908f21e724ecc86f1e8e153a4dcc3550ac126062f885f3130126c67b6846e92b325ac4e889d912b226324d5c2eb131922e65298b8b02222c82459c8b90ad615a445948b991e615b445c469393621a4c4dc848513552b467478c36958f2b440898111158d2bd67658ce900352bce57b8af515e539ae73e80cc941b40e45064e699fe60a0a173c5e305cd315e73485110a26315a734cbe50a1e2fba72ecc6118a20ddc55b4e4b9d1a38e2004c0090ab9086e10d81ee9c7309fc2ae452b808214aa6fec7f30c4537ae00b801301c11d0e3a18e589bb706bc0d88f829b8711e443b4dab8a6a256626c8daa887b10f44a7847712b136066c0883e9b0b206c23d88209923128c30a849b1bd6012c1d9835f0cfa005c0a24c598c2a37aa42ccedb10b13156251874d19e60f2c6fe808090bb18543224833a0fa0e1a05cc0b9103120a641986228a97370c12e44f590ba11f443e40b9817220a2223c0dd18a9110e310876b183d09a636784f4817300ac648841b18b2042c2218447103a208c2fd86210ece1b1c3b48e5d0da20a8468a8ebf029e1b442fd823b1a2a152c13480b907d636126c0c5671e19350631680fe9a073d3c3114c919922115462c4c91992200ac6818d2b903a11f44114d038bf618843b48623103a207c1f4854b8bf617bc2a54cf58eca079a265c4df0995152e676854b20d9338e5ca8646998f0c340d781b1170d32462288c5892f33c0c66342fd85fa25e262ccc590c3e0a54648823114b932464158c598c3e0a540158c91097e0f7c2268dad088a361c35e8feb18b233ac117913b1716020c04e8a5302a22adc0888317862e30fa648c61f052a06245c58c8f904605f43c942ff85fe3ef2640c5e30c8931be6a080e098b32c8422c8a73020e281c0b284d495db2bb475b8e6890cf1e845aa886695fb05f443f4a158422285204bc09715f9197e2fb865e82530e5c0944bb783322eda252c08d09492ebe2b18bae984b05b40a34c2187b60e3a257c613095d30462f78c1084f309e467142fb87e60bea60fc5f10ec1306e1dc9140884b181c2124c17811639fa5e1c0932271002e0aa800a825305540944bb78022442238dc47b0e352ebe29f8f58974b12046124b4d8902307a58ec7a50aca2b9e3d0817d10f121562ac835f00fa2b9442a4939805624e476941a38c22068a55ec2a91899068e74381a2956711dc4384a7589362f2c80d49ef8bde1d8431187330ba617e42fd84f91235270e0158ed292e32d543fa485f8ae6183a2cac3150841132e3088a928057151c4b8859512e2132c015885f1c523b2476b83cf1ed1217e4b884cb0056013c42f8c211071132e01584cb1dae3d3a4b8c02b12e126ee00b835e931f087c5df81c692eb12043cb49718a8a221a42fc02b108a25c44ba8ed70a823512425c85b08fa21ea424c84910b5210642e8481109503fe42180ff10810f3e1e7885e92eb217c23e887e86570cac42c854110bd0cae1e7854106552546180838e8cff263c33f494d92ae26ea49ac2a5126924f629b87e2922f253449e847b12e9243e7b488338baa17ec2fb8917121e3cb449447f38bee1fca1b5c3df0ba23fb4782432587ae11041808ddb06330e3c83e8f52805700ac29f882685ef0c2417b8fbc85b714b4777846d0bc63b8215dc8630902214214ecf23106500ae14e802b205e0aec22689ee85770f5c1808ddb071e34d41a1832519b20fc459880df1f7a018c22f8f1c80570a74027861f06323b5c5d28cb11c3a395c30b884505f206bc1ef8f051b5a0d7c16d8d870ade1af467582bb2276135422a84830eda0a5455e8e7904b600ac4fe836b0fad0c6614e8319109b15144c34319853a0f5c6588d2b0632254478b43198632013c791884c930f) (ReplayFast.packedGroup 6 0x7ba0cbc121028611542238a09105a156c1ab82310e1227243f986210ece1b1c0cb87688e130fc4560813b002a195c53a455b9166156c79b845118221cfc3b088f50d921c244dd88548ab727243f986210ab61da253ac1cb1449156e2f784510e7d111e09084550ab602e47b08aa9088e437453a4aa981723d8479b845114e9027e181809e94eb2f441e6455b84aa27a20a1c14312d607ae0f58a090b160f5c2ad85ce93af162c823855b8b923fac35e80ab051632020f5ca090b161c1c2f090450ab607ac6ef83b120ba12d400c807b03dd050e0a1882c93772ee441d496b88aa04824a9c2a11ac124b64598d850c45050e3f9812102862724228892d10ea1d64311492d99d2384431143cd90c220ec2f990b88433355c05c414384aa0484879845513d202e44d98f61120e114446485f3111e224c2b8853d160504861e6829504ba06b40a181210432195c4e6896b017224b44a98cc908b1254e05c8953136b0fc4560897306bd25ae2c582691e161162134c6571c95086612e82190243126c134865707a60f6c78d8a75024226d21e9c44d1a3109a624d86b108da438470189bb1a323a941e9901a82870a5412e83cd028609a460789c90312195c082845916623c2c53c833f06760cc47468e390c7a001a134c44d04d1050e14a825d0286086662a845882870a5412e83cd0d62126c83a8b99028602e43dc896b20360d044fe4143852a09741e686b120ea126c0d881af04623a6c70481430432168c1f0901b18a63ed210cc2192091264629c89d691772d44015470d917615ac48346a3956621e221ecf37087a3cd21e6c29504ba1a8c386845886b3162c1ac8657139a26441eb85cf1ade31ac1c780431c710d662c581af09c241241e68359190d1c363868aa9181f02e46078e7e98ab06bc0d88adb860e2e1a554caa90b16264478683d71ade173a4c8c707131617846ec470d955226443868a08955340144e64991835a331c4e489e3062226cc4c8470d9d360a5438686571baa00d413f8e8d10191c360d781b1168a2aa45c38ea70e191a8e14a825d0d46005e00c8017139a138c7ba46a38d462822565c9fd0f51282605c882c8d470a5412e844d1412138427781b3008600ec3518c2113151a8e41683910d452826226829504ba315450481b30cae010c01d84010bda0e445654a09852a09742268c5515b50f364c583cd208a282421c4adb968a2d441818adb0e1931560cd81af208a09a6134882c92bb25f4175895c96f3316462a859b192126e64dc88e28e67240c3b089dd0e662de447a41198c2a046255ccdeb0e4a32622cbcdb319960d9478d807f0b2e2ae250cd0dd143134f6676850898bb30444c8ca0d13212d366088a0d14331d84384886110d63aa444049ab982228344d38991912a22244478f950ec122461b28ccb112125ae530896a93131134453496b8e4616b455c49698022018a4b3ce8906be3dcc03e8ae508dd143e2f8850e92a725a445d8b4d119123562c58a190b1d21564d18989041e259a40ac9ab12d51dfe42a8e330ab10d1e3dc8f5f1e8a3c4c1a385f111a91036459895318222224464884f0efe3cc4175840c901b38e44c885608fe30fdc2538c5d1d122b940b68e2b0ead1c863b68720840720543ea880d0fd21fc43fd881107da121410148df9e26235646a88df1a8623aa453c8a71e5a23aa68cce03137629cc80d49bb893629847c8867d08da26ec0904c0f907621ac54588809797133c5e549e3831217c457389e2936b178c83a471b90ee1c6c427434792c226d44cf89cf068e26f21dbcf5f076e303c4754ce3994234643214c9b917623f44648dab11e92c0e1db8df495bf07bc672807b00fe168c59c8648925b24b44de4acb8026178464d85a1225a15740f586468b43004c00885a30b4207bc1ae8560886f0fec21b8d530c890ace0a3816d02de191210ccce308dd07ae6728219056600640f5435986b216842ad4a1995be19024fdc9fb159628640878b02908717bc31186211082210c3b58d8099fb36147694ced85b239ca64dc63d20ba156a386c35d212239e22fbc04f0a0e1da43108e230bf233f22eaca730685102e2f7877f0c461c342ea85f7081532662788ecc9917442c47b498b8b16262c38385cf0bc23fd482243cd8b160f6c1e68c87208a17842c790bb0c81321e21c8ce500f6320625a8dde93171c1c655898a96ab35f47744a4386a613c42ec497784fe25dc2f68019198125de13f801b1c66156c7178560929f05f441149179da6253c64d8916929f25dc23c8481129d24a64948626944f34f464c8a428a33136428c440b90ae102c42d49318bde35a2494ce111ad12376313861f0bde22cc07f8d688eb735fc251849b18b20abc3ad804a8d471a8c412486788c6321c1f5896c84d302e42f78867190224c431689290c4a1da44128569118e237413488a4926302e44338c811c2224a47b448679166243c71489868e7f22cc422872c853b02e414e8a3d10ae24a43ac8f68853b1fcc2f786250ed21d9c363819710ae1d6439641978da202e42f7845b032e1cb428888a11a2a289c6454197817215240cb829c86231fcc39f87f30c4a1d9c36383110fe63da443384771041219e432883516aa1e7a39fc6250ece1b1c43343738b16184c1b9873e8e0f162c39f46a3916638a43838930832f17ec75f823b19da))))) (q (q (q (ReplayFast.packedGroup 6 0x164453985c889f313e4223c04f088d13e67808d41182223744448ccf1d1e13e22d6c09f15fe0c2422c82410c2a17b4123830f000614b48808a730e0e3e2467384350686354481085c88a5b272446e882c861f000c04f861504820c3c68282b30a9e010c6e8430f86120cc419f8003013e09041878f410a5a16442d68305046206cc51245ad813e185412082d921fe1a52187c003013e185418783051bba0c24187845906760cfc04f84a30482185434a85c91b0636cc2c58abf20363e32187c309067e027c30a824105b2116400185ed048e43fc858801109e2262c34a43098832027c30a830f1a0a000c1208309175640240d9854e8b5701d47b3454f813e2bfc1388e36861f0c3c20c44358c2a0a341c6cd8d0c890c3e04f8615061e3334001830903650c3e2268419061e0cfc1808331071a14b4512859104610e3604f84190c2a090416c8189000617b41c68ce7144a088c11886bd1fd626d408184b5051a0a7c2d58881005639da1c6ca250ebe08c2159d0091f8107ae7e080e39fb2190a001c09f048218542f684e5173a2eac0018b2508b1000e04f82410c2a17b42708b9d00063244870875a8007027c12086150bda138c5ce80030a0210640718a731e0a455c7c540e3813e000c12086150bda038c1578501083206c427184e1173a00641c6874900aa0d8c03c8ca70b5a0acc21a804f03d510d62118c131125108e7a78d411da50e3600182551ba9038e30a89d48007027c2518147048218542f684e309c22e7426b80190a160ba419f8435071a165c707844d14e635047828dad061615bc55f8a9b09aa033424180e30006013c44983dd1ebe2184204870b0e0a1d14388854f1326367421140039a82000c44983dd0e35000e0018ed2871b142c19f86948567190c1598e6a8033006404f861519c5006604f873500320fc422c84a318b2126c2ab804a8033027c39a8815193e185456f8011002a00640f6840108222f7c22689d7114e0e3469a80630f1227021c6c38d071e386476f82b11c6d229e4e489e3116621544d9887791be1ee242ac8b319f9205604f86150fe6066c3588ade8fe7179c28247358c2a423c6c585a31c6d07ae0f588fc8e53409448346958462289232ac0d701b6006a308d07d0c21184e2a188148aa3154472c4611a2ae157a0c5c18b197917161158d9b0b8a17cc4f389df06de2502302cccd16210036169800d1909164e4bf897d137a27144cb895d1c6915664c18543131914ce4c889ce89bb23ec39644af807608da193c6111c4a252c321852902ea0c9a188cef920a5027e04f820914120c4404f861311aa1a542c584af042613461eb85ce895f184c383447ba07a00ac223c8950a8622221acc61307ee129c6f78645044216b425783b3216d0c464168311013e02e4273859b1aba14ca188c82d06b222942fd831086b3206485287730db6254a17fc87708f6213a04fc09f105a3ad405c42a18bce1ac4284424f89be0bfc605421987d22e92090c83b0242223c2f984dd20da1b245dc41a98172048443083dd0be60f34447883b047606a40f5c53d112906a60de84dd0caa15c444a41978fe6065c41b823b0c4a1d9c3638267037a22120cbc2a1106d048609089210c0624ca090c6050c0e268a04fca09013e179461d85eb209e092c1278728813f086404f8121019e1cd40f58197105a02e40d488450fe6243c14ec8ab0c4a1da43678b71119e22b42a28a7a832f027c10c87350242033c0cb90dd1699065e04f82190e6a0a740cb409f843207ac39a8121013e111c05c8359114d027e04f882c895b2efc0e5409f8172027c0cb43118c4a1d9c36384d084331cd409080dd114e048410c873503d60c4406f80d90172162c7408b5504fe411425681ed0b2513b606f80d9153640ea188c0dd0622272445382310ab202e41ab88b309d91c364e5908320e638e2276ced3185208ac528431181ba303c5aa81af060e04920f5c73503d60c421e6c0b911250d6606d80d71536096c28243118e6a0484067831106b2272460883cd053a283450c43cd9822215c4598dfd14310d6618887350242033c1ac80d70e1a0f3405c8f6112590f362768ca707991c3618887350242033c42a870d125b286447dc5f310c12156090835901ae036c18880b912ee2cfc3b1c1af12f50d66188873508b10c4639a812101ba0d64188898886b30484183835914111cd609087350ec6113422a849b018234646e180e08ec7115422682310e6a048424d80c104320384392803f0396272a39ac4550242096c10c8121089a1c946f581cb0e521cd42cb873f8b163c1239ac219089a048439281cb0e5237ac4c58a088e5308c44e544d191f62ee445243cd860604921acc25b0249086612b812082872da4586811114650486090814304ba25ac10c8451079a282432b858b06b23a0413484ad006a042409e8cb709a233ac2e743cd835a0f3414e90dd18b90f364e48c11035a22cc42287290ec61cd41e6898d12ca2742394c845116637f22adc7f3125908662ad8729043220b2394c96b024211440cb8895079b08ac38688450799065e76487f3032e21143114197905623e42b5865f1135050e0a181970e5206a45044729941204840a18455032e11447408483105a162c42287f3104633c439447099d3a3a542e7455b905a02e4223c58b09c2412487b84391ef6) (q (ReplayFast.packedGroup 6 0x80c32b81ad0096027c001824104fa176425384351bde0ac4715814521c509f645989c9122e26aa101c12b013e080c00140f984823bc407c8a3e840718541208255184d04ae095869503570cfc1c6412b822e22cc4e480030412012c095885703473b4c416412b888a000a08bc09f00060824120850501f2139470b850a81f3185413b80fd028e0ac414640599416172a025c4410007027c025893f0006016439280f91962072207cc0f900b3000c06f80d9013e090408b8f8f00b2070c00d41178006027c30a804b127e01640e484131a09016604f82410c2a000c06c82571fbd012e001825b009611640d181170356000c025809f09462b9410184a3038a1c946f5861518b241d402c851d0a4a04ac1e58af28407000c04f81170482185402581ab04fa080c47881a31bd633048048f7f053e087213ecdeb09ce29bc76640f988b2027c07c8002843b304410e89a70e5108760158928822f012c22c809f048218540d58117193e42fc001804b1bd6324466085ed173a135c27c420389be14ac2844117813e06ac001804b0e4a18541208117217e11646f58c9119822e7416c411783de339408b41ab813e000c02587251756068e04f80030096116407cc6150482128c6e680f8822f045c146413589c214ac092411780f63732025c09f0006037c06c82410826012c7a081a28097113409a89c90096000c0678047105a189c3c987710cba253c08b404b813e000c20981350482036406f844d139218540d584170bda09fc30a804b020612c41578edf150a0d0c03180791f1106ae459861503561dfc67e8346835718547004135813e090430a800308263adc2f6404b8c2a01ec158872e803327344ed40038006179c101804b08b20fc410e809f026a3b5c22380030bce080c025845907e2087409a8ed7003242f4478823107ea05240c481ab035a278c18489b30c5e2f4435c8b4915c233d45c0421d8b220c9a09ac003009611641f88019040642fc09a830f013d04d6025845918aa06aa025c203013e128c0d581ad0006179c00c821d139a195c13e844d08020f5409a8c591afe126c80d856f0b220a7c0258179068a0a1c027889311122a5444a42879c5a224c3a1888884fb06ac10e8657139a080c0018019013e113420090bf192108761018ed7000606ac101874d21de006410e809f1922113430a83611e9e3c442f384a313e2090412a8503050e0cc419d829f1d2618fc26a817904fa013c08f8bd1058a137436b427d9e9e08c4211811f0b8a225210ec59b2091080e001820308b20fc40d581ad013e315410e827d064a27244f1830913661cca184c8f11da61a8c6fc887284fb06b4780843d04fa013c3dc88f50be2237a13ecf0113c60f4c43b421d813e006400185e70356080c22c83f50c2a09042ae85a30611080e10181ab013e18541208657043a35fc685827c843b06ac10180030cae273422684008407000c0d5809f0c2a179c25189f1035e09542f38241186a08740e441ab8006179c00c809f0c2a090457f87f3040642f40d5845907e210441938591061e0e3475083351e7e09d4223818907c10c3e22383531e6e23d43dc85f1061d0d4e4788cfc8357006400185e7013e080c85e87f315fe185412084a319e61d344f8844d21de0b641f98d7f09360d4c1ff82710102012c2e681ab00c23f921f9c5e7217a43bc16c874907aa1d3467984a3092a1cf422388f114061e7476987b885b3111c64884f911ba222426d88928407000c04f87f30bce006430a824105b211641f983f108220fd4101832513920e342968ee50b2e0f241ec8789002216841588e988b4338dc7e084348b2f0e1c1a18ea117fd14b630a81890aba18442d183431dbe0ac43228d8d07c3280c3c9438d806233e2101c00305b211641fa841107e20fcc04f87f30bce006430a82410a3e3c04101893f12e63e241f0834307760e3402786531e6e23d432285f1158a23aa1c6c09f00061fcc16c845907e200642f383f507e6147c101893f08220f8430a824112e63e240c483d3071a1ee21f0c3410d1e17421c6c6150686280c329838c87a73c0467e42039e02272442a89e31e6e237c10142d98006027c2f380190c2a090425183d3089a0f542d6874905b20f848228aa10b2e2afc80d43e1813e185400185e7094627c457f824107c212c4138869487c3027c00c8615048204d4676801504da1a521e9c09f0c2a000c2f387f304820f8449f910107a63e242268a731b5a08bc05183431bae33b21f0c09f0946000c3f98aff089a14b46488c591afe168c13883e12036354434a451f8aba168440644a1813e18546828fc10a9d0ede2d5822f22190c3e78983b686131d5413ec2551fbd000e04f82410c2a17b4184845909460c3c382824700063414159854f0c82190c5bf84a1145a09f41388fd90a3e0d0a382c30f013e0c2422c84a3048218542f685ad09ce33cc5cf874d0b9b0f541c3839111221cf480d45ad87aa0e1c3a4907d0685000e187830908b2000c04f82410c2a17b426b82470b5a333438284e7173e1d341af845919e6128c7888657036610d40818035053e0f8427c8e270b22133c2e682230e0e013c3dc8747109d1c1e5018e770f711c1604f86150b5a33341848459048217b41238003139a13c44c5852c8b5b0c2422c809f048218542f682470006135c2d684e709f2) (ReplayFast.packedGroup 6 0x3e450480e304fe014413f85550e120112090c2b505d204844d98da3126e2d2a090c1971b4236142a289ee823327242ad8d851e050186001861d00c203f612e80f988a20a5207bc3dd02420f32075c5ed1fce1582071c5ed080238c47198e7c81af035c27785551fea3c9a06bcca11ff63c9a030c0071ef607d200ccc9504b9001e2708d3c8007000c22580191962027c001801900c2035c00386570c2a0904147893f0eaa0a240718285053e29e44e68ad71f12049c075860507ce03dc329834281ef273417480430626360c11180f7009e20b207bce7721ba22244308737112503ae04f8cd70031038e24d8e031922082c78d4007813e000c00c80d70c2a09040308ad71f1243c406e828f02322b940718131023a0a2449f81c903e602041f18dcf0bce41140758ac3025a30446c185c91d3e15bc31f838b068a001c0278533120643744f589d881d72edc1a140e395ae126c701867d025a3c6a030c0030032035c0308455013e1854120828f127e273432b8119076e19042c5860508a21002030c09f0482000c147861521e2067c03040d7813e006406b893f0eaa027c30a8003051e06c4124876281af006404f8003127e04ac04f90f1051e18541208061823a0a2200cc003089603f404f82410c2a051c07c8c9f217e23c406b80031ba2010c01d828f0232195c0a2801901c607145bc806107ce068c42280eb009e156447a86131bc503ae04f82410c2a000c147811901ae006407e814701f2374432b8145193e42fc0e280e316f201842f388f1008600ec06d8c1116fe06b4075856f0a52190471b83350906119437d8389027a05e407b8e070b2503f606b80f9013e051c0e18019048206c426540f78a0e1c9c3b484c90c42174c2fc84fb132903ae47880eb09ba27743a88bd10b8503ae47885070ed218842e985f909f6233a030c5ed1bba11bc78c84ab00c20202071c0dd14f2093c598401981ae096c00c404b90ea297417f401981ae012c5bf8147013e000c12080fd2012114400c804b028e027c120800301ae2dfc07e90090c2a0a3c28e859b08a20f9c2d281c50232140c07182e901ee2b0c09e901f1bda03ac24a88571e9e378c7a78939119103f614786151c6e190437d813d099e062a025c09f0482051c001828f0c2a092402580d701c62734200823120523ed2071c4df01c6140a06bc147013e000c878858501ae03f40d281c30ddd069604f8003051e43c412081a481fb027c001828f0c2a080c1208119028e43c40f581c301ba195416f82e301ae16147438ced05ce169425a8645053e25dc72b80fc8407115400141eb813e0904001828f028e43c40d2c11d1e3d068e76f838e828f051c2258002828f027c07c81471a1606645974147813e000c07c819f051e090408c90f115ca03740a389c91b9e1854098811d158607cc1578fd907ce11540d183510cf23b7c7c4834305d2069486e884b09ea0c8c6a241a591e227242fb850f11e9068e06789c9116621140d189311c462a2446141a3993625620cfd0f101ba18540cf86fb0c863f047188d04833f0a3c1208ac303e638c47ec414781f2027c1208003051e046430a81471a1606bc3aa81b115863f0403f80f70c92329c54d8b3907fa17b20a3c09f000643c42c280d70bad03e6001823101f1045e54d8a9281f3027c30a8241051e0a24093828f1f69038e2808cec80971144001c0e31962000c04f851b0096067c08b800301c603e464f90bf028d045e0cf804b022d067e04f80e30006090483340f981c6000c07c85911f2d03e6001809f0a36000c07180f90916012c08b8147865211ec42b88f10345045e0718117000504d669a8a24822f082465f849f0b360a7c07ec8f1043903e607185230005038e001809f0c2a03e40718117035a06643aa8d0b1f8201ec49f849f0eae129c0a380fd13920a1a07ec2411de228fc07e8da904ed045e04f80e301f2000c30a8117127e07243928d0515fe09c4213885c822f045c07180f90006272409a80cf0e4a3f647e0849f0eae129c42b8759081620b209ac09f01f2000c30a84a115fe09c42138644822f027c07c8117127e04ae7bd81c8822f027c07180f90006185408b872503d5045e6e7809f0c2a12842a78aff0bce0fdc1fc83fb043e09c4761851f0e5d038e07c8003013e18541208e2107de069415980e281f303e412d80f900961c946f58135013e04ac00186150482067c63784f10066010479781170ca641820cfc04b01f2027c00186150482095c14480fd01c201042854135813e335c095c0f904b6027c07c8615025604d40258c6f00661a5209ac12b00060d64095804b000611148798f4f127220b2095c09f01f2000c120812b0882111409a85d914de1fc209ac9c910ae1d640d1412b8006027c30a84410269045e30a87ed086e0a3207cc09f0256045c001804b0c2a090407c8657139a10d414f827d056218141fb8203105a215c0cf8e2c8563335c04f427d813e18541208cbf0b1618142158255051103e6001809f0a36045c00180f9013d067e58e8ed2822f000c04f8209025631cc49f811707ae067c24a8d710ba1067e1eb875e822f012c08b8003041204ac1b98445033d080e02788890a72223a0cfc82d1e0224e2095c12b035a012c04f80030482080c4e4827d088a0a1c2ec8a3d033e290a143c7591356215c769427d8256))) (q (q (ReplayFast.packedGroup 6 0x3b8c458405189e601420cfc5450266001c0d681978ada418c23f882282671514099861f000601444288007035a358c54087690e6213fc12d82e9028e2cc46c240518c3e000c8858d630ed21b4402841338a8a113430f8003024a04ca0c5c7670ee6324c36d86371e720b02003c007002a2092003c0071035051e0928a80828b15bc7934007800e013c0a3818b028a11fc756879f0c3e000c799894f1a8d062e2b6800702ef013c7694147889a0512099c56d02650516003861f000604942b6804f02672a0409982eb10c504f62738fd0800f187c00341338bde110c2e98df0825725d43cc4125903a120440d41218a7229f208fc30d1ec9046610689a8822f02546e540ff829e19ca07ec61f0005036e06d88bc81f315bc82040f783860a32075c5e71a1d038e0b98e8a8013070400440db8ad62422067c1e92091012e2b588b0807b0d5c7288a6b0b620eb401e40159cae142c18182f905d21b6430f8003002a27a407580cf009617d46b187690d9e038c19d8ef505c2363a067c0150db20c0c4f480eb0a0a0be4174861f000626942f386211dea1da436886cf019e03dc07180db1e32177409f900081d7187c00180eb1e9e270a07bcd630ece324c2fa8a81108621044248f2908d9012e30f80030095038e421893b1cf622bc2b388da81b718b4204893a80970aec02540cf85763d8c311407f9ff235c2025cf631da5001e00380db009501464598f010ada226c8548e4903d2400c45a404b8006014402585450882261a025c00300a2012c6b18c2f0ed2397c368848300fe185c5a38d8480ff358c3b38d850b3e2062028c04b00a217d405c85ef15021de42a28c93086218dc2b78f1d1421014605c88b300fe1514028407f985e17d478b88b3017222846b187670d8e1da43688d091cbe0e942da85f50a92392411d90a904ce06dc36240518a7e3c8c477404b817201440258f33087e0aea028c6cd0a8a151c79189d28097322c31185fb115100564f4802a800f20b4003804b002a014406785eb047217942f4807f0006038c07b884d0172000c60385ef0bd230bc69f856f1b4a420c2ae40f78006001c2f4801500a217ac11c85e5009601fc07180b9056a09141218d6315021da43b38773185e185c4c38d410e621b1c36d8af719ba3b5432a81d1103a13fc2038ad281af162478240cf8bd608e42f285e900fe000c06b8a1080ff02e40018c07185e322c0678c6500fe22ca067c0cf1b422c62067c0b90c4234243b4856f0da215740f4829a80a31144025c015000e091412185e90bca000c05c804b022e39f402880f900ff400c8418b8c80a3001c12180b90006005402581171666001c12185e90172000c00a804b022e39f414a82b5048a04140e58c2f20fa2b8c58d8be1188a0144621807f019e2ac4487837d080e20fa067ce9d1a6a291203fcc0719163c5c64b87870a2a266a028cfe5006e03da025c00704a20a5417b854a802b001c12282430172385c0924007905a01440038015000602e406d804b166622cc067404b80a201fc02580d788aa2112025c00300a2036c0258c2f1422035c645404b817222cc4d7804b1a81036e4f480b880ff0144003800f002a000c05c89e91bae046408b80f700aa0f8c05185d080a3001c06c80fc800f20b4028807f000e14340018c07023e036c05c85491cae0484095862d185e185c4c380ff0a8a18846848e5f0ed21dcc24183a50da21b6c70482c1032208ac36290a6825702e40018e5700c222cc4d741218576322c4d7411f81c21c940208119800602e40928b33022f0a5415a88b30462038c82f8c2f1a9e0f3a071cc0705763da2028c07f0006037402880e312161ea4156883a81c7038c00380610171038e003807f00a20fc406e8295046202e456389ca80a3001c0288003105a02e40308c07116636147b4405180fe2cfc028407f800e000c07e8e57105a02e403f8061019f301c4d78c2f108a0aec30b83cf0656397c524822b183a120c51d407f817222cc030c58909ce172c87b8f07095100668248acf03de01fc71d40078032000c30e800700c2038c4168003180e0ad460880cf185e095c5e081170232212432f8616823318bc31186db1a761b3208bc62d053903e60708725006603de0e58295056a30bc8038bc081d7212415d83cf175e2102071c0030c3a001c00c89e91ef6045c00980410542259a030c0df181609fc3bf4019905a097407c8295003211544228061121d035e4aa8aa70ade1dcc67f85ca80c3000c12e80f900320a5422a88451d1e322c45590331b42233a025c04b023e3c0a025c8b31392304460386210ed230bc3968ef7057500664f48a08800f03ac00380610032033c001861d0096035c07180db08b103ae00c8a090006037c30e80ea800f018400c80cf00061874028800701af12cc15a80b91ebe24dc34989ed14310186030801900061874226804b01ae036c07180b901ee2322071c27f01c5035e001861d01c237ac019804119822ae42f680d70c221752025c019019e08c40d4804b01b604cc386404b916608c44e48295081a012c41440eb84fe05da030c01900061874028800706d606a2028c0df1536105428440198006187412e8295003201840958119024203e450480eb04fe01440228e9d1d2a1742095c0030c3a03f40038a0880c3006412e82950006187403081190242) (ReplayFast.packedGroup 6 0x2f6a097ca4703b228e2068c255050500de01b858f0c12000a01bced906be3dcc1d98646806700cc28184e309c23bcc1a1403396a23bba017c095078e0f0c2b58375045232a2013c39b1a65000619f800101260ca4019810b006200bc6348abb006e04bc0528c750d0203440138bcf17f6017419c82750cee31b45948703182e089c51740d18066096401bc33f005e31a40858031157600a40008329006605e459e834104ea31d43408bfb00e607f4336800b18ee0ce448c8c6d0f2a2d4a017c33f0002024c1948033021600c40ef81d9006e03445bf8bf1154a0ce45f98341005e16fc1bb80731aea28ba068cba904ea0c9a01bc00103b2077c19f809304460ca4019810b006204bc052802f0b7e096454f8bc717520ddc19c827517920c945178dcf0e021434103402f979a2dfc5fb402783a20b12000c10b00620d0419f83390002336c5bf8c31155a30ac6198c2d17b6144c33d40018672042c19f803306820ca40188001179e2f3454f8bbb17922f1c5318377064e2b4c73682750ce22ea46988513042d000601983410652000463a8c3114c62bbc0868b2704ea07545fb40018672042c19f803306820ca40188095005e00045318aad185630b401384f706ee0b2c17886e30ce201ca000c10b0652013c19f81ab006e0002017c17918d231b46198abb0d0200bc1658a6315e22cf473682750dca19b45fd80d10c9500de01b83470a160c8a1a3c32900660d4413a81d517e100061948033021600c4000810d151e075413a8aa4865300cc01b8f9c864713dc1bb8960858b07645e74033821600c4558808706820cfc6248c4300520ddc0198ae31cda19c433b8d310dc61c0c19c8c4d188a0b2c1944033868231240188ab1067e310c1bb8033067201546268c4500ee028c1ca82cb184616fc51787011a621b8c18f8e830a1a427c3aa8bc0806f0b1401b80a51892042c018832315622f0419f8c4300e60ddc33886e30672313462282cb1d0500de162810b00622ac41918bc100aa00dc0198c4315c60d0419c8c49189a3114165908686470b140858cdb006a2dfc02a80a50646391c2248453015231246118be1189616fc1a34323989a0b1619182c516fe182c1a983391c850d4e01a8b7f0c160ce429785e71bb90d1e0fe8116858b0a44162432b83be30c2162c45302160b141a3832706560cfc1a884f706463954573435196460434575434782160b14191832b067e39541a0860b0062114c0978a630672113c03b83510a5e139c27581f1064a042c1a3435182161c940e3434795ce13dc0ef8c2a86570c8c286810b06560ce4636432b80622aec1a0833f18ea19ec6344329842e0bc429a8a2e8647114c191432795a604345854325979a2f2454f8b0b178e2ecc60b432382f2042c1488341067e0b141918b3d04b204bc5318bcf00ee30cc0e881cd17f50c8e191810b067214f429c8afd15ce3e2c285432382164212162c449020b041c082807517790ab67bc8e1c850f2df40ec8b6e84db09b40018e4705261e4a136c003089e000c658826d021606ac19f8e5708a6112475a88f10646042c143823102160b142a182ac858b21145738847064a17cc16289e0864b1cb476086c9132a25c44924323908a260457e8f7710fd09b6118810b00060a1c1368a0313f6078c0ef8a13140a04344fc426d8c121db41368eae850f0a1c0c44319833607bc6358eba85c30b8433f89a08627066c0f78c6b21ea3fa2187c48908fa0fa430786350f161e3c367872b1efa2dc2184c377196a085a136c1710e4103e63b487670e32324c07c40099b9e002413642ff87260da43bb42f78d1a194420f83a11f7639ba173c023009a43440468b7285c73eb42258b9885c319fc4db42df82ce05a475742d984561eda162c22b118d0ade3fe82a90f810ac616f818284672f5c1098232853b0a745e78c3303ba296a14ec29d148e07845dd42ad95a20a86115882a853b077c0f18a2a8537171c8574289837a209a143c609179509fe5fc8a5903b631da137c07504dd09f611588d284ef2d8c839869884e30cfc5c341f38bc607ca133cbe507422faa128c04f1a11093e759850281d71784075424992c617b2122c6bd1fd612f2121ced707aa2e6c1818318847318843b7865b144d087e0cc826c82670664099421d8b1a1722104c6191871080e2f8840483eb01ec08141f38bce17ac61a40e39fe6038c0e441eb9cd211ba0e5cbb10c1d07261f889b08387038457f41a38b3a1572099cfc11b22173a04fc0a71d7101462a2861f013e01440e181330bf60722099c0510c3e027c41e40518172014427381331ac61dcc36d81c30346358441c40518c3e027c02881c31ed6072631087730db622a44a988968347187c04f8c2e80a3072c30f809f03863dac310876900a2072428881a30a0d072e30f809f056a072c64a8abc8397187c04f81c31ed618843b38c93107230bc63e88a2839302e401e85e71592120c6178e5e8387151402880b91abe187c04f8f6b0c421d9c36381c3115230bc59588fe8387187c04f8f6b0c4230bc0c541c198da14545fd41a5889a06920dbcedd193a3aaa0d4c4831a4503e685680f91c3506961ab83f108820c0454b907702de12ea0d1c82108ee208a0cfc3571b6504ce6b187690da20adc7ee90a880a3151430f84f3013e001c0d6819f026601448318f331062)) (q (ReplayFast.packedGroup 6 0x20c216842f17ca2c3c0ae90fd0d06043c3788a4515aa412c0ce80bf20ae2f9a074c0e901e70cfc51b40e9864e2fa421680e917c9029e1c98be680bb02640798aa280af0c9c5f4808300ae2f940538aa300ba028c5ec80ff17c60ddc0148bed0b7e28bc37f866f01e503fe19f805c818331c41b540ad8836320a02ec05d014e01e403b805717ca014c5b68c711f69014e5518a37003a0c9c5f48395010605e406080e9015a014c33886a90e02088c61f866300e62f8c07f83c315060d9c1b78b4121262f9a07fc32717d20e5404189e5097e13142d580f306de0dec5f384691682053c37982a3195103ce041805a81d3106c21784a5161d014e5b68053146d015e02b80a99546029e04c806f813a3ed202bc07900ba2fb41988be3085a0c9c5f4808306ee01bc5ec80a701462db451b80f301362fbc02b907d1f122f9c31e906f0b6a32ba04dc39903f9015e5f1832717d20ddc02b8bed00ba020c03a845f0a42026c5f3838907260f0c25f80a90b56391c2cd863f08b6119c01582851682251c845891101fe03a458740f396da1c0437f86670cde0df416a409b871e317a037c22306723ed202ec32717d22fac02e84c301e501765f5806f17ca026c551805d01e72db404bc0a717b20284192405d864e2fa41cb808302aa017408b8d33018228dc0518bd90b7e2fb202ec097064e2fa41cb80f3146e028c5ec81fb17aa0d8438086ff1a621bd4337805d17ce0b4c1b7904b0df20d2420f8b4108b6345c587405d864e2fa403b8557025201740fb8ba682530d9c1bb871505ae2f8a079c155012e15bc1938be9072e020c03c89e501821c0438f83c306ce0dbc1bc837b06ee2f9c5f182d71c761c5422d8205092612442ff8d3e8183011c0bc832717d201d46988667187e042c5338113058a2b5405d8dcd0836186c2158c83063a2f8c1648041082e30240e14097864e2fa41cb808317de025c5ec80a701462db451b80c117ce0b4c1b783c30d0a1c0437f80f30dea0872060cbef012e2f640518a37014e2db41938be900ea03040af87750e021bf433380f3031e30fc2bf81290216299c089841b05b5057e04b8bd9014e2db40aa80a3146e0c9c5f48397010601e42bb857906122f8c07987010e3e0f0c249836708b638ea079c0751a62199c62d84b7187e106c587810b02260b6a060cb6d17de0c9c5f481170b722fb204bc32717d20e5c0418201012e1bf437980f31b26057c5f083231681026e0378be517d60c9c5f4809d01362f645b680c1062e2fbc10085bd022d0c5e5f382d301362db404e8bd9013228dc1938be917d60e5c041856f062e2f8c707836707861a1437f81ff0dea2f8480a8a0116810c5e01182ff06d21c0437f86851f66077437186f503f60bc42a88336818302745ec832717d20e5c1b1809b16da0c9c5f486fd0182002a037cbeb06ba0ccc5f3806f1546030604c809d17b208040fd8bef17aa2f4c522406f97d60c9c5f4839700de19c433b86670e060d845ec80a701462db451b8c3f06fa044c56a406f97d60d741998be705ba01bc51b80a301422f645b6820103f62fbc5ea87150aae0d9c66c805d1cda2e9c56a80c1033625ba037c33317ce01bc041837f17b2029c5b6835915aa044c18b437f85ba08040fd8bef17aa1c541b38dae86b30c9c5f4839701060df4335870306b10df6023807506fe30fa199c32717d20e5c03a837d0e021bfc33386f50cde0ccc5ec809d014e028c5518b6d146e0dbc7368c3f15aa0dfe0858a6708663732199c32717d207fc5f0837f17c6328c1998a3686ff3a1422d8461184a2d021bec32717d2020c1e1836f154602741b18bd886bb0c9c5f48beb072e0d74551809d01362f641b18b6d064e2fa41bac00b0df90d86193836317d10d761938be917d60e5c0418361161e057c379835c86c301e403b836116da028438e8373946e0dae6518bd886c744645f64361864e2fa45f5839700160c9c5f4808306bb1bf41acc3c306ee0cc45f14353867228da1a8c127161d0d1e0aa815302a22fac5f08b0f085e32ca194c0411cb5014e0858a67022610bc0298ad4864f02ac5ec80a5064b348451b432394aa2c3a16dcdcd15a90b567368ad4858b2db451b8a6702261acc56a42bd9af242a2066ca610e463ae46e980cc84eb2bf43d3424f8aba0d7a11ac489098e183a114c4570f6908762be834a83fb16e41e240f783a61462068c255002901f62f585e301ed00de0fe8ed9006e0d8c1ae807900fa087201bc1fd0ba23b6404f8037045212e4235823501a2387426f80431fa235947fb835f07660b6a068c2350452034435e8ed904ea0b54572824e84eb2d447f5835e849f14046358d911db200dc7f5835f16023fe415e8ceb04aa093c4fe8bb503b5034616a8d9101a108d60fe85051c561722114c2350a0a08a4358846e846b3b642f384e11ee611ba0edca4d17c2076c626422988d2317c11a809f03fa00dc2e48d871c56140c16b80431c8a096c653822f201e10ec054409f83fa17442e48d87076638ac28185051c76027c1038229093a29a489d825b04aa2ba45a78b8b0eca294a04fc469013e1352114c1fd0b9238ac01b83b30a06174428282d706be12a422284530086088c6c382070906317c722861d009e089e43586391131081e67584d483fb07f4779837f1ea107f619d8b50825f3f0c09781e303b6) (ReplayFast.packedGroup 6 0x25c3bb401b876a0a640b78be7021212d2005c03521a2199437086630d1a008c5f28151012a014c4f280b517ba3474303802f00161bcc5f5839907262fbc5f386c10e960b745f0826100b6193c0c8801b007e2e9c04b8e8280b70b3c16885de805f00d486886630d1a3474335870300a627940fc8071054e2f8401784c317d60ed47754041817a04b45b6811d161e05440988a3717d2025422580571a5627941ca84a5083e10745f580a9008203245a0810d0ce21a84699810f17b20374551801d00b60dec84a8c191949043e029802103fe2fbc3608be081bb02f409880dc821b28dc01a810c81932fb451b8035053205bc5f380c9021b199c07fcc3f01d32a8c7da80dd9ade2f12064c0530e02009c0fc808107722fbc04d820106ce0dbc5ec8237154502a605e8be9026202a451b40bd97d2014c0c480c9017a02a204bc05306ce025a054cbe300a602a401a8c4e817b0cc45f2833f146e01045b6805701c202f405780bb16822ad458784a50836107c22c8beb1c8e12cc22d8193146e00d40298669187e02a66898aa281431f343ea85370f9d015e02b8be90806014c20b841317c6114422080a106ce02a4064cd2f146d030605f90cd100902fe29b8eda815300d4048802321a2199433586e10e06372417782f317ca0b241668be717da41f404d84f717de2e9c3a585211811028620b8be300ae2fa4201803501522f9416580bf018228dc01180a121a1030622880531a5d02fe20b8be300a6025a054c44f08a2105c5f18403006a014c19c8a3717da024401190d10cca19ac3708703012e00d43ea82f3013600ac29b854117de1f3c2c487d281432b34332409786ee01945514057882e2f8c04b80570682104c2288441089e28dc5f681e1174e028405f8b51015102fe5f3803500561f541b88b43154502a65f68aaf17be2722050c0a901422a5a04bc41700ae00d402983a707ca0d042288441066a113c51b803317da2f940f08ba7017e32ac7798e75012e03042c58c5701fa23f2060c03f0826038c587841f17d60634141861d1bb902fe1a08035082e015c5f68033089e11042288345017e00ac18887fb0faa204423f8003102e1fa422783bb091208d468d856f1d6223f205fc35b000602a601a84b30fbe2faa050cf3d1ff902766df8c3e80af0d9c201841701ba06245f18341146e015c5b640978fca24f43f44057811a008c01a8335009a2f9433286e11b9100d602b8b6d021600d46f38be8806b015c5b6810b00a6061401a810b0062015c5b68165161e00d451b810f1ab62b5201ac03517c60cc4551805716da02740b18b4102d22fac5f280bf012e2c3c20f80a917ce00d45f18a37021e2b5420b816717c2022c0858bed01422f845a0872505020a5c5ea40bf806a2f8c085805304c502a61b789f281432fbc62b85b90231027602b8b6d0216014c0c2409780ae2db408580531be500d601a810b00ae1a1c5b64035806a0dca02ac3770ce236ba01acaa300aa003c01a8ba717da13dc4e5809701330ce45f2409786ee00a402b8b6d062a0b2c63182f118ae1b7c80e865117d6320c20f841b0107082c58740558216015203cc399072e2fbc80e8bea80af042c0298057146e01e4587810d1a5e2b5202ac05300a901e602b8a37021601760298bbd067e2f8c6c68beb06820ce45f48267012a130c02e805f80622a8a02bc11315aa015c03d804700a6096c1178a4480af044c56a810b02f2011c53380570176040c3c280bb008e014c22080e1007e0a2c522405782262b5402382531789014e054805317d6025c5b6832717d2130c1cb808300ae0f0c37f866f00bd015e1938be906ee2f8c02b832717d201e41b3836f1c762f9a02bc05300ae17ac237826f00ad01761bb8f9b00e5014e02b832717d2020c02e80a116da03fc0298be3013228dc06082e70cc61994334869d0cde1aac05f8b4100e6060455184bf013a16ac5ec845b057e05045f080b501d102fe0298be3064e028404c80c1146e0b9c33186dd00ae2fa403a80c902961abc05f410988b63a1204cc05317c60c9c5f4809915460ddc0518bd900ae01740508b6d01fe01cc33686770d3a1c0c3be8bef021209e44fa8429161e371c5a0410981462f640508b6d01e70afc5f0405380a603ca07fc15302a22f84074c279161d01be34f8b4080a7015c02380a116da0cc45f28053013a2f640748b0f02a20c9c5f483950106030407f86671b722f5402e85eb00de2f840108bef06da27d460d40ff808e015c041804d148a007c07f406f808e02845b6833117ca014c04e8bd9064e2fa41ca80c11786198c03740e980ae017403a80c504820422060c0a100ba015c2f485e500ea042c4f88a66814301dc03c80a1018228da05fc45b025101761938be9083602fc5f180e900ba28dc86886630ca2320c08b41299d0a2f9a074c0e900bb017408bc42d17c9017605f8be301322a8c014832717d20ddc20d8c830dd219bc02e40e9885e042c6f08a66817f0c9c5f480bf072a0cc45f2406f946e30fc0378aa2817f106c02b832717d203a4216842f17ca2c3c05f8129146e36ec6688116825302fc5f28057010601dc05180a117b22db40a890fd03f62f540d381ee817f0cfc0858057146e043c56a80bf0651045e5ee89f5168103fe1298ad481d32f8403c807701d22db46388bd903fe028451b841b00ae)))) (q (q (q (ReplayFast.packedGroup 6 0x315c3608be102a62f0c89a8bd51d4605bc0b98b41161e02cc33080ec804300145f3801d17ca0e6c01a805317c600841d58341146e2fb404685171b2e315c33183470de607e4040817300b62c3a010c01d17c600145f38be906d202545f28bed00422d040b78023145e1c0437f8d310dea085c7428c5708b63e02011c0530b7e16e45ec8cc517dd00865f4809500162b5401a8021016600b435a4021800a2f9c1b48053145e1a2c04d8070803b00145f3803506622f8c166833517d202541b48339146e2fb4868801b98fe19ac381854320dd001600d8aa3004a0cd400d8aa300422db40058ad5004a00145f1802d006a00741b38341005e28da00dc06707022fa40108b6d00462fac261839700be2f9404a836707860ce400d8a368047017c5f2802116da019c1c08be9012a002c56a842d00460ce483e8b41146e1a7c22d8cd9010a12fc5ef84b2804710b40b7802280bf00845b6806707022fa40058ad5000a2f8c01a8073168202cc0a7807900be01ac02981f9010205d45f0820d040a2fbc2ab896903e101e61ca8095005a2a32039c0a700bf019c1c08be900422db404a803500bd01ae033838117d200845b68095006a0ec402fcbeb00be0554261818080cb334c3a7405f800a2f8c01a86a90cce434451b80990d4a00d40028be30d52199c8688a371a622fac0108b6d1906025c17b805d80ba2c3a010c00517c600d402980211546017c1d3838109a60cd41f28be5068228dc5f6806500f607e403c8bef18ae441c1d1851700d601ca03cc381074e163477d835e80e728dc6988d33011e2f642578a2880cb017c1d3833517ca00145f1800b15aa00d4029839f20a2374c5f5826716822c3c20f80b300e639ba02fc00517c600d40298be90152017c51b809121a2198c04180af17ca0ebc83e8065161e01e4040839f1d7205340b38beb1682347c5f083970556364a03cc053006a2fa4054805f015e2f941d7907d00ca2c3c0028be3146e4344333807b17d228dc048805301762f840ae8fb500f234a489a8bd4817731ec7da40658246059408380651ba502be01a800517c6017c51b90d10cd61c0c33186510cce024405480211546014c10b80af161e082c09180bb02ca041c0078b410182056c0ac8beb17c20ec41cf82af1aed03061ca80531a6607e404083b317de15dc1008a2f17b20d9c11b40af872a02a40418035000a2f8c02f8a3721a2198c34686670122014c7378beb099e0a641cf8b4103f2055c699408380162b5405780b1010502a60028be3006a02a433190d1146e017e09b805e8153106c0028be30ca21a346418be5085a02a45f5405f80be00860128341004102f6737841f00e71a5c3788a64800b00140398aa28177030c105406780a6019a053c4691ad502161da82dd06ca32b41b3805318f202ec042816f02d205d435386ad16822db45f0866f0e06029c14b8be917aa38641e1839917dd02ee2738081097a068c60285a680df002c56a816502d601bc5b640b59b7e0132056c32f17c900960128073867e0082012cbe917c601cc33886891a6200d46278a3700162b5401280d500162b5405880b3161e2d040938e3f1fe602b45f240a980162b5401a841b086603bc587400580a60012010ca37006a359a00ec03300422f9404680a90cc619a432886ab0039027674a8aa2803b0e9c029833b17c602d41f28bed220e2fbc2e3809d17b234b415f801c816b00d425f84cd030205545f540a9811a002c56a801f006a0132010c00b15aa00d41a08a37003e02346018be5068228dc046800b15aa007c5a0814f07760d1401a81810676013434f8be30cc6199c38b86510d1a00845ee8a65161e05cc13340a780162b541b383811cda2a8a010c0531a5a0e9c0108bd91a52084c52f402180a634b404e8bef00420cd45f24021829e0e8c010409d842a08840798bd8812f107c1a84085806a05cc0b48b0f0ef62db2032ca151f6901568688d9f05fd008e1da907d1b4e11a45ef84bc803b05b45f0400b80a6019451b802315460074042800b006a0cd4198804d17d22f8c333805480e32f645f785b50d7d002e5f280530016019451b803508a61154001807117d2134c19d84cd07be2db45f1826717da023428b850d0182315c5a885a880e3002c0298065146e12fc1ca809117da043438083c7223216d42dc8bd90d7e2fba032c1311a5d010619e8a36807f0d9c1c180a7078500be61f80851881002e020800b00a600bc1c08064805f002c0178033868228da017cbed154600d461f86630ca2011c7da8bc5046200fc020802f17c6002c1eb80330b8e2fbc8838be504d23bba02bc3a707ae171c127404180ae014c02080bb1b8a047403880e080832c3c0208be680e300fc5e24041801600d41a08335146e2f94020809d01d10106005833517ca106c20f804117d5016e5f28035011a05446cb85170cc6315c3798cb305462f82020c00b07560cd45f2839b005e2f8c1a08bed059a014c02086630ca21b74846850d18ae32cc5f0805b16da2f0c5ec845d0b8e15240df83e480b704b46f44041946e00d407f402f8676002a011c0531a25006e04a80350e020dd43338c3f15f22a8c1128ba71ade2f62005cbe9006a02f4225812d026204745b68a37161e01045f2833117c62fb486886630dba008c5f5801b00162d02011c03521a219ac38184c3072e) (ReplayFast.packedGroup 6 0x1e2040cae70a72421203cc79b0f421e6410c879680e7391c00140718ada120460f406f8a16140c2f082550c5501b61568e5680d713ac767405f9cce047a02dce3d0bba3e8202ac30d191a09ea029ca7f0ee500960128e1c8067114422780330f71010e1b380068067114402180330f4d010e021844108a20154027802b00a601443f187c31286400c65881e900b60af4403405b9e96201a02ac44f0006010c22084510c4e1d9c649879b138e1eaa019c451089a1ec42278003006611443dd403388a217d401980550c421d9c649805b00be01ac42f8ed10fa23b5c404406b860e110422887cb0fce3b5c11c87e480bf016c02ec30716a1016e02d85690981016e2fa80550c421d9c64987690e3218c4019844108a21f343f18d0710be3b442b788010ffe160c0d283451dcd015631880330bea1104228802b0a76150402987cd0ffe069427387ef0c4a03e41f687e280a70c1c45d40338bea1104228847f077e00cc0298541135a1f8a029c47f0ad62a02019c3bf08fe1104228830711763814019848916a21f9a021c44d08a21ec200cc21b003100be02f805d07be406c02a8e5709be3874198802f0bc617ac1ff81b90a5d00be017805d00be114c1ef901b00aa387417c84551cae096c6d68cdb0086137c02984731fa20b8c14a8aca80a73b64029405580be017402d84d50932363a029c05500ba016c7b98ef309a900be02a805b00be00bc281824709c6179c70e8ef508da12641ef8d8e805f015400a844d00b600ac30f805d0006096c12a8053005e2e2c22a81cf14a6044c0958a810f55014e02d805500a63d8a033c25503e501967f8850480bf017c02e83df09a9017e2298003088a09146d6405580ba0f6c02a901b20463c6c02d897880ab114c879805d1e36120c1ed805b00be0e2c610834f05ae42d41d88501008601545508d8f04463f4405c822680bf0f6c6b785d080bb134c2e88d8719d5016e2708a711b5a016c2708ff9013e0f7c39f8fbf040d016e270856118d627a202ac49709a9014e15285f50056062c310404d9fee37fa020c08701122e0201fc6030636108201ac3eb01f100ce2b185731cc900be12a8ae8804f15a42da80fd11ee17d458a87730db633dc6bd402586622aaa011c2a504a100860b3907e803b3d6c473401b9f960a32005c287171d001600e8a37001600145f38035066a0cc45f48bed17c602448688369059a006a00ec3390017008c0108be5003a2db40028be700162b5401a802717d2009465c8a37003e024405a4025804e2fa40118be5000a2f9c25f80251a6a2a8c045836f21a900960138be9000a2f9c5f2839b004a28da013c01d16da134c00e8b6d004205940298123030d009600e8b6d000a2f9c0058ad5006a007c0488055009a2f8c335870307860d9c1b78c151545008e20d801d16da008400580530416048c06380c5019900865f2801d16da014c58780230042107c8268bea804300145f38be5161e0084825800b15aa02c40028be705a60e6c01a80530dd21bb437a8cd1069603c47378bdd21a6097c5f58b4117c21b045ca8b2c80472c3c5f2800517ce002c56a8035146e007c01180252095008e0138a3700422c3c5f2841b083e2fac00e8b6d099e05a40058ad5003e00145f38be505a60e6c01a802317d2024402686630cd6194436e8703211a32141a5802f0789008e5f2801d16da00145f380350d22008c22d8385190a2a8c37b8667187d009e0058ad5146e007c0108b0f016200145f38be505a60e6c00e8b6d006a2f8c05e802717d6106c267803317d21a4422d8c850dee34c4371908d05e214e45f64033803a2db40b4800517ce0e6c01a90d10122198c33585170dba1c0c19b8e8520de00be2b8845b1f022fba011c01d16da133c0b48be5000a2f9c02983ab0d223ff41f2845b17da321437b8a4f1a62315c8464021800a2f9c1b3802117d2008c5f183710139009e0168a65004b1bb43788cd10cd636d47f1402380420cec5f4402186ce00145f3801d16da0dbc1b48aa3182a2f8a00ec01d00462fa4261800517ce00d40128be500422f8c02a8352804b00940108be2804b00145f382d3003a008c5f484c3012a0e7401a836900aa0f0c51b8701007e34c418e402180460094551801d17d2130c04a8053067e04343808020804700740aa800517ce002c56a803500462f8c016802f06820cd451b8be5011a01343338026805f00bc019403f803a107c04b805c805f01b40058ad500462f8c016800517ce00741ce8035009a198c19a8be50a2e0bdc587802f007e2fb45ec80cb18ad00fe0028be702d64154037402f80a607fc1008be10f062fba011c023168200bc0b58041000a2f9c00e839d02aa002c56a803500a6007c046804d0cc619a432886dd01ca1aac0fc818101020eb41d48bef17ca0b4c825908d090a15f41a6402f803a002c56a8035161e0d0451b801f011a013433182f70159008e00e800517ce002c56a84610d3e0102010c03f0dcd00765f5801d17ca00145f3800b15aa008c0178021083610bc8258065161d00be0058ad500462f8c016800517ce00745f282d3073600d425f84cd08a611545f4809506d20f0c3808d310dc62fb410b82f10a1a13cc05f90a30141008e0028be7003a2f94169839b00162b5401a805306760cfc5f48a3717da025400f804d021a198c328868d063e)) (q (ReplayFast.packedGroup 6 0xdc14f8ce504d618da02fc483146a208202acd2b09da2b6a029c1b1002901462288d2a808b02b41e1402381161dcc36d8d7b1e1e008a020c3d506aa0bd201cc5e10c2a00f2010c08b0ece324c02782511a023b1c2b78020805b00b425f800300a2022c3b38c93009e20bc6a389c7191e112c40f402d805a1134001805101161dcc36d876719261dac027881d105e351c6a68071054a05e4241881b1ac23c6c4154029809e0a94014402d80a2022c3b986db0ed21dac01c80031a5623b40168bfd004635ec474856f0446134201cc051009e11446478d47000623b2019c8b302ed00b645f8071116100a61618a211cbd00860d48820803730f4677401385122062004c44f001220b402880110006110400483011dae2bb430e81af036201546468b8701f60b9465d401180a620da004c30108820d9c228801b07b20f541eb82310042002459883f1089e0d0401983350006090406f80d9034a038c37581891a26323c4e485a9172e2a740208b8117262c245d1802904fa08041d18e60801341ac00d83d50006110425984510312323c00480131711002612b82550042114400d83d5191e0f5c00184410966062411883c9060210641a083350bce00243c4838100223bb404c89c90185002620c85e705f601147728b8700d627240048b69170207445ba4021860200846ed8aec80431144220805e8037008401683010036113422783f1166211441208aed01be03641188189191e1bac4e48b6917162e040608bac804300b400d80330602337c226844f07e22cc422884411e16000c120825901b2038c37585a9007227346e889c90506018c010803119b60222031c34311723354196403985fa329a016c01b1e1a0c042268b310882000c6aa8ae50391006e016801b06020e1c66c8342805b114401889508037006c180838712a200b420c803900c6036471c4063860210646ad844d08a200c42a9807f04b6323c12b8062805b104c228895106021104016803b170e0664033402d92a2179c03f801b0aba0fd40a4845112a200c400d844d0312323c001844106020e1c1aa80c904ba00cc2018367005a03142928a24805b12cc4108075011a27dc50f8a0f143a285c01682cb01660654670408d83ba27ec59d8b7704e60a5c5be407596b22d845b28b6714262d7c59b8b5b03f60b2c048864c80c72d7450d81dd16f5006e046830108320fd41c3895106aa03242288441003607bc0fa80a68037178c00881a100c601d400d408d86020e1c4a8835508a200c401c8d5b011a113409e8dcf19863ba40cd8c8f0ce902364a8803906020e1c1aa80c908a211042f18c8d034200e40318d5500370234001801a819317ac70f88e0818b0c042208335106502366e6808d0205030e0098ba0818304ec0d5401989c20062032c0150d622c1a02bc9e91e2241242b784e100ca087c001802f006e34ac14f80c100ae0a2c6888fff009e09444d28ab70c4631841bd885081832d442e8833d1f6902be4c780ae817f00045c14019810a00640f68438817b0a942608c970b7616dc73b40bb8ada3bf205acc371d960e42029c25f00a2014c049c00311ed014e12f80b90552014c0498051110a151c44380d71e461e0443c409380a60aa412f80b90bf618846848e5f0ee61b6c1608201074a0aa42a48e1502aa024c6fd8d610b01014e154825f016a014c11180bd0176051468440bd80a6097c0288cf680a714342fd861f017a27240298620817b097c05a82a90bf6196405dcf050ade0aa428685fb0c3e3d741118dad139102d629f8051055217ec05c86211cbe1d9c6498879090e21c40db80438086211a057d083218902b6381868281530bac10140a799ca327c738406f837a09540024025a0d601bc19d8025014e1af42e480031f563fb44f48fd3060600da053c5d1067601ba050c4e90381027e068809d89be140c1988e931dae0be418588e10c32137c0358a931b12395c4bd82491e7e071419d809d00063fbc15c85d1202d027675386ba813708ac48440998c323cfc2d78528812f38b44cf409595ea137c0d9408f80060ad2046c3f50831021e2f986c28083021c0208a9c8117013c3134043808606b44128051009e065a044cc6716422adc6148b8b18a239746308151040234da043c08d0126292a042c55d1a4e1582041cdcf0566157a040cae70a8609d203cc0790a7214f440140798ffe150c4054073854a2682034c94d12ae15b44ad401391ae232c7d188d88007000c229800308ae000c227808300f202040398013191e01a2039c003010601e422780730103000c13b826d0e4a071c5fa85a680d32894034808880f3439c00140138026000c7488233042a1a62039c0130d2901a616f907e802732c4001808300e60a4413b801321f61742009c0730496000c3048449056225cc00982910526430c13b84530312021c04186bd0536361c2e4913b0ade0d0c174806907160d145118ae70f4a020427e406980060a6c03989730d7a361c89d82910526430c13b844f08a606240438083010a01e2009c00300e60a4c01884490026360c78a85991ae1004e3048e0f1d2a01a41a1801303050226044808b16d6077c5ba408b83aa07445c0408996b62d5c0ec8b68810f000c03982930106142c19f82911cae09dc01781890f2602164a78a22810709540394079889208a43d087a30a72) (ReplayFast.packedGroup 6 0x14e486085cb0b922fec055828a809f15bc02785cb044635b2027c04f0aea23ca027c02f0af615d42b78007009e00a43db890111d22b3c27089e9003a3b64653805307f6234a002c11b0009013e027800480bf0934002405d800a04e4014818880b700a402bc039117d01562448926804b00bc0c44007804a001a029c6d3000d01463068006809f18a4003404d8c16001a022c2590009010e318804500960a94021404b84aa0012022c02d1c25010e0218bcd17ee075463a4043805e00b415a8bcd008639041958c748087295c5e681e118e900f601682b48073113c003403784ae0012016d06b000d009e57881e313fd0086246848710c90016016808f000e008401381cd0009009e7058006800b115c0028027006d0086047802f004e008401b80071c1643040024021800e382c0104037989a06d40ea81d903b62f0466d8c22804300d401380030052008c625802f00f63b1401080370066001410882d9184500de3fb880f0912234201ac449000d00ce0de87c91c9a1f1a017c457000d008601380bf0041009e013802da0d2001a015ced71d3643ca014c453000d009e0018c2e804701ec67d40219706293453b81130d662b8a00ec4890552016a00cc5391235005e29e85391255005623a882080270fdc410401188fa072a003c0071059002623f80a8800f000c00880130012001c226808b0ee61b6c3b585ef002a005c15d8760802f0024003844d0022013c0a3401581b60a846bd400780120044045876b000617bc00380151e661d8200ac00700260024008808b0ee61b6c3b4804f0bde00543968051191e2c1200aca511501001e00980030046007400a80110012001c2708a3f134a022c3b38c9301b620ac316802311f237dc0258ed1115900560048015002e004c00480330021005e004802d0055004e0048007004600740098255002a13842818b4500ba005c00c831300ad005601680428027008c1ef8009000e0074099802f139a0044045876719261da4001802d0bde095418c802b0e5a322c009855d010a15bc222845504a218ec0f9829f090607aa009c0f501d605c469240098022022c3b48719009e00740098015033e11140168009005e216441080030c3e36cc1a2886709063c6c0bc888b091a01cc04b40158026000c01685b3111600740098011002a000c2d9808b0ece324c016802700420a7c2a689c700e5009e00980030b6600b443c401580260044001801d005a16cc01488e3005a002400185b31a56022c3b8872b15ce132459a805f1edd004e009801d0006355c01440138046004c00a802d110900566ab801c8027007400180090046004c01a802709c2005402981af060602d2013c011005a21640bb8027110d00d600e823107aa000c008808b0ece324c1208023007a01941ab803919be179c277808307163e7c09a4013803a000c008808b0ece324c011802d002600f403283570bce11b42418ebd110d004e008808b0ece324c41080130aea42b44114013803a00b400984e1110d004e41080091a92007440e8035104500460088023104d00460088015004612b40378013008235243b38c93004600740088015035e000c7b580450b6600da022c22b1149004e0088015035a010429f81e50046004a020c003105d00ae22689868047008c0158011805a0042015c24100460104015801d09ce1864459808b0ed217bc396802d008a302c4c34045805a0f44019404184120072015c02b003a139c30c85ed07ce022c3b48719004600b400480030082162485080d71ae60d14695804c80830024001801d0056139c30c85ed01161d9c6498023005a015402080630ade23dc0228e5280c7139c2ae8d731c62100406380a6808b120c02a83d5097e008c001802d003a139c01586190bda23dc128829f008a2674246882106ae337c2388305152211547f9807c808b09440b0836701161dbc32d804f005a009c46785c30b82123c11681ff008901560118003005a00ac04587671926007427380551ca215bc47b8e531e4a238a02ac0091a56000c00e802b09ce18642f683e701161da438c8023005a208471882e108c60d14776404d90420b84231402b803a139c79d85d91042008c30c85ed07ce00ac02685f5009e3c8c2228d2b1372188a026c01d0006013c011802d137e261423c80d713a6009c769402b803a139c4108003011603e40118029805a222a011c01d002a027c0578e1d00460954118833f1f69008e026801d804602e40458769000600a42f7802b001216cc695872d003a322405e882a8057008c00a81af00a602e40458769005217bc12d802b1e9e1cb456d8d2a805702e4011801504aa0274001802b035e014c04587730db61da401485ef00aa3c247da872d044635ec7b1402b8172008c00a802900062dfc0158e0d051e149c04e89a50172022c3b485ef08a234ac3968f631e9e0a940c5402b8172022c3b786b7004600540d6802b008e079c11181af00a6000c05285d104b6026c1388062805302e40118029005e000c04f809b120a242454388fe80c700ac03140298052008a031cf4f028d00a6222844d0bea00bc0158243024a340a011c003005600b4011888b123a2a04004844d1e69008e001802d0172018c0148f0111e20f6c01188f68053018c016802b1da6222c016898707aa00a2031cd2b0056247476940379fa6))) (q (q (ReplayFast.packedGroup 6 0x3032008c02b001b002c25f806700260004006804f0bfa004400c848907d2183c31a878b0f1a1e3c29c86cf0e261cec3958ea9007e048428c84c9037605ec0bf91028023003401a802d002614e4007889e801b001400680010026002c25f80670022042c00c8341006201740be8043067e0ce400a82eb07820ef42078b911532034c58f8320802b00140008011021600c401a800b003200544564011806a00bc00887ae802b001419f8cf88023001400083410086014c009800b097e019c2ff848907d2183c00886350f161e3417686cf0e263aa405b8dbd0841004e00f8007005e1eca005c0030016012c01a802d002a007401b400d808e0016020802d0052001402b800d00290016028802d000200d40028019113e0036028817d0002014c3c84005806a00a4466801300a201240008053005a00a441a83e90bfe00942f880050002018401a80290552039c76e8fa110fa1e2c3c6802109b61b3c3a0875d084a083c437823d047e0032012c01700a2007e003802d002e00d4014801f00d6015a00fc0070002005c01a80290037006c03689948037001c01a8017000200644674017800e024a002c029000a010400b8001006a234401d887b0033014c187401780a20102002c041009e00bc00280170052008c00f803500be11f40264017800e00bc0028041009e14e401a8029004e1f8c033804d00c90016003802d0082004c01c8017006a00a40028539003201b400d40058026010401c8017005200cc01a802f005a18c4012803d000a36dc503805502262e3c0228ba080ab00b43188af115f6011602a88c0804b004c014802503a6017450180450285009601a8059162604440128b7480b300bc01680051b6e2b640898b74802f001c016801700b2018c2fe804f0ad201d45c287510ea61cc439d80f7188d01d60eb81dd0e710166003802d0c6224ac2188e4c8073010401a8007037a013c76e82a9001e1e3429c86cb119e039c1324033805a4302015c003005e1eea00fc003005e00b40158033001e007a011c003005e1fdc03287fc802700e4011805b002600b402c801d002901660118035006d008e003803500ea233c03a85f3002600e40148067000200d403b817d005a008c02c8061005a01ec03c80bb123d01ee2b282a51b35016601a88d100b2227a03cc91f128a3d5c1118d8280ef01d40148035119901d60098039005200040168023061e208a039c029000201b6003802d00460c3c4714013800e00e4001802900da004c4df802d151624ba036c06d0006002a036c06d006a000c436406d805200e4016800300da01c4107870f0d3620f401c8003005200bc0738883022901c600189131516257a036c02d0002000c78a856f00e21594036806f00b220f2038c5f1005a000c41e80011b06088c0148067217101be00188fe80db000c0308904807300b4003802f0002000c02880350fd600ac1f48807007215bc78a806c8073001c01780510002000c3e48029006a1fac01583e9100e019c02c880f00c2204c2b2803900db36643eb4039800e00e46c18223217101662868539037a29b48398a4080a3001c014802f00ce00d4028804f005a017c032804d004e016400f4065800e00b43fa80590f81017e003802d0fc61efc02cc539001d0146014802f00ce000401a804b00a223443fb804d00a700b401140518002001c016802300c200e4001806700a21f0415b87f9133234fa028c02d00461ebc026c5ff0912004411a860f05d20eec3c683430e261652025c02f00a500e601c8ee0807700e442d40378072214a019c0390fb500ae01c87dc804f00e43ec401f80721ef200dc0391229005601c889c8027000c0324007800e0002007c04f037a0aa476e86010f1a176c518400b8072218a000c001000600b4017803d176a002c0098231025d002e118802f001601440168003007a00045da908100260a7402f8d950332041c080800f0129004e017800b005a00d4082400b80060004017802d00162ed415a823100262dfc16c87b70f5a1eec619854305823d5c2b987b30db60162009c00b0462000c01682b5005e00045da829d002600ec0168d0d00ee3bfc0158dd0802700b4001802f00022ed415a823100ba009c16c8b17148e2df455680b1003e3562005c231006e01740178001005a000c5da82b5025e002c01880130052005400d8af116522aec0588dc0803700bc02e808100150056026806c8027000c01682b5005e00045da80130066203c40587c504563c847ab8c330cc220242b780cf00f1004e001802d056a00bc0008bb505b22f6a000c05d002608ac1188003009600b415a8c2f16fa000414e40138542000c44b802d10720aa408582b5047635b43308d7b1eae393c00d888d03d21b5c36a856f090621a402e80290a621b44649887f04ea345480c8b7d027e004c00a8db1218a352a035c039122a00744b64065806a268202cc03913d243cc7a788c5010e22da013c29d008a009c56e405380721e62011c56f1e0a15bc02780530c6200d42e590c10b92016446883410426008c49a806480cf00e46954065809e09fc24488e480a715bc2e48059066a3d22027c04f0ade00d403285c90b963c14055805280cb0cd42e4404f8aea013c031c02d1149014e2b785cb0c6201641458211004602843198c00809f15d4415804f055215bc12f850d037a) (ReplayFast.packedGroup 3 0x19c2ff83e91b32243469f4003800a00a400188ed00020014014800b00ae00d40048007003500260028009005200b429c800f1069002e0028022801300a443d8005800200140068016800b001401a8003001a002c25f8067005a004c4918d39122500160028003001a002c2f984bf00ce097c008805d00c200bc19f8013002a05f47b1801905d600245c981df058d006601a8003001a12fc0388948802b004c01a8003001a002c25f80670fd6204c3eb83e90aca3caa008c011001a01ba008c00d0006004401a886c802300040038003001a222c009800b001a00b425f84d90a72161c0388010802700146c18f150146)) (q (ReplayFast.packedGroup 1 0x43fa80731329000600380050082000c02d85f3000201840148067006a00b4009805300d21de464987e1000e0014001800100c200a4034805b0be6) (ReplayFast.packedGroup 0 0x2800700b600bc01a80290082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27018 : (runProg 6 (evenMask 217) (s27018,get4 s27018 0) p27018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h94 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4053 u14 14) u22 22) u78 78) u86 86)
  have u67 := (R (R (R (R Z4054 u14 14) u22 22) u78 78) u86 86)
  have u5 := (R (R (R (R Z4055 u14 14) u22 22) u78 78) u86 86)
  have u69 := (R (R (R (R Z4056 u14 14) u22 22) u78 78) u86 86)
  have u29 := (R (R (R (R (R Z4923 u14 14) u22 22) u78 78) u86 86) u93 93)
  have u32 := (R (R (R (R (R Z4924 u14 14) u22 22) u78 78) u86 86) u96 96)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s27018 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4890,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1139 7),Z6742,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z7615,Z2131,Z2131⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5040 u14 14) u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1387,Z6893,Z1387,Z1387⟩,⟨(R u62 Z2365 62),Z7831,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3388⟩,⟨⟨(R Z540 u67 67),(R (R Z5307 u22 22) u86 86),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u100 Z1749 100),Z7189,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2596,Z3691⟩,⟨⟨(R Z780 u14 14),Z5776,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1954,(R Z7442 u116 116),Z1954,Z1954⟩,Z2848,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4929 u14 14) u22 22) u78 78) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1175 71),Z6787,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z7677,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5216 u22 22) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z6954,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,Z2435,Z3445⟩,⟨⟨Z578,Z5479,Z578,Z578⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z7255 u28 28) u116 116),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2656,Z3754⟩,⟨⟨(R u65 Z849 65),Z5806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R Z7486 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2865,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5003 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6816 u116 116),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7722,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5271 u22 22) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z7042,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,Z2458,Z3522⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5715,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7322 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2677,Z3803⟩,⟨⟨Z954,Z5844,Z954,Z954⟩,⟨Z2045,(R Z7522 u28 28),Z2045,Z2045⟩,(R Z2899 u64 64),Z4806⟩⟩,⟨⟨⟨Z286,(R (R Z5019 u14 14) u78 78),Z286,Z286⟩,⟨Z1353,Z6869,Z1353,Z1353⟩,⟨Z2310,(R (R Z7761 u28 28) u116 116),Z2310,Z2310⟩,Z3341⟩,⟨⟨(R Z488 u78 78),(R (R Z5291 u22 22) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1701 65),(R Z7126 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2538 121),Z3633⟩,⟨⟨(R u7 Z725 7),Z5741,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1921 u69 69),Z7404,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R Z2770 u118 118) u125 125),Z3839⟩,⟨⟨(R u20 Z986 20),Z6305,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z2074 100),(R Z7588 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2955 121),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4894,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1146 7),(R Z6754 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u44 44),(R Z7630 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5045 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,Z6898,Z1391,Z1391⟩,Z2407,Z3415⟩,⟨⟨(R Z545 u67 67),(R (R Z5311 u22 22) u86 86),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u100 Z1753 100),(R Z7200 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2611 u118 118) u122 122),Z3710⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5781,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1973 u118 118),(R Z7450 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2852,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4933 u14 14) u22 22) u78 78) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1191 32),(R Z6796 u28 28),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2217 108),(R (R Z7695 u28 28) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z369 71),(R (R Z5221 u22 22) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1560 32),Z6966,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2440,Z3471⟩,⟨⟨(R u108 Z582 108),Z5494,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u100 Z1799 100),(R Z7263 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2660 u116 116),Z3760⟩,⟨⟨(R u65 Z856 65),Z5815,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z7492,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2872,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z5007 u14 14) u78 78),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u121 Z1277 121),Z6833,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7736 u28 28),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z5275 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z7062,Z1659,Z1659⟩,(R (R Z2477 u44 44) u64 64),Z3574⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z5724,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨(R Z1893 u5 5),(R Z7351 u116 116),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2719,Z3822⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5854,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 Z2057 100),Z7532,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4812⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R (R Z5026 u14 14) u78 78),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R Z1364 u28 28),(R Z6876 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z7774 u116 116),Z2336,Z2336⟩,Z3355⟩,⟨⟨Z509,(R (R Z5295 u22 22) u86 86),Z509,Z509⟩,⟨Z1712,(R (R Z7135 u28 28) u116 116),Z1712,Z1712⟩,(R u121 Z2547 121),Z3644⟩,⟨⟨(R u71 Z740 71),Z5748,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1925,(R Z7409 u116 116),Z1925,Z1925⟩,(R u62 Z2783 62),Z3859⟩,⟨⟨Z1023,(R Z6545 u28 28),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z7592 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4899,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),Z6773,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2164 108),(R Z7647 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z5050 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),Z6909,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2423,Z3425⟩,⟨⟨Z551,Z5462,Z551,Z551⟩,⟨Z1758,Z7221,Z1758,Z1758⟩,Z2620,Z3716⟩,⟨⟨Z811,Z5793,Z811,Z811⟩,⟨Z1977,Z7461,Z1977,Z1977⟩,Z2856,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4955 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z6803,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2223 108),Z7700,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3211⟩,⟨⟨(R u1 Z389 1),(R (R Z5261 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1598,(R Z6992 u28 28),Z1598,Z1598⟩,Z2446,Z3501⟩,⟨⟨(R u108 Z587 108),Z5500,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7280,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R Z2664 u116 116),Z3776⟩,⟨⟨(R u90 Z910 90),Z5821,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2018 71),(R Z7499 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2876,(R (R Z4777 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5011 u14 14) u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6843 u28 28),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z7746 u28 28) u116 116),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3322⟩,⟨⟨Z444,(R (R Z5280 u22 22) u86 86),Z444,Z444⟩,⟨(R u1 Z1669 1),(R Z7080 u116 116),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2489,Z3591⟩,⟨⟨(R u7 Z710 7),Z5729,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,Z7364,Z1899,Z1899⟩,(R Z2741 u61 61),Z3827⟩,⟨⟨(R u20 Z971 20),Z5860,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z2062 100),(R Z7559 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4855⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5030 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,Z6885,Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u125 125),Z7784,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R Z517 u3 3),(R (R Z5299 u22 22) u86 86),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1735 u36 36),(R Z7143 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2556,Z3651⟩,⟨⟨(R u71 Z748 71),Z5759,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,Z7417,Z1931,Z1931⟩,Z2826,Z3863⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z6723,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u121 Z2115 121),Z7597,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2970 57) 62),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4922 u14 14) u22 22) u78 78) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),Z6782,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7667,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5056 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1464 29),Z6938,(R u29 Z1464 29),(R u29 Z1464 29)⟩,Z2429,Z3437⟩,⟨⟨Z574,Z5474,Z574,Z574⟩,⟨Z1779,Z7242,Z1779,Z1779⟩,Z2635,Z3735⟩,⟨⟨(R u65 Z840 65),Z5801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z7474,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2860,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4963 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,Z6809,Z1235,Z1235⟩,⟨Z2233,Z7712,Z2233,Z2233⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z405 1),(R (R Z5265 u22 22) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1603 u93 93) u96 96),Z7003,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2451,Z3515⟩,⟨⟨(R u108 Z591 108),Z5709,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7294,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u20 Z2670 20),Z3784⟩,⟨⟨(R u20 Z921 20),Z5837,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2023 71),(R Z7512 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2884,(R (R Z4782 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R (R Z5015 u14 14) u78 78),(R (R (R Z268 u5 5) u14 14) u22 22),(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨(R u90 Z1328 90),Z6853,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2291 108),(R Z7754 u28 28),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3333⟩,⟨⟨(R u90 Z476 90),(R (R Z5285 u22 22) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1694 65),(R Z7105 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2509 57),Z3616⟩,⟨⟨(R u7 Z719 7),Z5733,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1909,Z7399,Z1909,Z1909⟩,Z2764,Z3832⟩,⟨⟨(R u20 Z977 20),Z5866,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z2069 100),(R Z7578 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2945 57),Z4862⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5036 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,Z6889,Z1379,Z1379⟩,⟨(R u62 Z2354 62),(R Z7806 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3382⟩,⟨⟨Z525,(R (R Z5303 u22 22) u86 86),Z525,Z525⟩,⟨(R u100 Z1741 100),(R Z7161 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2581,Z3666⟩,⟨⟨Z758,Z5766,Z758,Z758⟩,⟨Z1939,Z7428,Z1939,Z1939⟩,Z2834,Z3873⟩,⟨⟨Z1129,Z6734,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z7602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57),Z4885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4891,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),(R Z6746 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z7618,Z2136,Z2136⟩,(R u57 Z3032 57)⟩,⟨⟨Z334,(R (R Z5041 u14 14) u78 78),Z334,Z334⟩,⟨Z1388,Z6894,Z1388,Z1388⟩,⟨Z2401,Z7834,Z2401,Z2401⟩,Z3390⟩,⟨⟨(R Z541 u67 67),(R (R Z5308 u22 22) u86 86),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u100 Z1750 100),Z7191,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3696⟩,⟨⟨Z802,Z5777,Z802,Z802⟩,⟨Z1957,(R Z7444 u28 28),Z1957,Z1957⟩,Z2849,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4930 u14 14) u22 22) u78 78) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z6791 u116 116),Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R Z7688 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z5217 u22 22) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z6961 u28 28),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,Z2437,Z3446⟩,⟨⟨(R u108 Z579 108),Z5480,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1791 u3 3),Z7257,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2657,Z3756⟩,⟨⟨(R u65 Z851 65),Z5809,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z7488 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2866,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5004 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6823,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2272 108),(R Z7733 u28 28),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z5272 u22 22) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z7043 u28 28),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2463,Z3524⟩,⟨⟨Z638,Z5716,Z638,Z638⟩,⟨(R (R u100 Z1867 100) u116 116),Z7326,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u20 Z2679 20),Z3805⟩,⟨⟨Z958,Z5846,Z958,Z958⟩,⟨(R Z2052 u36 36),(R Z7526 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2900 u64 64),Z4807⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R (R Z5020 u14 14) u78 78),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨Z1358,Z6871,Z1358,Z1358⟩,⟨(R Z2316 u61 61),(R Z7762 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3351⟩,⟨⟨Z493,(R (R Z5292 u22 22) u86 86),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z7128 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3635⟩,⟨⟨(R u71 Z733 71),Z5743,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1922 u69 69),Z7405,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u62 Z2774 62),Z3840⟩,⟨⟨(R u20 Z989 20),(R Z6341 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z2075 100),(R Z7589 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2956 121),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4895,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),Z6758,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u44 44),Z7631,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5046 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R Z6899 u116 116),Z1392,Z1392⟩,Z2412,Z3417⟩,⟨⟨Z546,(R (R Z5312 u22 22) u86 86),Z546,Z546⟩,⟨(R u100 Z1754 100),Z7206,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3712⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5784,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7451 u28 28) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2853,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4934 u14 14) u22 22) u78 78) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z6797,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R u108 Z2219 108),Z7697,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),(R (R Z5258 u22 22) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1564 29),Z6976,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2441,Z3472⟩,⟨⟨Z583,Z5496,Z583,Z583⟩,⟨Z1805,Z7266,Z1805,Z1805⟩,(R Z2661 u116 116),Z3762⟩,⟨⟨Z859,Z5816,Z859,Z859⟩,⟨(R u71 Z2012 71),Z7495,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2873,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5008 u14 14) u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6837 u116 116),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7738 u28 28),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3317⟩,⟨⟨(R u65 Z431 65),(R (R Z5277 u22 22) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z7071,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2480 u44 44) u64 64),Z3575⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5725,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1894 u5 5),(R Z7356 u28 28),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2726,Z3823⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5855,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2058,Z7533,Z2058,Z2058⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4850⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5027 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1366 u28 28),(R Z6881 u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2339,Z7776,Z2339,Z2339⟩,Z3359⟩,⟨⟨Z512,(R (R Z5296 u22 22) u86 86),Z512,Z512⟩,⟨Z1729,Z7137,Z1729,Z1729⟩,(R u121 Z2548 121),Z3645⟩,⟨⟨(R u71 Z742 71),Z5750,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1926,Z7412,Z1926,Z1926⟩,(R u62 Z2786 62),Z3860⟩,⟨⟨(R (R Z1046 u5 5) u22 22),Z6577,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨(R u57 Z2089 57),(R Z7594 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121),Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4900,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),Z6779,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2166 108),(R (R Z7650 u28 28) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5052 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1436 90),Z6911,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2425,Z3427⟩,⟨⟨Z557,Z5463,Z557,Z557⟩,⟨Z1763,(R Z7225 u116 116),Z1763,Z1763⟩,Z2623,Z3719⟩,⟨⟨(R u1 Z814 1),Z5794,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),(R Z7466 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2857,(R (R (R (R Z4734 u14 14) u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4956 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z6804 u116 116),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u108 Z2224 108),(R Z7703 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3231⟩,⟨⟨(R u1 Z392 1),(R (R Z5262 u22 22) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6995 u28 28),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2448,Z3503⟩,⟨⟨(R u108 Z588 108),Z5501,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u100 Z1848 100),(R Z7281 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2665,Z3778⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5822,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2019 71),Z7501,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2877,(R (R Z4778 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5012 u14 14) u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 Z1322 90),(R (R Z6846 u28 28) u116 116),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7748 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3326⟩,⟨⟨Z455,(R (R Z5282 u22 22) u86 86),Z455,Z455⟩,⟨(R u1 Z1672 1),Z7086,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u108 Z2498 108),Z3613⟩,⟨⟨(R u7 Z713 7),Z5730,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R Z7368 u116 116),Z1902,Z1902⟩,Z2757,Z3828⟩,⟨⟨(R u20 Z973 20),Z5861,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2064,(R Z7564 u116 116),Z2064,Z2064⟩,(R u57 Z2939 57),Z4856⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5032 u14 14) u78 78),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1373,Z6886,Z1373,Z1373⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7785 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3376⟩,⟨⟨(R Z518 u3 3),(R (R Z5300 u22 22) u86 86),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1738 u36 36),Z7146,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2560,Z3661⟩,⟨⟨(R u71 Z749 71),Z5761,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1934,Z7418,Z1934,Z1934⟩,Z2827,Z3864⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z6725,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z7598,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62),Z4882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4926 u14 14) u22 22) u78 78) u86 86),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1171 71),(R Z6783 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z7673,Z2189,Z2189⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5211 u22 22) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6940,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2430,Z3439⟩,⟨⟨Z575,Z5475,Z575,Z575⟩,⟨Z1782,(R Z7248 u28 28),Z1782,Z1782⟩,Z2651,Z3738⟩,⟨⟨(R u65 Z843 65),Z5802,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z7476,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2862,(R (R Z4742 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4964 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6812,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2234,Z7718,Z2234,Z2234⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5266 u22 22) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u96 96),(R Z7007 u116 116),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2452,Z3517⟩,⟨⟨(R u108 Z592 108),Z5710,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7296,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2671,Z3787⟩,⟨⟨(R u20 Z924 20),Z5839,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2030,Z7513,Z2030,Z2030⟩,Z2885,(R (R Z4783 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z5016 u14 14) u78 78),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6854 u116 116),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2295,(R Z7756 u28 28),Z2295,Z2295⟩,Z3335⟩,⟨⟨(R u90 Z480 90),(R (R Z5288 u22 22) u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1695 65),Z7112,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2512 57),Z3619⟩,⟨⟨(R u7 Z720 7),Z5734,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1914,Z7400,Z1914,Z1914⟩,(R (R Z2766 u118 118) u125 125),Z3833⟩,⟨⟨(R u20 Z980 20),Z5868,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2070,Z7579,Z2070,Z2070⟩,(R u57 Z2946 57),Z4863⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5037 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,Z6890,Z1381,Z1381⟩,⟨(R u62 Z2356 62),Z7818,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3384⟩,⟨⟨Z529,(R (R Z5304 u22 22) u86 86),Z529,Z529⟩,⟨Z1743,(R Z7170 u116 116),Z1743,Z1743⟩,Z2582,Z3670⟩,⟨⟨(R u32 Z768 32),Z5769,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1940,(R Z7434 u28 28),Z1940,Z1940⟩,Z2836,Z3874⟩,⟨⟨(R u7 Z1132 7),Z6737,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z7603 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3022 57),Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4892,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1143 7),Z6750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z7621 u116 116),Z2145,Z2145⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5042 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z6895,Z1389,Z1389⟩,⟨Z2402,(R Z7852 u116 116),Z2402,Z2402⟩,Z3412⟩,⟨⟨(R Z543 u67 67),(R (R Z5309 u22 22) u86 86),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u100 Z1751 100),(R Z7192 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3707⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5778,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1963,(R Z7447 u28 28),Z1963,Z1963⟩,Z2850,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4931 u14 14) u22 22) u78 78) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 (R u20 Z1187 20) 32),Z6793,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R Z2213 u44 44),(R Z7691 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5219 u22 22) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z6962,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,Z2438,Z3469⟩,⟨⟨Z580,Z5488,Z580,Z580⟩,⟨(R u100 Z1794 100),Z7259,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2658,Z3758⟩,⟨⟨(R u65 Z853 65),Z5810,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z7490,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2868,(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5005 u14 14) u78 78),Z87,Z87⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6829 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7734 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5273 u22 22) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7047,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2469,Z3525⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z5721,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨Z1871,Z7337,Z1871,Z1871⟩,(R u20 Z2681 20),Z3806⟩,⟨⟨Z961,Z5848,Z961,Z961⟩,⟨(R Z2053 u36 36),(R (R Z7529 u28 28) u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z2904 u64 64),Z4808⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5022 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1362 u28 28),(R Z6872 u116 116),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2332,(R (R Z7766 u28 28) u116 116),Z2332,Z2332⟩,Z3352⟩,⟨⟨Z500,(R (R Z5293 u22 22) u86 86),Z500,Z500⟩,⟨(R u65 Z1704 65),(R Z7131 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3641⟩,⟨⟨(R u71 Z736 71),Z5744,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1923 u69 69),Z7406,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u62 Z2777 62),Z3854⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z6409 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2080,(R Z7590 u28 28),Z2080,Z2080⟩,(R u121 Z2957 121),Z4871⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4896,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1149 7),(R Z6762 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z7637,Z2161,Z2161⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5048 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z6900,Z1393,Z1393⟩,Z2413,Z3422⟩,⟨⟨Z547,Z5457,Z547,Z547⟩,⟨Z1755,(R Z7213 u116 116),Z1755,Z1755⟩,Z2613,Z3713⟩,⟨⟨(R Z809 u96 96),Z5786,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7455,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2854,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4935 u14 14) u22 22) u78 78) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1201 20),Z6800,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 Z2220 108),Z7698,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u62 Z3191 62)⟩,⟨⟨Z386,(R (R Z5259 u22 22) u86 86),Z386,Z386⟩,⟨(R u29 Z1566 29),Z6983,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2443,Z3475⟩,⟨⟨(R u108 Z585 108),Z5497,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1817 u67 67),Z7267,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2662 u116 116),Z3763⟩,⟨⟨Z864,Z5817,Z864,Z864⟩,⟨(R u71 Z2013 71),Z7496,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2874,(R (R Z4769 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5009 u14 14) u78 78),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u90 Z1316 90),(R Z6839 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7739 u28 28) u116 116),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3318⟩,⟨⟨Z436,(R (R Z5278 u22 22) u86 86),Z436,Z436⟩,⟨(R u1 Z1666 1),(R Z7072 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u108 Z2485 108),Z3579⟩,⟨⟨Z705,Z5726,Z705,Z705⟩,⟨(R Z1897 u5 5),(R Z7357 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2735,Z3824⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5856,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2059,Z7534,Z2059,Z2059⟩,(R (R Z2927 u116 116) u118 118),Z4853⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5028 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,(R Z6883 u116 116),Z1369,Z1369⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7780 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R Z514 u3 3),(R (R Z5297 u22 22) u86 86),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1732,Z7139,Z1732,Z1732⟩,(R u121 Z2550 121),Z3647⟩,⟨⟨(R u71 Z745 71),Z5755,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1927,(R Z7413 u28 28),Z1927,Z1927⟩,(R u62 Z2789 62),Z3861⟩,⟨⟨Z1062,Z6589,Z1062,Z1062⟩,⟨(R u57 Z2095 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4901,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),Z6780,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z7654,Z2171,Z2171⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5054 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6912,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2426,Z3428⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5467,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1765,Z7232,Z1765,Z1765⟩,Z2632,Z3722⟩,⟨⟨(R u1 Z817 1),Z5796,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),Z7468,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2858,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4959 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6807,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2226,Z7706,Z2226,Z2226⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5263 u22 22) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z6996 u28 28),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2449,Z3505⟩,⟨⟨Z589,Z5502,Z589,Z589⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7282,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2667,Z3780⟩,⟨⟨Z917,Z5826,Z917,Z917⟩,⟨(R u71 Z2021 71),Z7503,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2878,(R (R Z4780 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5013 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6850,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z7752 u28 28) u116 116),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3327⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5283 u22 22) u86 86),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u1 Z1674 1),(R Z7097 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2504 u110 110) u128 128),Z3614⟩,⟨⟨(R u7 Z714 7),Z5731,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1903,(R Z7386 u116 116),Z1903,Z1903⟩,Z2758,Z3829⟩,⟨⟨(R u20 Z974 20),Z5863,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z2067 100),(R Z7568 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2940 57),Z4857⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5033 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,Z6887,Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z7789 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3378⟩,⟨⟨(R Z519 u3 3),(R (R Z5301 u22 22) u86 86),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u100 Z1739 100),Z7147,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2566,Z3663⟩,⟨⟨(R u71 Z751 71),Z5762,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1935,(R Z7421 u116 116),Z1935,Z1935⟩,Z2830,Z3866⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z6726,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z7599,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3019 57),Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4927 u14 14) u22 22) u78 78) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),Z6785,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z7675,Z2204,Z2204⟩,Z3069⟩,⟨⟨(R u71 Z363 71),(R (R Z5212 u22 22) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z6944 u116 116),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,Z2431,Z3441⟩,⟨⟨(R u108 Z576 108),Z5476,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z7251 u28 28),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2652,Z3750⟩,⟨⟨(R u65 Z845 65),Z5804,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z7477 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2863,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4965 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1250 57),Z6813,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,Z7720,Z2241,Z2241⟩,Z3254⟩,⟨⟨(R u65 Z418 65),(R (R Z5267 u22 22) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1605 u93 93),Z7022,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2453,Z3519⟩,⟨⟨Z593,Z5711,Z593,Z593⟩,⟨(R u100 Z1857 100),Z7301,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u20 Z2673 20),Z3789⟩,⟨⟨(R u20 Z926 20),Z5841,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2032,Z7516,Z2032,Z2032⟩,Z2888,Z4803⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z5017 u14 14) u78 78),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6857,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2299,(R (R Z7757 u28 28) u116 116),Z2299,Z2299⟩,Z3337⟩,⟨⟨(R u90 Z482 90),(R (R Z5289 u22 22) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1698 65),Z7119,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2518 57),Z3620⟩,⟨⟨(R u7 Z722 7),Z5736,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1919 u69 69),(R Z7401 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2767 u118 118) u125 125),Z3835⟩,⟨⟨(R u20 Z982 20),Z5869,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2071,Z7582,Z2071,Z2071⟩,(R u57 Z2947 57),Z4867⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5038 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z6891 u28 28),Z1384,Z1384⟩,⟨(R u62 Z2360 62),Z7820,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3385⟩,⟨⟨Z535,(R (R Z5305 u22 22) u86 86),Z535,Z535⟩,⟨Z1744,Z7175,Z1744,Z1744⟩,Z2585,Z3689⟩,⟨⟨(R u32 Z777 32),Z5772,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1942,Z7435,Z1942,Z1942⟩,Z2838,Z3875⟩,⟨⟨(R u7 Z1135 7),(R Z6738 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z7606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3029 57),Z4888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4893,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),Z6753,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2154,(R Z7625 u116 116),Z2154,Z2154⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5044 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,Z6896,Z1390,Z1390⟩,Z2404,Z3413⟩,⟨⟨(R Z544 u67 67),(R (R Z5310 u22 22) u86 86),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u100 Z1752 100),Z7196,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2610 u116 116) u122 122),Z3708⟩,⟨⟨(R Z806 u78 78),Z5780,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7448 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2851,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4932 u14 14) u22 22) u78 78) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1189 20),Z6795,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2216 108),(R Z7692 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5220 u22 22) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1558 32),Z6965,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2439,Z3470⟩,⟨⟨(R u108 Z581 108),Z5493,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u100 Z1797 100),Z7260,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2659,Z3759⟩,⟨⟨(R u65 Z854 65),Z5812,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),(R Z7491 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2869,(R (R Z4748 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5006 u14 14) u78 78),Z141,Z141⟩,⟨(R u121 Z1276 121),Z6830,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2275 108),(R Z7735 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5274 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z7051 u116 116),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,(R (R Z2475 u44 44) u64 64),Z3572⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z5723,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1879,Z7347,Z1879,Z1879⟩,(R u20 Z2684 20),Z3821⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5852,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2055 u36 36),Z7531,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2914,Z4810⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z5023 u14 14) u78 78),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨(R Z1363 u28 28),Z6873,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R (R Z7768 u28 28) u116 116),Z2334,Z2334⟩,Z3353⟩,⟨⟨Z503,(R (R Z5294 u22 22) u86 86),Z503,Z503⟩,⟨Z1706,(R Z7132 u28 28),Z1706,Z1706⟩,(R u121 Z2544 121),Z3642⟩,⟨⟨(R u71 Z739 71),Z5745,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1924,Z7408,Z1924,Z1924⟩,(R u62 Z2780 62),Z3858⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6509,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2083,(R Z7591 u28 28),Z2083,Z2083⟩,(R u121 Z2961 121),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4897,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),Z6764,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u44 44),(R Z7646 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5049 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1423 90),Z6908,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2418,Z3424⟩,⟨⟨Z548,Z5459,Z548,Z548⟩,⟨Z1756,(R Z7217 u28 28),Z1756,Z1756⟩,Z2619,Z3715⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5790,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7459 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2855,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4936 u14 14) u22 22) u78 78) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z6801,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2222 108),Z7699,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z387,(R (R Z5260 u22 22) u86 86),Z387,Z387⟩,⟨Z1597,Z6986,Z1597,Z1597⟩,Z2444,Z3500⟩,⟨⟨Z586,Z5498,Z586,Z586⟩,⟨(R u100 Z1845 100),Z7278,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2663 u116 116),Z3775⟩,⟨⟨(R u90 Z899 90),Z5818,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2016 71),Z7498,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2875,(R (R Z4775 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5010 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z6842 u28 28),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7742 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3319⟩,⟨⟨Z440,(R (R Z5279 u22 22) u86 86),Z440,Z440⟩,⟨(R u1 Z1668 1),Z7076,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u108 Z2487 108),Z3589⟩,⟨⟨(R u7 Z707 7),Z5727,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1898,(R (R Z7360 u28 28) u116 116),Z1898,Z1898⟩,(R Z2740 u61 61),Z3825⟩,⟨⟨(R Z969 u67 67),Z5858,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u100 Z2061 100),(R Z7537 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2928 u118 118) u128 128),Z4854⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5029 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1370,Z6884,Z1370,Z1370⟩,⟨(R (R Z2344 u110 110) u125 125),Z7782,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R Z515 u3 3),(R (R Z5298 u22 22) u86 86),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1734 u36 36),Z7140,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2551 121),Z3649⟩,⟨⟨(R u71 Z746 71),Z5756,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,Z7414,Z1928,Z1928⟩,Z2825,Z3862⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z6713,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨(R u121 Z2112 121),(R Z7596 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2966 57) 62),Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4903,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),Z6781,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2177 108),Z7661,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5055 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1461 29),Z6926,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2428,Z3430⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5468,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1776,Z7239,Z1776,Z1776⟩,Z2633,Z3733⟩,⟨⟨(R u1 Z823 1),Z5800,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R Z7472 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2859,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4960 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z6808 u28 28),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2228,(R Z7710 u116 116),Z2228,Z2228⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R Z5264 u22 22) u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z6999 u28 28) u116 116),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2450,Z3512⟩,⟨⟨(R u108 Z590 108),Z5508,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u100 Z1851 100),Z7293,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2668,Z3782⟩,⟨⟨(R u20 Z919 20),Z5827,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2022 71),Z7506,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2882,(R (R Z4781 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5014 u14 14) u78 78),Z247,Z247⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6851,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7753 u28 28),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3328⟩,⟨⟨(R u90 Z469 90),(R (R Z5284 u22 22) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u65 Z1692 65),Z7101,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2507,Z3615⟩,⟨⟨(R u7 Z716 7),Z5732,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,Z7398,Z1905,Z1905⟩,Z2761,Z3830⟩,⟨⟨(R u20 Z976 20),Z5864,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z2068 100),Z7572,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2941 57),Z4858⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5034 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,Z6888,Z1376,Z1376⟩,⟨(R u62 Z2351 62),(R Z7794 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3380⟩,⟨⟨Z522,(R (R Z5302 u22 22) u86 86),Z522,Z522⟩,⟨(R u100 Z1740 100),Z7158,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2576,Z3665⟩,⟨⟨Z754,Z5763,Z754,Z754⟩,⟨Z1937,Z7423,Z1937,Z1937⟩,Z2832,Z3868⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z6733,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u121 Z2121 121),Z7600,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3020 57),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4928 u14 14) u22 22) u78 78) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1174 71),Z6786,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z7676 u116 116),Z2207,Z2207⟩,Z3071⟩,⟨⟨(R u71 Z364 71),(R (R Z5213 u22 22) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z6950,Z1553,Z1553⟩,Z2433,Z3443⟩,⟨⟨Z577,Z5477,Z577,Z577⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z7252 u28 28),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2655,Z3753⟩,⟨⟨(R u65 Z847 65),Z5805,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z7478,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2864,(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5002 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1251 57),Z6815,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2269 108),(R Z7721 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3257⟩,⟨⟨(R u65 Z421 65),(R (R Z5270 u22 22) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1614 32),(R Z7025 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2454,Z3521⟩,⟨⟨Z599,Z5712,Z599,Z599⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7314,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u20 Z2675 20),Z3801⟩,⟨⟨(R Z943 u3 3),Z5842,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2044,(R Z7520 u116 116),Z2044,Z2044⟩,Z2897,Z4804⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),(R (R Z5018 u14 14) u78 78),(R (R (R Z271 u5 5) u14 14) u22 22),(R (R (R Z271 u5 5) u14 14) u22 22)⟩,⟨Z1341,Z6858,Z1341,Z1341⟩,⟨Z2308,(R Z7760 u28 28),Z2308,Z2308⟩,Z3339⟩,⟨⟨(R u90 Z486 90),(R (R Z5290 u22 22) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1700 65),Z7122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2535 121),Z3632⟩,⟨⟨(R u7 Z723 7),Z5737,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u69 69),Z7403,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2769 u118 118) u125 125),Z3837⟩,⟨⟨(R u20 Z983 20),Z6057,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z2073 100),(R Z7586 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R u57 Z2948 57) u61 61),Z4868⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5039 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,Z6892,Z1386,Z1386⟩,⟨(R u62 Z2362 62),(R Z7830 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3386⟩,⟨⟨Z538,(R (R Z5306 u22 22) u86 86),Z538,Z538⟩,⟨Z1746,Z7182,Z1746,Z1746⟩,Z2586,Z3690⟩,⟨⟨(R u32 Z778 32),Z5773,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1951,Z7438,Z1951,Z1951⟩,Z2843,Z3876⟩,⟨⟨(R u7 Z1137 7),Z6739,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z7612,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3030 57),Z4889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27018 ok27018)
