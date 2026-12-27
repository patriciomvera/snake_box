import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 8117414157133615890572) (lf 1116991671688233012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377247941) (lf 999876089398820876) (lf 125908377247941) (lf 125908377247941)) (lf 108203214755541699262988326)) (node (node (lf 13490004101) (lf 1116978478823964700) (lf 13490004101) (lf 13490004101)) (node (lf 11141415048) (lf 8412679180088710447180) (lf 11141415048) (lf 11141415048)) (node (lf 8634058123378647646346) (lf 8191102050933888303130) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974899)) (node (node (lf 1812111379) (lf 7379400274593406222360) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842879504) (lf 1130484879725854732) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531270608053633044) (lf 108858631045176) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8523735135)) (node (node (lf 31337759301641) (lf 963856088607408156) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 666607515399782408) (lf 102816351084699) (lf 102816351084699)) (lf 9224371956933029675210) (lf 3195179))) (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 10625756950164884619280) (lf 963870382258569270) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768159698950) (lf 6272613642368306118676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500738633)) (node (node (lf 42334217805837) (lf 100064887046198) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 963886876946251860) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758931085) (lf 7305676355290286866468) (lf 13758931085) (lf 13758931085)) (lf 2056371)) (node (node (lf 46731190509573) (lf 7896107267041817853976) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 134700107366420) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 111057654448202) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211529)) (node (node (lf 84122774184073) (lf 9150422824656682041388) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148527) (lf 882780299661443080) (lf 34638576148527) (lf 34638576148527)) (lf 69825364451415) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 9150620990736868098106) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 882786895388934164) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610)) (node (node (lf 253969) (lf 112159515197516) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1026938371241181270) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 855775192826708006) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 99516339626117) (lf 981868288093667352) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 134702925594672) (lf 34638307581975) (lf 34638307581975)) (lf 48934106603545) (lf 3195157)) (node (node (lf 120407060603027) (lf 9150611975841031946284) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 7305577262904345001996) (lf 1597507) (lf 1597507)) (lf 7181475939) (lf 3178821))) (node (node (node (lf 73735) (lf 774702708119928856) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 981894678385999944) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 747680005273993238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503516619794991923246)) (node (node (lf 927837190414745734) (lf 119856096591962) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3154468903) (lf 1053967665586847844) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 8191246174918057443370) (lf 6107619411) (lf 6107619411)) (lf 13872496543862660726840)) (node (node (lf 100615582834835) (lf 8486313007608072929308) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524279136309) (lf 1103490773510832196) (lf 66524279136309) (lf 66524279136309)) (lf 66526426767385) (lf 3293467)) (node (node (lf 88521223397525) (lf 918833286473154612) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 720652912099065868) (lf 55530505183301) (lf 55530505183301)) (lf 1603338648727339044) (lf 3457357)))) (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 9150620987438333214772) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 855760900920426508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805726941383)) (node (node (lf 7379382255801213173892) (lf 1026915282369413164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1360008) (lf 1053954470105055308) (lf 1360008) (lf 1360008)) (node (lf 182524098199620) (lf 84668301377562) (lf 182524098199620) (lf 182524098199620)) (lf 1666396739890462770)) (node (node (lf 12013707411) (lf 7822194189957278826520) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1103489670241091596) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 122052099637304) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1040505)) (node (node (lf 31338296188949) (lf 1053928081825988636) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224218816401005428890) (lf 675614716802023432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9224371956382669815962) (lf 3457325))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 88521156264080) (lf 1053942375477149750) (lf 88521156264080) (lf 88521156264080)) (node (lf 118211393167559) (lf 738671705970737172) (lf 118211393167559) (lf 118211393167559)) (lf 1925227)) (node (node (lf 95117487743109) (lf 102263910301754) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167038635) (lf 1117009263874277460) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 891802890870849572) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450)) (node (node (lf 83418980840614172431630340) (lf 900803496814116888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387139475112869908) (lf 1103489670912180246) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 122609976533143) (lf 3326217)) (node (node (lf 720660063086346376) (lf 9150485875051465343020) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732696719070564040734) (lf 999873890375893000) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 122610245099727) (lf 3277113))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 7896161336625625464904) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 855765298966937620) (lf 57730333745221) (lf 57730333745221)) (lf 15906726117)) (node (node (lf 647199) (lf 116557293027412) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 119855223930970) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 91265371144230) (lf 16040845519) (lf 16040845519)) (lf 16712130775)) (node (node (lf 7822122132367603810436) (lf 1116976278525444120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 16442523696) (lf 100617327796375) (lf 100617327796375)) (lf 66526426882121) (lf 3162391)) (node (node (lf 981870491076804746) (lf 1035922480751755308) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13356277955) (lf 666609717644263436) (lf 13356277955) (lf 13356277955)) (lf 15369789635) (lf 3342661))) (node (node (node (lf 1122439) (lf 1116976279800709144) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 109959619280968) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 8191120063133374562326) (lf 120410416455883) (lf 120410416455883)) (lf 16040943847)) (node (node (lf 3288473613) (lf 136348502524000) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 5906038832) (lf 14698586323) (lf 14698586323)) (lf 2056411)) (node (node (lf 819738705199775878) (lf 819740902544556060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1405189058262908952) (lf 134703731114058) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 52232909840411) (lf 3178785)) (node (node (lf 103914386186389) (lf 8412670159695316156468) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 738667310608580620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307497435301) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 837769592691966006) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 76972793987084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846534)) (node (node (lf 614411) (lf 954862086377865268) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 9150611993433217990732) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980293) (lf 999883785980543002) (lf 13758980293) (lf 13758980293)) (lf 2007251)) (node (node (lf 14161207443) (lf 810731502253277208) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 134700106907668) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653250196) (lf 909831584239665214) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195139)) (node (node (lf 48932092846101) (lf 1053928083168247836) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 6272631650169745866760) (lf 12685107357) (lf 12685107357)) (lf 14832804045) (lf 3244337))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1035927978309894198) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 738671708655091732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1630361895557480490)) (node (node (lf 95118293049477) (lf 954873077803057159) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1117009264277127252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 90165859516452) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 99516339626131) (lf 8412670144302153367576) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574692) (lf 1103489671851704356) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 999917328870719638) (lf 3293453)) (node (node (lf 87971199090824) (lf 954857685445673004) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015911309487) (lf 5903624713299868942348) (lf 105015911309487) (lf 105015911309487)) (lf 14967029966) (lf 3473723))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 9150539933640156676168) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 999880487445659668) (lf 13490512069) (lf 13490512069)) (lf 1941709)) (node (node (lf 1187975) (lf 117656804655190) (lf 1187975) (lf 1187975)) (node (lf 1062952877763674252) (lf 1053967664244621408) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679561) (lf 8191210143922015158310) (lf 1679561) (lf 1679561)) (lf 16577650871)) (node (node (lf 7822230220957885309060) (lf 7895981168451274506268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 16442392632) (lf 135801968320663) (lf 135801968320663)) (lf 66526963769429) (lf 3293463)) (node (node (lf 1286173) (lf 8412535051706494795828) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 675616913140924428) (lf 13624729795) (lf 13624729795)) (lf 15504007331) (lf 3260743))) (node (node (node (lf 1122313) (lf 819740903148535836) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 9150620998433449492552) (lf 15503515811) (lf 15503515811)) (node (lf 129207314784459) (lf 999881586957287446) (lf 129207314784459) (lf 129207314784459)) (lf 16040911023)) (node (node (lf 9731940489) (lf 1117018061242564708) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1103473177297993736) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 6980042800) (lf 14430134467) (lf 14430134467)) (lf 2056381)) (node (node (lf 1253401) (lf 900805695837372444) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629402) (lf 5460866824533992112136) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1558295504352788506) (lf 3227941)) (node (node (lf 121506840682637) (lf 963869282746941492) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 765688906225369100) (lf 117111747289283) (lf 117111747289283)) (lf 9003074083391570215076) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 8412634131997808754742) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 675621313871790100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720617126)) (node (node (lf 1663115) (lf 1116991672963498036) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1053954471447314508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 87967910002720) (lf 121509793849541) (lf 121509793849541)) (lf 2023635)) (node (node (lf 1220629) (lf 819738701508034584) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 1103489670777962516) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 107759119564868) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 48932092846089) (lf 810742499382820908) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 891787497708126216) (lf 12685058221) (lf 12685058221)) (lf 1826911) (lf 3391797))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 9150503897146556252218) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 765693304271880212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411765419)) (node (node (lf 7526974222789667537028) (lf 109960491941960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1026938369496318038) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 765703199876530214) (lf 1695943) (lf 1695943)) (lf 8121147479)) (node (node (lf 117108525703317) (lf 8043744270026546003992) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 137999849816102) (lf 1499191) (lf 1499191)) (lf 9076798001593970114710) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 1026915279752134700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12752224416) (lf 666609713886167052) (lf 12752224416) (lf 12752224416)) (lf 6510338081) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 8634040106774604464200) (lf 15369347237) (lf 15369347237)) (node (lf 110514207752328) (lf 720658409657204758) (lf 110514207752328) (lf 110514207752328)) (lf 15906480301)) (node (node (lf 1695883) (lf 117656200593419) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 126452293746784) (lf 3288719403) (lf 3288719403)) (node (lf 113263389507728) (lf 93465468076074) (lf 113263389507728) (lf 113263389507728)) (lf 8121032793)) (node (node (lf 84023517438318590189256710) (lf 774704906270769180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986125593821334) (lf 1103489673596534846) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 66526426865689) (lf 3162395)) (node (node (lf 18143888187405) (lf 900818887963639860) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 6272586616372495335436) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 3195211))) (node (node (node (lf 9740205143286557491204) (lf 981870490002604060) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127005875298467) (lf 8043735291414593568844) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 6272631660065350516762) (lf 129207314768067) (lf 129207314768067)) (lf 1958125)) (node (node (lf 1187977) (lf 1117021359777448042) (lf 1187977) (lf 1187977)) (node (lf 1071961176664260774) (lf 1103490769484300296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 107758045659192) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 48929945346069) (lf 954848889352650780) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399583387) (lf 8190984947447971807240) (lf 103916399583387) (lf 103916399583387)) (lf 121510733373595) (lf 3260711)) (node (node (lf 8117288054694580748428) (lf 9150566944242804670516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 8191120057635816423436) (lf 125907840344261) (lf 125907840344261)) (lf 61029942616103) (lf 3227993))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 98964503003188) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 76972793659404) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599)) (node (node (lf 10268844169) (lf 85771236130844) (lf 10268844169) (lf 10268844169)) (node (lf 1360036) (lf 963882478899740748) (lf 1360036) (lf 1360036)) (node (lf 8634058124478159274122) (lf 765696602806763546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091)) (node (node (lf 1812127763) (lf 8412417942723020161048) (lf 1812127763) (lf 1812127763)) (node (lf 167129056133136) (lf 1103464381473275916) (lf 167129056133136) (lf 167129056133136)) (node (lf 1531272257522401300) (lf 1071965570347876408) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523735103)) (node (node (lf 48929945346057) (lf 9150548916650155622428) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029098) (lf 666607517547266056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9224371956933029675162) (lf 3244331))) (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 10805813401) (lf 9150548930943806783542) (lf 10805813401) (lf 10805813401)) (node (lf 113812943986883) (lf 720657307998093332) (lf 113812943986883) (lf 113812943986883)) (lf 1621353597059760200)) (node (node (lf 80999653353768227677749252) (lf 100064887291958) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1026937269984690260) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832738445) (lf 7453250307880231714852) (lf 14832738445) (lf 14832738445)) (lf 1859795)) (node (node (lf 46732801187861) (lf 900803494800850968) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 137998642249748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 122052770775128) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)) (node (node (lf 88520954929289) (lf 7822320301741961707564) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705591) (lf 882780300735184904) (lf 69823216705591) (lf 69823216705591)) (lf 105784551419033653416149022) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 9150639005135377612858) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 81369766494228) (lf 57730333745223) (lf 57730333745223)) (lf 9224435015574619766954)) (node (node (lf 385041) (lf 963886877550231636) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 1117010363788755030) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 882796790993584166) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 117108525670533) (lf 981868290106933272) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 134703328297008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287348809) (lf 3227925)) (node (node (lf 120409073885339) (lf 1026915281496997932) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 7453151215494289850380) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3195205))) (node (node (node (lf 188423) (lf 810731505138958360) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 1026930672914923592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 747680007421476886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503584176538449985582)) (node (node (lf 1187857) (lf 125351037239303) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1117018060370149476) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 8191264189316566958122) (lf 6107586627) (lf 6107586627)) (lf 16712122612)) (node (node (lf 118207768879251) (lf 9150395794262824747036) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136281) (lf 134703328460868) (lf 66524279136281) (lf 66524279136281)) (lf 103971162662587912732344344) (lf 3440925)) (node (node (lf 88521223397517) (lf 9150503893848021368884) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 738667308461096972) (lf 55531042054213) (lf 55531042054213)) (lf 1603336999258325028) (lf 3490125)))) (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 2080595991) (lf 1035926878798266420) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 8191246158425383026700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135805726941351)) (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 1343624) (lf 1117004865827766348) (lf 1343624) (lf 1343624)) (node (lf 182524098199564) (lf 999883785980280858) (lf 182524098199564) (lf 182524098199564)) (lf 2023669)) (node (node (lf 14161191059) (lf 774702705234247704) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 134699570364428) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364884) (lf 6980042808) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1040481)) (node (node (lf 48930482233365) (lf 1116978477548699676) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548475) (lf 693629115311538184) (lf 1548475) (lf 1548475)) (lf 14832853205) (lf 3522861))) (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 1116992771199860790) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 738671706507608084) (lf 127008023060679) (lf 127008023060679)) (lf 61030076604459)) (node (node (lf 95118293082253) (lf 1053944576715079738) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 116556689047636) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 909817289648767012) (lf 5302214727) (lf 5302214727)) (lf 2040053)) (node (node (lf 86321931657363) (lf 9150503878454858579992) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387137825643986964) (lf 134700241453078) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 135804653068439) (lf 3178765)) (node (node (lf 87971199107220) (lf 918828888426643500) (lf 87971199107220) (lf 87971199107220)) (node (lf 12819325111) (lf 74773770731528) (lf 12819325111) (lf 12819325111)) (lf 122610177982670) (lf 3309881))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 954873078608461896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 882786896731209748) (lf 48933166948361) (lf 48933166948361)) (lf 15906726093)) (node (node (lf 647215) (lf 116557561462868) (lf 647215) (lf 647215)) (node (lf 846771849111306380) (lf 1026940570264436826) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893214409) (lf 999890383050047526) (lf 13893214409) (lf 13893214409)) (lf 16712130743)) (node (node (lf 7822230220957885309074) (lf 83571340214296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 134703328297016) (lf 105015642742935) (lf 105015642742935)) (lf 48934106505241) (lf 3211543)) (node (node (lf 981886983818403978) (lf 1053936879261270060) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13624713411) (lf 8781316788803793485836) (lf 13624713411) (lf 13624713411)) (lf 15369789603) (lf 3162439))) (node (node (node (lf 1237127) (lf 83572212875288) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 9150611991234194735176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 82469278056470) (lf 129206509478091) (lf 129206509478091)) (lf 16040943823)) (node (node (lf 2214731785) (lf 136348770959456) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1103463281693196296) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 6979780656) (lf 14295916739) (lf 14295916739)) (lf 2056379)) (node (node (lf 963853893275631750) (lf 9150422815860589019164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 134705073340504) (lf 1531963) (lf 1531963)) (lf 1558297154224275530) (lf 3211553)) (node (node (lf 88521223348365) (lf 9150539922645040398388) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 8191093036038052151308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1099008066820260036) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 9150422830154240180278) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 5903633724897170210836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1108016365720846502)) (node (node (lf 1155211) (lf 98965375418420) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 1026932873683042380) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832738507) (lf 84669375381530) (lf 14832738507) (lf 14832738507)) (lf 2007219)) (node (node (lf 12013756563) (lf 8412526029114077249560) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 134700106973204) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1071961172301512766) (lf 1761367) (lf 1761367)) (lf 3227907)) (node (node (lf 31338296188937) (lf 1116978477951549468) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548469) (lf 738665108900970504) (lf 1548469) (lf 1548469)) (lf 14832803997) (lf 3260721))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1053942376819408950) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8191093040436098662420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407546245347)) (node (node (lf 112711552835717) (lf 109960491696200) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 8412697199984778100822) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 90166933258276) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 117108525670547) (lf 8486457120597125791768) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319574676) (lf 134701180977188) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1108007568553951382) (lf 3162383)) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 6051198665889813790732) (lf 105015844192430) (lf 105015844192430)) (lf 122610177982670) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 954873080621727816) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 81370840498196) (lf 110514274869385) (lf 110514274869385)) (lf 1941677)) (node (node (lf 1433745) (lf 117657073090646) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 1117018059967332448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758963857) (lf 91266445148198) (lf 13758963857) (lf 13758963857)) (lf 1117028512710705334)) (node (node (lf 1237015) (lf 774704904257503260) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 134705073340472) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332287332377) (lf 3326231)) (node (node (lf 18143888236565) (lf 9150404814656219037748) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 675616915825278988) (lf 14161600707) (lf 14161600707)) (lf 15772442819) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 819740903416971292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1035937873914544200) (lf 12282355879) (lf 12282355879)) (node (lf 120410416439491) (lf 82470352125974) (lf 120410416439491) (lf 120410416439491)) (lf 131407411994831)) (node (node (lf 10805715085) (lf 1117019159478976523) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 134699301601288) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 104459510726712) (lf 14430134419) (lf 14430134419)) (lf 2007277)) (node (node (lf 18143619768341) (lf 918820092333621276) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 6051162634893771505672) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610379350219) (lf 3162407)) (node (node (lf 103914386137229) (lf 9150548929844295155764) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 7305676342096147333132) (lf 125907840311491) (lf 125907840311491)) (lf 1099008066820014244) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (node (lf 10625473221738958618640) (lf 9150503894947532996662) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217785703672605851654) (lf 6272586620770541846548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755045)) (node (node (lf 1155085) (lf 98965107228724) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1117004866230616140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 87967910264864) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 29139004497941) (lf 8412535036313332006936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 1103490770289606676) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 999907975236354118) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 84628054252200188107210772) (lf 9150404810258172526636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 74772696727560) (lf 12685058205) (lf 12685058205)) (lf 53332690034775) (lf 3424565))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 9150539925943575281722) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 765693306419363860) (lf 1646665) (lf 1646665)) (lf 129207851638955)) (node (node (lf 7527046280383705464964) (lf 954875280517398604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1053959967663194198) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 8781415882289246978086) (lf 1827023) (lf 1827023)) (lf 8121147447)) (node (node (lf 99516071190661) (lf 963853889584152600) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 1103486373450989606) (lf 34638441930791) (lf 34638441930791)) (lf 53332287348821) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 1053936877919010860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752224416) (lf 666609714423037964) (lf 12752224416) (lf 12752224416)) (lf 6510288929) (lf 3309887))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 9150548940839411433544) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 6272631657866327261206) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 1433735) (lf 117657073336406) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1117021358502264928) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 93464394399786) (lf 1728595) (lf 1728595)) (lf 8121032761)) (node (node (lf 84023517546404981246148614) (lf 7379508363183486566428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220062870) (lf 1103490773108179006) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 66526963769417) (lf 3195163)) (node (node (lf 1279039888305635348) (lf 8412616116499787612212) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 693631312187310092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731139264581) (lf 3342667))) (node (node (node (lf 9740205143287027277830) (lf 85771235885084) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 954875277631717452) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 738675004505620506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1949932)) (node (node (lf 1319057) (lf 128652189614186) (lf 1319057) (lf 1319057)) (node (lf 1369121227842879504) (lf 134699301928968) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972254741) (lf 107759119401016) (lf 48933972254741) (lf 48933972254741)) (lf 1941693)) (node (node (lf 18143619768329) (lf 8412670146501176623132) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 5534689829625983565832) (lf 105015911276715) (lf 105015911276715)) (lf 122610245066955) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 981883683269722164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377215173) (lf 765688909446594572) (lf 125908377215173) (lf 125908377215173)) (lf 57731273252903) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 9150611980239078457396) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 76971719983116) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567)) (node (node (lf 13490069641) (lf 837764098019508268) (lf 13490069641) (lf 13490069641)) (node (lf 11141415048) (lf 1026932871938179148) (lf 11141415048) (lf 11141415048)) (node (lf 1679437) (lf 765696604954247194) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 10134659219) (lf 9150287705672744402968) (lf 10134659219) (lf 10134659219)) (node (lf 167129056116752) (lf 1103473177566429196) (lf 167129056116752) (lf 167129056116752)) (node (lf 117112149942421) (lf 111056580591672) (lf 117112149942421) (lf 117112149942421)) (lf 8523604031)) (node (node (lf 48932092846103) (lf 9150566931048665137180) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150620029082) (lf 5903633718300100444168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9224371956933029609626) (lf 3260715))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 963870384271835190) (lf 10805813393) (lf 10805813393)) (node (lf 118210990497987) (lf 720657310145576980) (lf 118210990497987) (lf 118210990497987)) (lf 1621361843598311496)) (node (node (lf 81000833945388945089052676) (lf 918836587893719098) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1035944469373648980) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480269) (lf 765702102512386084) (lf 15906480269) (lf 15906480269)) (lf 1859763)) (node (node (lf 83417800140907063963435012) (lf 8412616101106624823320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1103473178237517846) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1071978764487606360) (lf 118211661586583) (lf 118211661586583)) (lf 3260681)) (node (node (lf 88520954912905) (lf 900814489917128748) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 891787498916200456) (lf 69823216705567) (lf 69823216705567)) (lf 105785658228184424395685918) (lf 3178809))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1116994970625966138) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 81370840236052) (lf 48933166964745) (lf 48933166964745)) (lf 9224444022773874507946)) (node (node (lf 647185) (lf 963886877818667092) (lf 647185) (lf 647185)) (node (lf 1351104630041640972) (lf 1026940568519573594) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 891803990382542886) (lf 14966972615) (lf 14966972615)) (lf 7986667575)) (node (node (lf 117110136348821) (lf 1026904284635856920) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 134703462531120) (lf 105015642841255) (lf 105015642841255)) (lf 66526963769431) (lf 3277077)) (node (node (lf 120409073868947) (lf 8634112148975479734316) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 666609716570521612) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3227973))) (node (node (node (lf 319495) (lf 954846693215076376) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 1053952271081799752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 765694403246637078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13503584176538181550126)) (node (node (lf 1140957193) (lf 125353654517856) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1117019159881777254) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 999892582073565226) (lf 6107586579) (lf 6107586579)) (lf 2040052)) (node (node (lf 118209782161559) (lf 810733703289798684) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279119897) (lf 134703328591940) (lf 66524279119897) (lf 66524279119897)) (lf 103972048106303450790821912) (lf 3490077)) (node (node (lf 121506840682651) (lf 918833288486420532) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 7305649320498383061004) (lf 55531042086981) (lf 55531042086981)) (lf 1603338648727093284) (lf 3539277)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 1053941277307781172) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 8191264172823892541452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143297191)) (node (node (lf 221195) (lf 94567329153068) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 112158642536524) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 84669375119386) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2056437)) (node (node (lf 10403111059) (lf 9150359763266782461976) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 134699570495500) (lf 3557187619) (lf 3557187619)) (node (lf 1098995421161226388) (lf 130849266401336) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 991329)) (node (node (lf 31337759285257) (lf 85770363469852) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 720650710928326664) (lf 12685107381) (lf 12685107381)) (lf 14832853197) (lf 3178801))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 100064014630966) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 7231862348601457147924) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545429098570)) (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167055019) (lf 9150611997831264501844) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 90165859450916) (lf 6375989323) (lf 6375989323)) (lf 2007269)) (node (node (lf 99516071190675) (lf 7896161310237346398232) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387139475112755220) (lf 134700510019610) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 135804116066455) (lf 3195149)) (node (node (lf 84122707067016) (lf 9150503889449974857772) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819325103) (lf 5534689831825006821388) (lf 12819325103) (lf 12819325103)) (lf 14967062742) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 8412670170690432434248) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 8191237155624174780436) (lf 57729259970569) (lf 57729259970569)) (lf 15906726061)) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062952877763674276) (lf 1117012562812010586) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695949) (lf 91266444886054) (lf 1695949) (lf 1695949)) (lf 16577781975)) (node (node (lf 7822230218758660702340) (lf 1116976278928293912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 134703462531128) (lf 135802505322663) (lf 135802505322663)) (lf 66526426882073) (lf 3227927)) (node (node (lf 8043618171440365453450) (lf 1116987274044571692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 6051207673089068548108) (lf 14161584323) (lf 14161584323)) (lf 15772475619) (lf 3211591))) (node (node (node (lf 1368199) (lf 810733703893778460) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 1026930674659786824) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 82469278122006) (lf 120410282221763) (lf 120410282221763)) (lf 16040943791)) (node (node (lf 3288473609) (lf 9060728928) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1103464381204840456) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 999907975236206640) (lf 14295916691) (lf 14295916691)) (lf 2056429)) (node (node (lf 963870386017198214) (lf 8412616103305648078876) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638576050203) (lf 138003608223832) (lf 34638576050203) (lf 34638576050203)) (lf 1558297154224275482) (lf 3244321)) (node (node (lf 121506840682645) (lf 954862085505450036) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853827) (lf 738667311682322444) (lf 117111478853827) (lf 117111478853827)) (lf 1099008066820260004) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 9150485880549023481910) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 6272568606372032331796) (lf 1630279) (lf 1630279)) (lf 1071983720075411622)) (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 58827831861283) (lf 9150621000632472748108) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480331) (lf 747685502832132128) (lf 15906480331) (lf 15906480331)) (lf 2056439)) (node (node (lf 14161240211) (lf 9150395792063801491480) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 137998641856532) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 891820484265033796) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 48930482233353) (lf 810742497369554988) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548461) (lf 747672308692598792) (lf 1548461) (lf 1548461)) (lf 14832738461) (lf 3309873))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1116992771602710582) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 747678905762365460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407411962059)) (node (node (lf 112711552966797) (lf 1035937874518523976) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 9150566962934502342742) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 8191246171619522560036) (lf 7449862223) (lf 7449862223)) (lf 8523817079)) (node (node (lf 117110136283283) (lf 9150539907251877609496) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 134701314867238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108003719927611542) (lf 3211535)) (node (node (lf 50031738724379) (lf 9150548925446248644652) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819341473) (lf 6124985642184786214924) (lf 12819341473) (lf 12819341473)) (lf 6510338137) (lf 3162431))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8043744296414825070664) (lf 12148121765) (lf 12148121765)) (node (lf 13490512009) (lf 8191048005539336503318) (lf 13490512009) (lf 13490512009)) (lf 15906676941)) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 1062952877763625100) (lf 125352782102624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679505) (lf 891806189405732906) (lf 1679505) (lf 1679505)) (lf 2039929)) (node (node (lf 47832447000599) (lf 8486276978811053899804) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 16442523704) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 66526426865737) (lf 3408153)) (node (node (lf 18143888236557) (lf 9150422829054728552500) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 8191029985643268849676) (lf 15235342531) (lf 15235342531)) (lf 15772442787) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 954848891969896476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 9150639012831959007304) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461699) (lf 6272613645666841002010) (lf 129206509461699) (lf 129206509461699)) (lf 131407411994799)) (node (node (lf 1187981) (lf 1117019160754192486) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 1103486371437723656) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 999903577189630008) (lf 14698569923) (lf 14698569923)) (lf 2007261)) (node (node (lf 13745439023113) (lf 918820094346887196) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 6272523563778688778248) (lf 105016045559979) (lf 105016045559979)) (lf 122610379350171) (lf 3211559)) (node (node (lf 121506572181645) (lf 963869284760207412) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 7453250294686092181516) (lf 125908377182403) (lf 125908377182403)) (lf 1892455) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 1138821) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 918834387998048310) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821732469624815622) (lf 693635710233821204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 57731273498697)) (node (node (lf 42333143965709) (lf 954863185889493046) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 963886874932985940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738501) (lf 747687701855387684) (lf 14832738501) (lf 14832738501)) (lf 2056419)) (node (node (lf 46731190542357) (lf 819738703521300504) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 134700107235348) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 108858631192646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 819749698637578284) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 74773770469384) (lf 12684992669) (lf 12684992669)) (lf 69825498701915) (lf 3473717))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 1116994970223116346) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 81367618945044) (lf 48933166964805) (lf 48933166964805)) (lf 9224444023324234498250)) (node (node (lf 7527046286980976582794) (lf 112159514951756) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 1117010363385905238) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 91263223595046) (lf 1958095) (lf 1958095)) (lf 8523800679)) (node (node (lf 117108257235077) (lf 9150548914451132366872) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930775) (lf 1103489671985922086) (lf 34638441930775) (lf 34638441930775)) (lf 48934106603593) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 1116987273641721900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1556640) (lf 7010429357724455305228) (lf 1556640) (lf 1556640)) (lf 1859683) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 963880279876485192) (lf 15369412773) (lf 15369412773)) (node (lf 58829174317131) (lf 738672805482364950) (lf 58829174317131) (lf 58829174317131)) (lf 69826438324327)) (node (node (lf 1695879) (lf 119856096346202) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 128651317035104) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 93465468141610) (lf 5839167571) (lf 5839167571)) (lf 8120901689)) (node (node (lf 84023517546408279848181766) (lf 810733701276532764) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 134702925807678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287234073) (lf 3244315)) (node (node (lf 1279039888305635340) (lf 9150485879449511854132) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 693631314334793740) (lf 1613893) (lf 1613893)) (lf 57731139018789) (lf 3375437))) (node (node (node (lf 9731907717) (lf 1116978477548142599) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 9150539935839179931724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 738675005042491418) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974947)) (node (node (lf 1204243) (lf 136348502573176) (lf 1204243) (lf 1204243)) (node (lf 167129056133164) (lf 134699302060040) (lf 167129056133164) (lf 167129056133164)) (node (lf 1531272257522516036) (lf 108857557303352) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1810621)) (node (node (lf 31338296188951) (lf 9150539909450900865052) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015911276699) (lf 5903624711100845686792) (lf 105015911276699) (lf 105015911276699)) (lf 122610245001371) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 1026919677798645812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111478853765) (lf 891789696731316236) (lf 117111478853765) (lf 117111478853765)) (lf 61029808136231) (lf 3342681))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 1026919679543509044) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 76972793724940) (lf 125908377182341) (lf 125908377182341)) (lf 127008828350631)) (node (node (lf 13490135177) (lf 94567328907308) (lf 13490135177) (lf 13490135177)) (node (lf 11141415048) (lf 1035940071327137868) (lf 11141415048) (lf 11141415048)) (node (lf 42336231399437) (lf 84666153828378) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 10403094675) (lf 702645113209454616) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1103486371706159116) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 111057654333496) (lf 121510330671253) (lf 121510330671253)) (lf 69826438225983)) (node (node (lf 18143619751945) (lf 1026906483659112476) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 675614714654539784) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9224362949183415074970) (lf 3440941))) (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 1026920777310273590) (lf 10805780625) (lf 10805780625)) (node (lf 127007083520195) (lf 6272631656766815633428) (lf 127007083520195) (lf 127007083520195)) (lf 1621361843598295112)) (node (node (lf 81000834017446539126980612) (lf 981886982677020730) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1053958868151566420) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 765702103586127908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1728691)) (node (node (lf 83418980732527781374738436) (lf 9150485864056349065240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387139475112869924) (lf 134700241125398) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068487) (lf 130849266532440) (lf 135804653068487) (lf 135804653068487)) (lf 3293449)) (node (node (lf 720660063086346376) (lf 8486403088396713525292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732412989545260630046) (lf 891787499989942280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 105785658223678075989245982) (lf 3227961))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 9150503904843137646664) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7231979442191768993812) (lf 57729259986953) (lf 57729259986953)) (lf 1941739)) (node (node (lf 385055) (lf 981901276328181844) (lf 385055) (lf 385055)) (node (lf 103915460059301) (lf 1117012562409160794) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 909818389160460326) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 6641530511650192507012) (lf 1035911484024815640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 16442392624) (lf 105015642841239) (lf 105015642841239)) (lf 53332287348761) (lf 3326229)) (node (node (lf 837755303000948874) (lf 9150620983040286703660) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 8191020978444014092300) (lf 5033746499) (lf 5033746499)) (lf 15772459235) (lf 3260741))) (node (node (node (lf 581639) (lf 1026904287253135384) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 1117002666804510792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 765694405930991638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110621361574202983892762670)) (node (node (lf 2214731789) (lf 128652189450336) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1117021358905032810) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 93465468403754) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 118209782145171) (lf 9150404801462079504412) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405154423445291032) (lf 134703462678598) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1794139) (lf 3522845)) (node (node (lf 86322065875085) (lf 954862083492184116) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 7453223273088327909388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 125909316706469) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 1116991672091082804) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 999876089399148556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805189808295)) (node (node (lf 352267) (lf 954862086109429812) (lf 352267) (lf 352267)) (node (lf 32438613270563) (lf 8486529206778466173004) (lf 32438613270563) (lf 32438613270563)) (node (lf 182524098150412) (lf 855768597501820954) (lf 182524098150412) (lf 182524098150412)) (lf 2007267)) (node (node (lf 12013723795) (lf 7379508360984463310872) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1103473178103300116) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 130849266532408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 48929945329673) (lf 1026906485403975708) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 720650713075810312) (lf 12685107373) (lf 12685107373)) (lf 14832853149) (lf 3211569))) (node (node (node (lf 1597579) (lf 3506539) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1026920779055136822) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 7305649324896429572116) (lf 127008023109831) (lf 127008023109831)) (lf 1630363545429098538)) (node (node (lf 112711552868493) (lf 102263910547514) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 9150639019429028773972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 90166933192740) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 117108257235091) (lf 954846690329395224) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 1103489671583268896) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951430) (lf 3244301)) (node (node (lf 87971199107208) (lf 918828890439909420) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819292335) (lf 5682263784414951669772) (lf 12819292335) (lf 12819292335)) (lf 14967062734) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 8634031099575349706824) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745161) (lf 8781532965983954173972) (lf 57730333745161) (lf 57730333745161)) (lf 1941733)) (node (node (lf 1187979) (lf 1117009265149542484) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 1035953265466703968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695945) (lf 1071947978161717286) (lf 1695945) (lf 1695945)) (lf 16577781943)) (node (node (lf 7822230220957683957892) (lf 6715389547731715719196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 138001997414456) (lf 135802505322647) (lf 135802505322647)) (lf 53332287332425) (lf 3277079)) (node (node (lf 981886983751221386) (lf 819754094670823476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 6272568601973985820684) (lf 15235326147) (lf 15235326147)) (lf 15504007363) (lf 3227975))) (node (node (node (lf 1630343) (lf 810733704162213916) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 8634112164368642523208) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 8191210135125922136086) (lf 129206375243971) (lf 129206375243971)) (lf 16040911055)) (node (node (lf 3288604689) (lf 9329164384) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1103472077786349576) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 122052099637296) (lf 14698602707) (lf 14698602707)) (lf 2056413)) (node (node (lf 963870385950048390) (lf 9150485866255372320796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 16442523736) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1558297154224209946) (lf 3277089)) (node (node (lf 103914654638221) (lf 8043744285419708792884) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571876035) (lf 747674507715854348) (lf 125907571876035) (lf 125907571876035)) (lf 1099004218327990436) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 918834385984782390) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 675621311724306452) (lf 56630687899719) (lf 56630687899719)) (lf 1108012517094375590)) (node (node (lf 1400971) (lf 1116991672695062580) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150639015030982262860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 87966836260896) (lf 13758980237) (lf 13758980237)) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 810731504266543128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1103486372243030036) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 891820485338775620) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 48932092911641) (lf 9150395803058917769260) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548445) (lf 765686706665242632) (lf 1548445) (lf 1548445)) (lf 995415378645057692) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9150485882748046737466) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 765693303735009300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 131407411962027)) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 981902374967394390) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695947) (lf 999889283538681892) (lf 1695947) (lf 1695947)) (lf 8121147495)) (node (node (lf 99516339658901) (lf 954846692342661144) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 134701314932774) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1108007568553853078) (lf 3244303)) (node (node (lf 50031738740763) (lf 9150566939844758159404) (lf 50031738740763) (lf 50031738740763)) (node (lf 1556668) (lf 6272559594774731063308) (lf 1556668) (lf 1556668)) (lf 53332690018337) (lf 3244351))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 963880277863219272) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 720658407509721110) (lf 13490495625) (lf 13490495625)) (lf 15906676909)) (node (node (lf 1433739) (lf 1117010364661170262) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1117019159478976608) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 93464394334250) (lf 1646737) (lf 1646737)) (lf 8121147481)) (node (node (lf 84022336846697872777953286) (lf 9150359765465805717532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161174) (lf 16845176888) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 48933972287513) (lf 3490073)) (node (node (lf 15944730714125) (lf 7822320306140008218676) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 6051225687487578062860) (lf 14161633475) (lf 14161633475)) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 954848892238331932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 1117002667207360584) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 720660608680460314) (lf 129207314800843) (lf 129207314800843)) (lf 1076488969238724782)) (node (node (lf 10805715081) (lf 126452293746699) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 1103489669972656136) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 104460584468536) (lf 14698569875) (lf 14698569875)) (lf 2007229)) (node (node (lf 31337759301653) (lf 7896161312436369653788) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648923) (lf 630578717843881992) (lf 103916399648923) (lf 103916399648923)) (lf 121510733439179) (lf 3227943)) (node (node (lf 6936696433977169445004) (lf 981883681256456244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747322053) (lf 765688908372852748) (lf 117111747322053) (lf 117111747322053)) (lf 61029942616135) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652048) (lf 9150539923744552026166) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768226848774) (lf 693635712381304852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66527500755017)) (node (node (lf 42333143932933) (lf 981884783653765174) (lf 42333143932933) (lf 42333143932933)) (node (lf 96218878664867) (lf 9150548947436481200212) (lf 96218878664867) (lf 96218878664867)) (node (lf 15906480325) (lf 8191102056431446442020) (lf 15906480325) (lf 15906480325)) (lf 2056403)) (node (node (lf 46732801155093) (lf 7822320290746845429784) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 1103503964429336596) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 999910174259609674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761)) (node (node (lf 88520954929301) (lf 8486340038001930223660) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 7305793433487435923464) (lf 1564735) (lf 1564735)) (lf 69825498701911) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 102263037886522) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 81369766428692) (lf 57729259987013) (lf 57729259987013)) (lf 9224444023324234498218)) (node (node (lf 7527046286980775231620) (lf 1117004867103031372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 117656200675414) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1071947978161651750) (lf 13893198023) (lf 13893198023)) (lf 8523800631)) (node (node (lf 117110136316053) (lf 963853891597418520) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 1103486373719425066) (lf 31339772698647) (lf 31339772698647)) (lf 66526426882133) (lf 3178773)) (node (node (lf 102814874558611) (lf 94566456492076) (lf 102814874558611) (lf 102814874558611)) (node (lf 1540256) (lf 7231790286609372577804) (lf 1540256) (lf 1540256)) (lf 6913040483) (lf 3547567))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 981894676372734024) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 8191093041535610290198) (lf 58829979623499) (lf 58829979623499)) (lf 69826438324303)) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 136347898544224) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 855777393594843178) (lf 6107603027) (lf 6107603027)) (lf 66527500640313)) (node (node (lf 84023517546408279781031942) (lf 8412526031313100505116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813337) (lf 134702925938750) (lf 31339772813337) (lf 31339772813337)) (lf 66526963769369) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 900818889976905780) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 6272613637970259607564) (lf 46734412161093) (lf 46734412161093)) (lf 1603338648727339076) (lf 3440973))) (node (node (node (lf 10268778629) (lf 1116978478555529244) (lf 10268778629) (lf 10268778629)) (node (lf 11208532105) (lf 963882476886474828) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478226456714) (lf 747682204297248794) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974931)) (node (node (lf 1543675923) (lf 136348771008632) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 1103463281961631756) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522515988) (lf 999907975236206648) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1126034063100707004)) (node (node (lf 48930482233367) (lf 954848891365916700) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 6272559592575707807752) (lf 105015911211163) (lf 105015911211163)) (lf 120410684874907) (lf 3162411)) (node (node (lf 8117414155484147122316) (lf 1053941275965521972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 76971719917580) (lf 125907571875973) (lf 125907571875973)) (lf 108203214782563847118798918) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p30549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc25e8dc09d071d6c3e64e7380c239ca740c5130b6538161e38e689c07380c0664dc985c237226bac7cd0fb321643ec447f813211fa399c061019a1ccc42b871f00ee001c6e645a78e0e169a3e7c0cd1c0a056239bc0cd0e661cdc42b88490e3e1f3c03a800908311f2e6ba87ca9cff0d2c1d944838132120a6e0cdc101c139f6030800900ed39ee1a08dda9cf30d047124e778076029a73ac34b0511399e07684ab1ccd39ce1818d771b911c8e39188490f220c0a738c0ed096217ec7334795901a1e541814e6f8906135401480e08e7b1cf40664e6d819a1ccc42b871f00ed39ae030817b02b139a631584669ccf111c38ac0610e2939260bd8e489ccb1ccc0664dcd9b9a099a42dcd77060520fe42d883f0d11397e0308e5e9cc70db41d34e619c521e4203dc06100f5397e01f80729cbb05ec07582db1bb5396e0308041089a01d26edc0611c1a20343bd82650026001c6ed4e0d80c21c9c3a88e0c9c07380c1344e598e0e0ea23dcc8350f7137a63a6875c8e2300640668de90e211f1642487c48fab1ef43ea4e57901a1d823b9c77301991cd639a80cc9cab018407280a300ea394e714872e852f0db414b4e518e1a29a2727c4e10b3615b2726c59b15a9392e04782969b7336e408382009c93018407582050436055c3a6876c9c8f088c0fd4e459c722b9a39dc73b01991fa642d87e89c870c2c1944e4186160dc271fcdb51c6d1dde42487771b9138f618583269c7738441d94e398e1a2b7271bc6f1076d384617b8df29b8703cc6e147418e8221643904ddf81ee377a6dac6eb1be60bdc1d98db51be60bdc6e086f10d421a541ac83bf1c6e0a2414180f70346013c7084e37897a38d634e86950dce185c33b4e33897a0382718c4c90b5d36d66f982f70dd60ecc13b8db48e3303c438c4e2186163882717c0cd1bd21e023bfc8570efd38b642487769c571db4714c8490e45389e0bd821a9c4b018c0668e0502bd388e16f83029c430c9c42083708f5b21743d64e1f85321e0470482fe9acf01346b3472d90b21cb26e9c6891ba6204270ec78d0605386e3ba8e1990b21e02708c4550111380e70187769bfb019470847738e66215c39547198126012c05b470f8ee61dec38787190e3e1f4c6fe4e178e6e033238ac0cd0e661cdc38787150e3e1f3c6fecdfd00ed385642487ce9c271dec40687d29c2308c41334e0f878e146c2104e0d80e600140ab4e0b81460bec3968e0990b21e3a703c0991bcd380670080cc8e9b21243a64e058e9a380e42487369c031ce46b1815686030c046ffc7190f2937f6004841a9b87024c0f58dc28e93215c3a44dfb80e637160668dc50e3d1d7e41a875e9bf311442064df79bda1da26ebcdd70ee537d610581569be71bb433d4df190ae1dca3adc8590eb537be37886ed0dd61b9c16882d5012e0bbc11a82b69bdb215c3e54deb819a1d6c6f4c8590e69379e25b80e09bcb1da410e4de380ca099410d877310ae1da26f0c6eb0dd2072e04a81ca9bbf1bc41df4dc18d421a54035806d06b237026eec10502d11d3e3a788350ef1376e0ab80731bb31d246ebc8570e3d375642c87409ba7217441e4dcb812e372a6e8c4bb01c1356e04c8d5a9b9f1c643bd4dcd8ef6033438c873a9b970bbc15941cf812a073a6e4c23104c9073e08681ce9b8f0bec066878d1b8b215c3994dc380a602da6e0c6eb01b60eca6dfc6eb1b7b034c1d9468d8dde1a7c34683fb0a1136ee12e8d7e9b731bac3748db7812a073a6dac6ed0dce0ebc33d84bd0ced36ce35783f70b221422420c8410f5936c611e823f0d5102b61cb8595015936be04181ae9b5b05941ac41db836a076a3ccc85b0f3136a63588da89b571b0420b851c9b530c441994da78d96367a6d2c239006d368e35784e70b2604e4285484190ba1e5a402c4df09fd1fae42086888eaf213c3f5471d8e3a1d5a3d9c805101e1eca6d0c7e70fff21743ff4d9f8d561b8a6cec6891002213c4204d9b86521d8e3b1879b909e1e6a6ccc0310066175a056c225015a07f228fc6c50a8e055428f4d3b8d3a1a3c69d4d97872e1bfa6cac2ef055d364e17682b09b231ab42f586f90a11363e29e8d8d89ba13f26c5c01f0066102a6c4c3851ae6025c11a82ef0561361e11a82c7055d36162948523022d360e1978109028d14de1e885369b03026425f83d1090535fe3588393066135f60cf8d7b820a051a000c00700020b6c1338d7985fe35de3b98d7590ae1e321c4c6eb071e0e226b9c6eb071135c606a85ae9adf131429485aa8f6b215c3da4d6d872a1bfa6b5c0d5045135a603784330d9a10c26b3c06901ee06940444d658fa2358e41a874e9ac30e3418983309abf036406e8036847308dc11c86a89abb01bc25f84309ab713042414d598d9216b26abc4c901c1355634b86a30a65354e25d85aa9aa303dc0d18228900f215c4034d4f833e04140a446e58d561b9229bc099097e11ea298c5370d3214c26a2c099079635126a6c4b900de11441e484329a9712ec2d74d4980d212e422a84329a8f01a407c84570111351624884b708f5350e25c84550861350632c869f0d2234fe2ca839d0dfd34f634f86911a770e5c69cc5950dfd34de17882b29a6b08ec157481390b6204a699c6a70d3209dc1ac4d3188be15c2697c60d1a5534b627584ed006d34ae11d82ed04f934a62cd84e10ad5) (ReplayFast.packedGroup 6 0x3b422680769e7f173431e4f3d85ba1cec3dd83a69e7703a42438047014d3ce6020844108363cde74280749e6b012c05c4f33821a07e2798c5a909de1602797c10d038d3cb619e81569e5708441a081569e53041c0f081c69dbf0f242948ede9dcf19247734f27838e072c08a85809d330aec1178e9c8c13175474c46038c0618243544f258bae1aa2791c5930dfd3c861ea83d30d5138be04782e306da38ba78fc4470bf601e478ecdd704cd3c6e25c84329e3305342c981fc9e2f139c2844f15867205a2789c31106613c4626284389e1f01d4786ce5301493c2e32586429e13171c2f54f0780d60382782c33b0eed3c0e2df85e29e03039401d80729dff0b9470b4efd81be13626d9c4e71b653bee1e184189df319ac0704ef7820a05ba77ac06b1d3d3bce10e80a50e5a1daa778ce69081d3bbe3f084889ddb0d3c1a386a89dd70b6c2fc86609aaf0bdc6ab4ee9898a14a421b4ee78b8e190a772c7430e5d3b8e3a782689dc3191c3214edf898a10c275bceb71b913b763ac81ba9ce738a43a1874d1ce601d276dc30b06dd3b662c8850a9daf12e4218471782b2358c38b44a3897213620f9c1f30dfd07d607a81f5094602e276ac3c908153b4e01a840c9da3113c03d4e218d561bfa092ce21024935e616d85f91af2099a767c7490e7d3b3628d815e9bcb203c6f24ecb8262093c01b4ec989f6049a763c3c908713b162c886fe9d8708e41314ec1898e3afe1e484329d7b1c6c3cb4ebb897210e275cc0df07653ade3bc87a906cd3ad617b82cf898e0382165c2cf0df60b2a759c10b1b653ac6018810f0666098a757c2f701c11fd63fa88429d5b1d246fa4eab9c5201ea754c0f5016d3a9e07a84a101753a961e4840e9c1f0af416c808f1c16001c7074e778c9a0b42739c1270a7a0562180c3010e4d39c607d82289cd707bc0f886fe9cd30f3c1e686a89ccf01cc6ec8df49ccb0b6417d4e5d81d201141608e0a9cab03ec26c435b82f637d21a9c3530d360d6a709c2691c26106a70fc6df06d1378e0778de29c1f0b6470f4e0b8116382a3b9c08b0ee537360328dcc9c0701947014e058122399a6c4c2db1ce1217616d8e728e1f019c3874297811e0a5a42cc2dd0605215e0488e68909f024470245a7896a169a424c4ad1c1d211e0458e54908b1654114483b8b2608a241cc6eb1b1120de1028e6a906b081472e4831811639da03bc06100ed01ce030807280f3018403c407580c201d20dcc08d037109960328264814f022c0534299811e0a620ddc08d037506f604681bc883b019c20e441b80ce106a051c08b0145118e04884628833019c20c442180ce108220fc067083d09ae032826a84d30194134415f80c6057a0acc06302b1056e031815a82bb018c0ae415780c6055a230c09108c111960488464814b022c052429d811e0a72233c09108cd0a6e047829a8dc71aac37147eb909e1faa3d1c84f0f45205642788148e27212438948239092208a3fcc8490ff11e9e42487a68ee321243b8474390921d0a407c8571cc91f5e42b88308f7f215c3eb47a18f7e1e823c5c7bf0f151d9e3df87668feb203c3fa47ef901e1fba3f1c80f0fc51d964078764905b20ec416481f9076207a3f0c83b0fc1205e41d88168e37217438d482990ba20a240ec85d10391ef63de8838904f1ef441347fd8f7a1ff23e4c7bd0f9120364068836904b203441247ab901a1eaa405c83510151fee41a87fa8f5320d43d4476f906a1dba3e1c8590f851a26423868890872114344483d90861a2238dc83d0d11006638d80188e2f1c5c00c47138e260062751c36d041a0b8c1d34dc980ca37226fac10300c637d26c9c0971b25365604b8d949b0701646c14d87812e361a6a1c06f1a8511ee04c847a817f024c05f40bb812602ea2f6c6ad0bd90cd635883349a5f01b4697447d813211f2240c099090118fe373863e84fb01b413e42b7812e0ada157c097055d0ac604b82b08567025c1594d35812e34d215ac09705690e1637583848a171abc28545838dd2160a321c6e70c85161637485848b0f1ba42c345818dd21602219c06f086505b6035816c82df01ac0b7408980d2022205cc093017102de04980b6817b024c05e416b80d605aa2f5c6ad0bd517ce35685f28bdf1ab42f745f18d5a17c2288c6af0a211436357850c8a131abc284450f8d5e143a320c6e70c81191637386448c7b1b9c31e43338d620cca19bc6b1066d0cc63588330870f1bac1c343838dd60e0a0e4c0950391071e04a81c6839b02540e645898dd2162221ac06f086910de0378436886301bc2184ea18d8e367a6b0c6b11ac135761e88d5c9a5701b46954e9f85ee38ca74ec2d9011e387a74dc19504393776035819f1bb93a662e9803682d301ac0b44e978c961bfa3c4c83b0f1107e603581a302d107de0fc86fd03ed1b8e36486e29cc70b74704c0ef05f51e067048780887301bc21c4e578b5e16c427785868f7720343dd477785ce019410687771cc51dee72b877a9d2b1bf41db4e93867e376a3edc7bd0fb51d6642b87589d23022c07482c1008a028a747c033003e115c2074e8d806a1042745c161022d3a2621585349c5f38bc14e4d37812e34da6a3c0511a8d1ce6178867684cf019413340cd8e7203323dbc4b901c11dce3b980a68eef1ddc3db4745906a1d12743c08f1c493a166f6871e9b83)) (q (ReplayFast.packedGroup 6 0x40761ec86a8a037067c0b550198afa14da80bc2e104d5404e0f381509f6b08440af49e98b1a11a479845f1880e01642f8497b898618d41ec847c92bf20b4401490390521e5a447c38b1f69176e3cb87a10e3621542ed86e090eb21d44478903023e25ea447c11b024624c243ac91312be04744f4486d911e21b408f8874911f047408d888ea02317042e18a8ea01f1bac1c586fe9fff139c7fec6d10d513fce75d84589fe30f8c7d2c5c10bbd306e36885328cff19fc3408c1a9f3b3ca47ca4f9b8b8e3b9c7d2863c9e9717142f54f1d8fc6206278cc5ed0bd601747ce4e898da214ba67ac3ef07fe00da668c057017d322e5ca8cc308823312640ccb9198e18ac6674c6f8b821784634cf9b1035315612a82ca91bb0f7428648db9e3a01da454c08705150dc61b886e5114722a445648a199ba301c15e8cea90d72264091888086e3387444e86e306e2234c38588da86e30dc4435859911ba026404a858f0b0921ae1b888a1072e144c451812101b2035c1d985b10772088c43548a381ae00b4750827c90d7025c04a8c5518de0e8c1b6886b02aa31a21b8c5131142048406c80d7005a025445185ab1b3e1b1c13e83b311ba315463783a306e206d44414c6f99ea31bc19f8cd091bb320446e859f11c132062cd85a111dd31566458c55067e3202451c5131b3e036404c80950d3216c42c448a191421c2c4514e1d8e1a1c24477484390861fbc27e4c8f8c9e1bfa643c6690cf53216323864099071c244464c7b8bc231e640b879c98eb0e54449c093012e224a624c30906512f7e3668e8891233d4c70e48778b8217823d1c0970f4621dc0ea81d7184121de3d18093012e2edc0e98bde90df1704148862e90cb026404a858b113d218e437887710c6048c4324877823a046c448486f90be21bc08f8876983b137c2a9811f183713fc604c32917b71e843f84b8b812600ac00e80951e3207da463c093012e02545eb8c79057a31ea44fc4e90b0d0486090802b02de1b8c44ec8eb0e1623fa449c65305a121e641687b090e7205c2ef47a38126025c04a8bd918ea076460d437191c20e8c44f434389563d2a090c12101ae0ecc74a4121805605bc8048ffd1fe6035c807812110f20ecc015816f2012227c7c1901101260d0c4638c4903ae30221a1c095118e323a090c02b02de403c7c18ffd1fe605a40b88093012a0d0c0fc900d036a0dc444e8fff1fe2307c5ee8b8b02460484072836700e61eac3934371805605bc7c1900d036a1c341b8839306660cdc35287a30dba025404b8c8301262f6c1c9833704aa221c15e8c868f4702640498097012a2f746428255110e0a4405088e71e1622f21a1c02b02de403c7c18ffd1fe60d0c4398fff036a1e8a1a1c15306851e8e04980952026307a1a1c343073e0ef21b8c09510f6232c44981b502460d8460e43438d760c3c386887b036a0dc43d787a306860d84449901587260efa7c0c6b11f01404e63b81d917b9403e06b83b3201d40461d188e0a01f37741de500d8e1a21ea805c59d0ad9402604c8095200f13bc2c35005807601d47298830917722f42a888ba918f231c2a888dca0070e5c800c22307713ffe44e855111413ff61cb802b02d23fee11183be9fe700ac0b788a91fe53fe637e83be9fef0e4c1db4ff59d2a142a454c70d11512f860eb8be09fe71b8c4564ff1988632240eb8c049fdf37640ab4fed80ae02ea120c24104861aa27f5c08f05b21cea7f4cf9f073a02e27f3c4ab078e10846ba84669fcb12bc1e385fd08413eae23e84830b1a3eaa7f1c091095a203a7f0c37f038d3f7e26384369fbb013c0444f7389de3dca7edc5c10bc53cde79b84189fb32f140c18bac99770b7c65d4fd780b205327eac60d04f93b260248ec89fa7025c17780e09fa3192c31f4fcf81da01ca3a0c44b09f61d0403a4fcd81fe040c5d747418e82049a7e5c4a50ca602ea7e4c1131b6d1f3e03187ce9f8f082c0dc8de902b13f1602e80369f87173c7e0c6cf0d51392e16c82fb0f02392a7dfc2d9045e0aec14c4fbd896617dc20d4fbb821a05ba7d0c4bf1f413ee6188839b06653ede1bf8d949f6b0eac18c83829f6716fc2f04fb189ba14ec27f481d903a20427d7c13706653eb609f83329f5713bc2c14151820e071a0a5c151003e052a7d4c6a30bd53e9e27485089f4b0bc46c34fa38c8e1bfa7d0c3d1086523de40a882a91e723dc37288f28827172c12985ec8813102401184129f3f03d405d4f9d8796102a7cdc7a1064d3e663f0848a9f2f1f842464f958b1613a42854f93862635ca7c8c4e90a1d3e3e36885389f1b1b441ab4f8b87f63e26273850c9f0f20b43184f858d4617b42f5805d079a102a7c1c4e70a153e061c986fe9eff10042f848419082390a7bec6d102ca0d5a7bdc5c70c793de62c684710b013dde2c78f729eeb1b440b285329ee7070c2c14d9187f636427b8c5cb006d3dbe2e585c9006d3db627485809ed70e3c37f4f69828a0cd27b3c1390a153d9609181de9ec70aa431f4f6186160dca7afc235056123de38488f69ebb17043184f5b89be15c27acc2ef06fe0eca7abc0650fa638546e78e171eab003c1334f53812212bc4074f51812603cc0704f4f8b1a161a7a6c05701713d2e1e384471e93106c74280769e8f03ec6e84f4580c6146c4248d6502bd3d0e0ec80a2874f0b741d34f418082) (ReplayFast.packedGroup 6 0xf641e585eaa1e3090c11a85eca1df0adc01a8482a1db15442aa8a64a1c70fe47a5506b86ae410608681c88fd321343cc87e906521a1c27f4f878756410277bc2590be51b26364852e920f048c08f8906949315142ad8a489cdf00dc1908da189e61aa26c7c4df1eb6368427e48f791ee177a6a0c4f302ce3e3a58fc4931c412c5e7c38802853f0a8404c84cd1cdd006e14f801a960b3bdc0d7429f963e02d41ce846d0132350416a829f162e070412b8b049a830adc11a82d49733016416a4b178b1a2c5a47bc8f70c612c7e2c681c3162f35042c14b0787c6363a00dc01b0b1a160c348858d0dd235b2582c2b701b600da581c5830d221ba47b548ed86c23122234c7eb1055006e00d846886bb2b543848ad280371634374838f0dfe0a940e2838f0036125c236809906ba1aac47648cd8a9e1544535489ba0d6140a00dc01b08d121c6178867a88d30264234887121c621fa44bc23b05da0ada43fc395076d21c606982b70062071a436c107029d211e2a785510a76296a3b9c5451259006e24b858d08da1ba404c82b9071e07141c0837f054a1bfc00d835d806e017e12b82d480371a2c3558485003601ac036814f06ba124444b88cd00de01b4034805f0d56226c3b9886d024621fc438884706c22e623b9cb1f162e2c645878b1b15d6085402382e7096203943b9489b80da01ac5838aff16062c14091834110e1225e44d8709112d233638688cc908f01b40358069108e21c457a8af106822bb2875caa90e122aaa874c98b21cf1c244c650e58e12280a871c2ef1fc2009407050e18a9e15444ee50df8aa2154c48a4ecb84b63b2a717c20d1c5d3ac60828eb09c1703a47054e9b81d63a6a858c4bb0b613d161098f449c1f03a4707485d81da2172845c09321613466080908a814f01140534d159a3234527cdc6fb1f35409610790249fff1abc7ff4fcb81ea3f2a7e3c1031f8d3d0e0218f429e5b0844796429785c60a5a86ec0ef10b1215e2578856909f12ac4274dc181f637022d3c2150b4d21260338848908f00ec4234faf87363eba846c04321193eb61c98fac9fab0bd47ea4fe981ea3fa27b9c58f1ee520c607288309ef719247bd437585de0dd286dc1371f7107d602981f49a6b0bb469a50c1a182434405d50d980aa098a86bc47f08fa13a486ac3cb0a1d434e2068508a1a3008401190cf8562037c23e50cd8bfa1c3a2dcc5b90439432e25b847ca1931bec37c90c7838643162c186a71ae5430e046808f1ec1430606980d5056200d423e50bf899242f617880e0a1771c8c03b42c584920b1285cc31906a93cde7448ddc8e6f1cdc00180111e6d42de3528616a16b171c32485eca16703b438750178d4e0d627a4c3c308393bde0b68ef7036131de07a80bc8e1f3d243874be18462405a5eec059029d2dee1f28fda93b72f745f08c76832306445bd496d93b62934091896ca16301a40788d569e6b03c479a50af89d2160a856c6a91cd242ae2e88036a1530f2476b50a7923a245c1b0894ca14b0ecc1c58d729b2708ec6c950a385ce0cec70150a1898215f42d74fcf807a3f3a6f4c23304f930666f481bc91a32e0c0c08c18919315042a3854d1551230e46888c90a8a230a468c5510a7e234281cc5fd2071427e2c8850ea13b078c05c509b89be13f284cc1d11fc1361e2be81c886eb0dd46c35097840a03bc3e74bdd83b2074c5ee5095892e02e2849c2130a360562848c4911a8a423e7ca840a8c33084430c508d83b2039c052508b8086075c09350898e861d72843c48701493b9602180e71dc94216351850ea10717ec16d80ef1eae10840088017208542062c884e70a1d41fe037806d0d9a185a83ec341106941ee38f8072814f0b040535079845a0992835c7f10f420cb268ec6a70d3614e268bc0ed05b6203c3e7871f000a01ca5cfc44308922e7a5ccc06f20d601bc0348b991736110c5ce4d159a3a34542278d169a3b112c2268d1c96c334645b3844b16c134662208447088a346283bc2311b9941d6124832d1ccf31e42f24dfd85c237f25d3c03b1ccd2e8e5d3843d17452e9600a842097432e945d0843f175523b6474870911d941ce7ca85b2a0e317142f6506f8d461a5c29a461985ce39ea30ac6190d2e1852836c5911f0541ae835844f088a3402835ccfd088e342a772c1d91dc941a60bd8c18a0cf11c431e5061845a410a06ec0dd00524182832c3c708c1418e12485e49dcb02947728126a0c31944323847c9e93005c0038f48a0bf193c2f5505d808201d41f4c3e90f861c8282dc5bf0bbd41661ca83be9e730f0c79c4ebd9d7a0c9a82bcc691f6541565c281851719414e0be8b7a984705cc5c34c139826064c0bd8187182d304e8298c230302304a829c175031a315a3a7c26b0e9e057a828c3970451413e1c583baa09b163c37f504b97b6390a824c06f00da36ae2e286168feb1b043fa8daaa08f18e431d8610874f081c1d350458da23c82821c2db1b993a4e0c08e928e1f1c3c1335041856e0ac418c903f871e0e1281ec3c3087a106281dc22d20730ba41335037829a051c2c98508a06b012c0788088a067008c014802f006a34b428650319abe10ca817c4c7086539fe1798e7ea05b03540698676a057126c814c3cb08f5409e08081d7037534e61c88d38a04b15a40de50238416040c0af502180c6084c39d501f89e2))) (q (q (ReplayFast.packedGroup 6 0x282c3728a0894171c2430d8a0a93c319444f049fd8c9e27f22bfc6cf0dd60264896888f0afe4344120910b006d265613086531329432637c90c121913dc62e18f7107ca177c246861b0142258a7b8c65113ca1c244f145778be617b42028f7084c309842bb858d0dd64524875511386120c9a7c3c46922813d96352883898d31b3c1ac42618aee163413086ad201d2a56367912284c315dc2c68261152a31367b287059f2e1c12480c11f12012a563758391038644da130c5770b1a09847c38f65222509861308577189a163454a8c69224244d4124858d1eca048c89e870b14560c24195879d102e3f6c1f184d114cd44f651a830906561e7440b8fdb07c6134453b51359eca271a890d00f21cb223c1d5868b203b364c85c4c698b1a3d948974a9582461c243868ad518d2048c80e879d102e2a54863c4d114d140764768a2c98d317043868709137e0924634879b102a0cb47f8c6db0bc131a622d882b1eba0a344474c4da19e1634375838b1867388488a4c2f8e1a280a504ca0f0cba282254cc6cd085614ba54ac6211fe129fe15f8f5c9397123478e85e2935f0f9405089ae8aef15dc89086eb071643ac71085791ae61a6c6cf498980aa02fa4a9c6d521d515de89089cb0aee254c4aec9910e1626224a9d14304c244844e5857712ba116c4a9897321ce28a612483e516f6313440c495392b21c2c4a94a1b98d22dea506c30906c20c9a4aec9650e1625724e5c58f0722431a2bbd14304c244842bb89ff0246116c54489bb0142272c385888f15a209241f2848d0fbe28a43cd91349397048c50649bb93961c2c4dd4a1787ae4072506cae1111e0f9454c49ff941a1c2c4ff4577a28615da4e3c9cd0e1626f24ccc9cd2282271a2dac24720e115de89f812322424414130845b227a451c617870b14361bf42bb85791ae60c1c34d8319133202842da8d9f15a526663858a8b1332285c89d85c10d7e1e5c38d84dd0d9229fa50dc261224244fc617914708b644f409186eb143602842da838b1c4244ba50dd121220a1bac22d8c330b820924447838b201e3884345868f14360c24195879d105a450431690e5152930ce3759149152130be8a3845b04c2448489f913d0246441461786fd0aee15e46b9869b063230cc05085b5228930ce54d8a93151a44e43cf87ef1f621b245414c2fa28e116c1309121227e44f409181d1222230bc05085b518633d945714c2fa20a2a6c5498249096e11f401a802307ae1b240a78263150630bc61985151861451e22d8261224244fc89e91470dfa15e46b9869b22961c2c6cf89bca297367c4e6514784c2448489f845b227a1bac8a3870b071638844de5149871638828a3c261139a3d96355900e935f048c24687df0fca1d5c3b385011eca136c0d98582935726bc38589aaa27b048c3868709188e44f40508ad50b6b09241f285b4a27b2a4c44785c122721e74416913c988f1c2409189c3135e223c2e083e5133a23b43ce879f102e1fbc62351459b3e2b8a89fd13f228743cc86551418b861974316513fa242433c89f86fd0af235cc34d8d9f222944fe86782610dd6116c1c58e21140a278c4cb85c107ca028424687dd105244f6316865b0cf5439632d8610a19f1c3487250c1a19e43448608391038607f40ff8223029944de2c186910dfd25ce4ba870b12e5439e4c7870b130d3e5e38690e69533272c89b80a11f2e1e72544ca890e162a6289bc9cb226e28ca89dd1390e16285c89b89aaa27326bc50e9137849244d6184832aa2672a2c3858a9aa263130c070512f95c61c2c5694999950a1c2c549499593321c2c4ca49e193ca1c2c4f049fd940e1c2c4fe512d871644ae18c83ab070944a636790b8a243098425b847d006a21c643882b0a19f00c401990ce9607015405c4261871e006c58182612241449e63c832aa24b206440d87a10fde446e88d832aa24709dc30b5121859a0b4488fc0552231447612c82cca2371a1c280511981ea02e2887c7ef0a0516d65bd8f1d0919098613085b521d743ac385870d1561098613085b59d42443a130c5b500360a9413045b58b6a445e7c3911395ce407e3858ada9f0f1c343848adc989f20bc626c7e30911311e2ef86d90a0516d615282a100362c0c25b847d0066008c1e5814f222644542da81230e0b264c385898a8b6b11f41e5828d08b616d45698a8b15be17047ae83e5105631343828701188e313c1bd873906fe0f5c37585831f0e1bd451583090d7e1fac26e8abd0d9a407a2dac70b15c62a6c7ae83e5105631343ab85b50a054456507870b1401444e15282a1051a116c386870914062a344c68ad507ca048c7ae8b1910563dac3cd857911da3e1c5164261a21e098401990ca84c317142f685eb04c20f2c6af847ca22313dc0e28582a21f19ec25b8738a21b1b34308510b8dd60c647e1510986f61aa2882c3d1097e11f2581c58f03862c0a00dc01b2209441e0d9856e930314fc4c05105871e125c1684f6b8dd63daa79bcf370a61440e1ca82d4a203026469685090a160f2c0998036a1df12dc24150d5813200dc0a390d49567167c5594abb8796142214fc55b0a922aea00dc01b053d1ece3d98372853f0a7c87750ff8066008c0a650fd905a3d7287dc4dd0fd5134e26980e0a1f313c401b50f782ca14c2877d0ef0cf543d63f78818a1df130c17890eea1e7) (ReplayFast.packedGroup 6 0x1e84524848d06520c9c04d8119048e07fc37c85ec8b6b137c3849117145a29a487183090d760d842aa909b0c9e1f9c3f8871b0f42170c19385b515b144063f087eca0172a2c4f38ac71a622b6a800c1fb03fe03cc05d4f5ba0163d6c54d845f15cd06fe4478d93225a06fc1d5839121720d4c368900102d543ee0108035081543ce0f283baa1e3313487550ef80a20a127e0c6ad0b8a3f02805c4df2015439e12f85f2a1c72a341ef8a68a1a3434451850e18aa215542ac8922a1a3154c2ab8a66a1932aac2ad8a52a18f2aac2af893694931a942e58a0a93cf2b1c26f8aa893b3140455449d793ae2774500854f13d5275e4ec90e10ab6275a4ecc9d90aaa279a518c949124e153c49a49fb898216c2423ca31108e29244fd40dba1e2036a122cf870705009e013824505560382518d0c9218e28c206dc0db2021432654e8aa90a92292a863c53f0aaa295a862c4310c29407e04a802d141528c6533853d157927ee54f854314a127d635a86bb0d6e28c24f7c9ef13f6166c4fa49ef8b3e16744f740db81b60ac280ec385070e025c7c349218abe15142ad8920a0230e447c380371f6306fc5054fa79f4e15342b08a569f4f248c2a4893a9f3326dc72789b49f0f0c7c19080369ee3025404981fe9ecb43bc25344698b8611a2510c6b90d762882647c6ad191d39162008d9b879611f269cc36106ca2462627c6ad0dd60c7c2e586a8989b164c623c3910d5a1bac64744899536117c2444a898b262a22619c225077530c636782770b8a184a604c3ab21712cc62f58f650be52c7e30b861315c7131c2184ae18caa438a568c6ad0caa2582567c3ab111e1b4480e4abb8dd600dc18f90ac9573223c1d5901c95670f2c2404a8f83c20722544c1390a2129662a2855b14b1006e00d8a89151e1b22549c59d15652a3e2c884b709060f5c55d4a89803613a42c58a891576432a544c01b09222a1e2c58fa6950710042844a81958e1c2c5664a7f8d9e17443544a298b42167455e4a279b260e0a50cca0b0d361842505cd73070a0bbc1584a098b26440248dc36106ca246a503c6af0ca216448074a058b422ae24fec549157126ee3cd8815065626ec2f149e58612046c1af8d9b03bd27862e582510bd927263278f4a93870f7428449c18d9a1aa24ddc3dd0232143a4dccadf22822b5a4d7c6cf215926ae2c584e91333017402c850e8d97193c879401b8d96006c1c586eb0ca22c7a4b9c64f21e6120200dc01b21d5240e3f0882d16f629fc24640dd901a1f4a00dc0dd00361944364401b80361aac48186eb0d96258462686fd163d25863758d38803703744b0890301ba006c37587050722257436485950dfe12dc6a284d1090600d4011826312e6271c897824916620f8c4caca770e16299a4b9c7090e1a2b5453489bf04920f8c598495da19e44524aac05d081d254613b91289207074406e86eb0716240c7108b1f0b2d240e48189510e12407a4a8ce45120703744b086cb00360e2c4ae89030dd62554385849309a2388489a8a6712a244ba4aac6cb00362574481849312aa44d24aec90301ba006c4ae8961a1e643ba4aec70d0e121b2456a89bf04921f741f190c68037037400d86c892ab0e2c375849309a238846188a7712a309241f187dc92071bac86786cb0716124c61948f7823a245a365c0dd0d9312dc23f40dd81ba098637290ea83bb0a347ae40dd84c21944329845b219203744ae86510df227fc0ee86c9135e2a22364c64f15c21c2c56841dd8ca626ea06ec45b03ba03743648a2904c2194c32890c90c9e1b2c873482f9812140a365c1dd04c2194c22d882f0e121c2c47b86cb1d42240a4a7c8250fa5240e3278a27159e0c2435f85c322821b8c41590fb157123de327912e905f09840ee80dd0d92116c05081230c9e20bc57186e315aa2b047d88f990fd920be130864f0fcb1c3456a46c984c2194c32890c912e6077413086530ca2193c22d81230fca1b244178ea10e1244ca476c4dd0e3520be3288653105e1b2c3858a872276240c8a0482f8e12194489946c9a20a116c3848a910d96286418486bf0d923a848088f87151d1b2626d84dd0d922a023f2c1230ca2193c3298a930ece2a6c3718a8d15063ec43f886cb0f4244e23eec123224a3f6a3b3c70d151903760ee82610ca61944864876701ba25643848ea112ad15fe887881881bb098406e87090dca194c4e340dd88b6098437c87dd03ba194c32890c90ece444432780dd0de615fc4ce87e51d4227323f2c123188e23b414690fd0f391f7613086530ca243240ee87670c9e270c3848ea113811d9e329845b0ece17043ee83e50fca25544ac86bd228220ac40a85df0c36255c6d386e3129e254418490fa8fcb0f94329845b0fca1c243728c4f13311f96328864f0ca6116c4e487e50dca2732365c319111e0eac3658d9306a91f961f285c1188e186c14688f68fbb194432989aa8ecf193c32989c30e1626e20eec2610ca61944864845b132a20bc0ee89650e123a844b141dd88b6098437c86fb0ca6193c32890c9132a20bc4b089e107ca028424687dd0fca20a43b38f5d051a43140d981dd042e278e37d83be93c3116c417865113ca1c2475089e292c3281c3848ea1140920be4fe89e1141225944b09141105620bc40a87e30dca3dc2504c3e50b82028424687df0fba205441485df0c5a)) (q (ReplayFast.packedGroup 6 0xcd441486e5072226f456382490ada139c56f8a071516117c40189bb06122b3c5154803900220ac318862d051a1c048838d728adb0cd441486e5137a09240138c1d158e170455e84e10ada28ac36286888adb20a43728027183a2b1c55e84e1111e44b414681b315be28a4503856d1516200c22f90fc8d130e4418486890f420c9c1af88fc944f13ac58f45db8d9a1aa40eec5cf2155009e3729117091a0cd441486e5072217040ee80270e1243ac88886d7137e3d6c26f82491d7a289c516402783ba123441480270e123d6a0eec5c1091a0cd441486e507223ebc38490eb222207744df896109be09243458ab9159e28b435d85da9573123455f86b91d7a2ae45164faf8b82123419a88290dca070c013912d2226288426d870921d6176c5164f738ba209c430b4f5b95562dee29f8abe866b0cd43848b7a983b009c60e4c5f8a9a252a5bdcc5f10522dec5014c5f866a20a41c88aab14061ac47d78961129645142ac81dc94330fc4287433590521b9450088290dca0e442468145066a164c474901f143120a63868828944f0eac3688a26905320a4372848d18be2b3c4e1c70b09ce368c2c98a35129a283c57389cd06120d7c2e08249064e1e7440b89c30bc536b640a879b065a0c9c08c8685226a143a62fc39118be327e1d583b698bf1c2c6d686e510523ec41c88c5f141e06cc5618e4f10022b9c27085c1227628d262fc567107235cc2d68ac3141e2b9c4e68a351b26166c27085c104920c24362816f193e1a2462f87a1067e0c9a6d6c6e51b5a2a04013c391203e070c41c8a0b1ae6364c0134dad8e161b942468acd183b13a4889482990522dee1c881450665286612d824f1a5a142a4f4c24f04b600da4f3c6cf04ee173c213861691db20e40f0833290531c34246475785ee0bcc30a448d8dca036c89786e5072209843ab848d15be2b6c4de8a010b82092447686a70d261a9418f8319145625844f48a8b13ce2dec0e1858f0b0e204422d9105105226e4316865b143123b6372848d137a1d5c500824915b6170456f8261072223b44f389e9145644b40d990e5228d27a618486bf0d121e84195811f11fb3fec4a448ed8dca26f41248adb0b8223ac56f8391038627a48968d731072282c5458a2b1b26009c5bd83090d7e2af44768810891b1b9447e89c6815b026c24640278722070c6b98243006a163c7b984ef0b52161c01380ad08f923f613087570dca0e4447e83070d260c644ae91170e1609244b0913307ca2dec40c881b0fde1e8488d8327023e3fec85348fd84c21d5c372895d222e1c2c12488fd1502307451a912d036636b489991231eb536b64478d9312c21a2c6044c1d8dca23f4540870b0eae25741308391183a3fec4a648fd8dca1c2c47e8391203e1d5c0e1858f070a35cc50583ad004227a487190c093d30e440e18d731416090c6c98839203e02b44b080270d2227a488949038da236b23abc6e504c20e443589117138e170489b896115160f948a2911108be1d5c0d98903201544de18986e51f5e445c358826107221c2c8a28acd129a258489b8a9aa28f2584545900b2247448c5bd457f87ca15fc5bd514586260e440e188391afd45063858a7693b313c47e149039002200c40a89028eaf0c4c4f38adb1ae620e414683350c620464415875713b144fe3df872a909719f42f0484384b60cd22edc30906c21c6c42185db10960c9c2ee86e09d7b0c241b08ebca27b156429f893a92c319444b04add8f3a205c4e18fda83bb077456e50f5a1ea2dea85ccc791fb5289e18c8a27217107765648a8d03ba2aaa7d8c39100623ec2194c30906be047c194513b86121b143f551398b263c5a89bc55303b944d61ee85e2927316742cf8938a253170431750c18b1e070c8608584a227163c0e18f7713f727ec2c3509b849231ba3aac7990ea9108e21183da89a7132c269495f92be18b27d2c50121ea3e9260ec30906be307244fc5930386227a6c7c2492225077622f83e52136363c3f681b3105a07746b951238ffe2042890cf210871445687a85e481b71b9406d83131b75444656487091501443e2998535220313142d750f380a60532878c4dd1085438e7cf8f4703f9404606a85b09ddf15745284d9d89e210941ed4c4d898211fa623c4f10d512cc66ea87cc95a340044b9c05703fd036e06d858f188d1f9e260847c81b7036c4ae446986c6244206dc0db037f2a04384870d1591036e56881bf0fce31341c886ad21d6445c89984df08be11a438588fd11fe193c80790e3146a0c244b983dd07fe0fbc06d8f871ae606cc7ad8eef100525ce32789c916621b0c5724469a22e44cc22f8c4d21d6137c1c886ad11d623a456f864f201e438c51583090d7e11a4598907107fe0fbc12890108fcf1c343848c4d15a20e4435690eb222e2a3426f864f12e6403c22f90e3145a0c2435d836116620f743f386d91a0d2cc659885eb036616f46ce8d30a1c70e4489683ab21e517be2e285ee949310ac88644898d9e12222dac64f20e113f632785f2891310ac30b41bf92ba2b4487881bf0e1a2a042da84df0e161c3488b8a770a9e0f7c244910109f916d63869132837f43c456881bf189a16d44f38ac715b62a2c53383df072229247fd90d088d32b5c23489b89493117c27e8eef0fd916d638485b515911f9e1c8909b1b1e1fb43f881b30fc2) (ReplayFast.packedGroup 6 0x195c77b4f7f8caa3dfa053c0e9014d3d0e0738f428383163c0e044138cae104a468c38d11a1406e082901a9ce705e47394e0180c6380279ec2071e79378e16d8de2a2e708148645171809e36928b7c04d011145b61cc8255066145ae2f589e119e945a602d840aa2cf05bc18b8332a2cb03ec71950ed83b61d8c7214aa7a1da293c2ad8aa6a2c706346218b9b02ea31b269dc0ab05a934a63278d3b07360974694516181260264253515f812a02642c34ba19a2a2e828aec1670a6a3fec2994d238d9e09dc0b383589a37348c68d8447175144d65648daca21b05841ac4dc1885e19bc8864db98d321a6c08b44058c9e10148734d3ba26a165432786ad072e19ec69d86ff0bd612842008db91c6e088c1b18dc0a2b71b3c13b8b1e81e303c405d51598b920fd42f551558b1e45528abc64f080e439a8a3c75b0e4120062c791468a7b2004384853ca29f182c3544cab8c9e171c78c8caa9dab193c83885c504ee454412f8ed4a26b453c32786ad072e2ad411280f52269455679880e0a2a712dc26c51518d9e185a8a7c64f0dfa2ad48a6c225077d452e27484ed1b6d45263348671056d2b1e18e8db6948728a45218ac6a28f40247cc80369dfb034c77e514589e20f6a89dc163022d311e3688c4698470dfc0fb4a7b8abe29ea161c29105852e366098b8d18462e02834c417158536861fa84eb0a1d335e334863e995b1b346d048ed9a6a23b2655cfb12169328e04a80971ae52f9e5f38cab057a328a652c64f0bd92ffe66d8ce9057a30125fbc09920d12fa65f48cd717fe0afc6564be997d20aec1608bf697d32fa415e8ca4a26f401c858858491db18544748d5c838307044764ffd89de3ff2862c8e9218944d66dc86fea247395c2c2511b8d9611f2889c29106dd441e55a902d0cf543f602e85eaa1cb193c64350e3846a0ad2468c31306650636468818d02ee2e22868c5af1d1142e608681689b7336e40fe5069879600da5c1d0b9184a41a45c150c981fe0562860c5c70c9e18fc321866b0d9611ea85cd0b91712061c62c50b982e605d45c750ab85de0ada853c62b05310f5e1eb847aa09301ac08890f902dd407e0b58358a0170bdc33b4ffb898a10ca717ce2f13993ec62e3864f1ef6190c11a8d169f5f0c447fe4f998b1e13dc0e08f991f4f1f9c2c34f998b1e246c2c1847d0382357a7bbc69b20923e1a7adc6cf15921aa2777c3c920613a9e32782b51a2e3dea490c9211f4d399e1ac8e4782221aa2717cae7052229126d6c6d11b4134a62f686a50661345e321866d055d30760988036934726942a889a2962f0c5418b803695930c6c5644add80ae3a9a567c9a9137a153c4d94ac9863a00da55cc4bb09b1248e491891f0abe292a491c5590aa2248a55ac4d9097a19ea523c0651a2d290e2cf8ab4948343445188eef15512886546845f15912846521865d148127e636884f3063a1aa24a0c5931a5a00dc099850a9277250449d90c893a305941a949c38d4e0d524a0ca771562153c56f493b8aaa15445344939927225042d0893a9287250c2cd893e8e6f019c39b49b98212042c35449b78c9a1b9c37f4929863a0d5248dc58f0b01244e1858309142123f61188e2e91db13dc2c148298efe1da22abc3ad01c115061c888ed066114f641485410aae14f449f4829954224dc2a58a528a8329742a08928900320a440085570a82296a1b1c02b06c5125624a86fe91d31b343094829953e24d42a58a509003249c29e893c8fbf399c193470182d214d235fc6990a111a261e484348adb0a2428fcfdd050512364f4833081b70f9406d4363803a05347b8435d81aa16ca06dc3e3148d02b62c9850a804f009c06d80ad0dca0d7219ac91b13a20d8c48940ad8e1a02b2183c55f126102b601386e501b644ba013c6e5222e02b42468593066a009c18c83070d4e147c38489bf145a09241b088fc864342e419340ad891a164c2e08335004e0c6418983070d4e1b941c889bd11d623a45008a2b049226ec3ef880110562b7c35f8a070d122a2c2b68ac709c2117c55e862d1372196c38083210ade143c0d983dd015a07fa2b6c3350dca009c1898a010d4e12342c989bd060e170412489bb105623a4475839103863ddc88985870b52116c2b6862d1372196c190448d8a3e123419a802706321a4c18386e50e1243ac4df8a2d12c209241b08a1b1519147e01383130dca257219ac51f0669200e12491271fb5147e386851e86430c8418f86a50d36050c01b86c5885a184228fc51f091a009c18c83130dca270a28fc48d0b2617040138319060e1a9c3728391222620a44cd89b5136e1b142cd84e1107e1fac3f988010a3e3e64401890c90530e443728027060e0c4c18c85c1091a1a9c88988290b2609244dd88010e162a045618d29140e117c89948298b26274c4f986c513f2166c270883f0fd61fcc400851f1c9e2454401c1b30272391a2b6c5930a1e07fc24d90d6804f009c19ac6e5222d009e0138c1d0b260cd441486e50b8215b4384880309ce368c4a59111137e0d9450382491b5a2a34415845f0c620a344478a2d061223f656e8326900715b438485c11052009c60e88fd100626fa47ec6e5111e44b414681b3157e444450384e1151a117c58b8d3090070cd4124856d0b8220a40138c1d0dca28843848abf222228b42708ebc8adb17040138c1d0b26)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9426b86f310f619ec6a3926e92231aac35890df14021ac435590df0ab22442529c70914a5177e6e985de954b1fec2b1870d0ac903d607a84a11e992a8e2288b64949b084486449338de619ea435c86b0dee0efc11188d50d621aac35789d7024646ca46ac6ab0d5e43aa461c98b02462aa243dd26515460382435c307149a05c408c86f50dee10ec04384cf15fa00f403c87211baa49c4461809501263dc44358b2d161a075c68c855110f5230e35586af01c224cc46188d4949b1bdc4f948cd955a233456949478aaa251a4f9c227077d251653188cd14990c1e4f983070db22512551c68b0d2212ec8d349478ab62a8a4a2c6ab0d5e2514221844f089229044a3886b0dee2a941df92650d161bdc3798691034614cc33d8d57076d2cfe35686af1d492a9693286f315ee2be425c8d4d231e03824a3c6ad0d5e020c57b84d5081125163558a670d5e1c2c49d430793e649ac8f082d724e60c1c34586930dee1bcc33d82f105ee0bd41c18947154a2cfc5ad835512892d6e35586b10aa6047c5004b3f8d562bd64a4870b12992a9659d8b3f04622d642288d4716b62bd40c7803d1e3d251e35586af09f643aa4a2c6ab0d5e287c55883a3147524ce93284cf01c10c1e35683070ab215444a3861b12890c1e35686af1266186c1838aa292672a942af8932928f15442ac894692c725f408f8962a3c34784936c1190dea1bdc35786b11ee2218a8f0d26524da4782939d2650d5a1a3c34586af0d2210ac30886170a6a14bc13b82f5099205a4934801f00660384042845909a61042935d26b010e49c6379867b24df0bd4144526b93e649b436c926aa4db1a2c3488429097614ba935c86b13e649948f0486b82321bd437b86ab0d5e1ac47b8886b119d49a634986f702414996345869100d601bc29a4121994604824f9c1190d561abc35886d913e62a7c08f8123127a260c9328087044606c2933c2730511499635586af108d498e3858ae4a4c319c48b2518f8ce219ea4a1c049231d24e649c89431295497e185837385220dca92ec6af073a3c8a92dc6af06b2399c7ff816a9da70084769525980a602fa92bc2590cae17b292ac0f704512a0e2c88a82a26b44d401b4f3f8992130479f4e6d807639b265fc2e505c20b6465f43018602397a929c4e724a31b440b28534a49f1abc374858b0dfd3b6e2c98eda81e3012c0784f9f80aa3e7a926c4e71ee9492e02d8508a4930e8c187836e99af173466b5247820e042c2c152458b26143a921c6691e7d490619d923ca47f025c1789164a4770ef491d8d50a47b0b9c134523b872e0eda4e1c6991385384e2fd82e71c2548e63668f7323a600da866c4b3219948de28c917287d301041e2848707d248d60728076a4670bc415b5231897210da917c277050548b62c88510a45703e422a8ed7005e03841d783bca4532f1460f81d51849489e478888b049222625c4c76f0f2505f69138b8902fe05f45cd4b89a44e2e1c0cb8b88a44f06540c9817b18d94896017840ca44700ec051500da01a2202910c10302b1487e255880ea43b040c0dd41fd872e07f290dc241055d48661bf8f26a42f13048144e65857a399290ac3cf0819484e10b83bca4231144854520f807601d26cdc4b71b35482e0e39053803e482a0c4c189042e304c8298b8ca41b0d2c1de4e4b845e0aec725520b80661032904c03500660c8c73452078c56383a0b9c173240b05f45dd520385b20c0a900c4a11e6947fe32b85eaa3fb04340b54d7b809a35ea8fdc04d029940ee25f83d10871209e2fc903b0efa209c31151f99eae106c8fbc01123eb005c6e651f387961f9a06ec0dd0cc147c6327867aa3df12d433351eda06a0a028f5c4711e9d47a61c58557076d479e0b281aea3cb03b418080769d1b01747468262a3c7088c1cb83bea3c3135c07051df80ba098a8eec66f0c25476e13a80e0a3b32c5c01b812d0665475e30a91d588aa0a228e9c5cf085a185a8e8c13f0a19473e0a28fb887b31a8c2c1858707b21f9a8e5c4c108f5242e353869b0a6524268e5890b0aa224228e6c9b3137a154c48651cb8abe15644d851c98b4606ec3ad8808a38f17ac68b8491195547162e686129db734b4284428d851a3b6a8e1c4b70cd618f28e0c66b0c7d46fe37e850aa37b0e4c78951bb872646e612e8f12a36f11e42c051b58b6a19ec2f684bd0b8e19dc17a8282a3671b9438251b189e614d28d7c4cf0e7145fe2e08817105a45fc2f051ad80ba2fda8d5c28d057e2f9a680c5fd0bf23402859c2db216546a67a391a7897214ba8d2c2ad0542009a6f3c09501f6379a00cc7d5003139b60308e6ca34700f408081d301d606ec8a38074a343084c28b90c8a33f12c481e41298e963754094519d81f201a46e8519b812e0bb4070519989560f1c20c519788a23b7a8cac101040606ea787c44b090e3c3a121c2b3055e090c31e51938b6e082474d4741807a1d028c8c3b50dfd3b361098ecca31f0f0c21e84fb07cd463607a84b7092e02e4011847aa31719342e382590bd942be2c590aea31303b403b51878e4a01d25d3c0e5174d393e0da8e4e9b2f164c6cb518580da01a4144518387f6417a38dc30b0e3546062c58580a2ff44a4123828d059945f6329867aa2f702e416a4f638c9a3d8a8bcc64f22ef0fec7a5517382e645ca66bc64719ad3d9e2c98f66a2eb) (ReplayFast.packedGroup 6 0x4a7e7908d42a53b03ec94e416182c24a7607c81b082c305840d8529b818a032c2548445095612cc5e18bcb013203841788bb70462099494ccdd700f505865d8816502c201ac0b88339019212a49158bc1095612c42598bc3178e2f2c04c80e105ea0bc45da8bb7177208c46f1877703a2361c5d7529787a2350a7e2ce691f8949f60368b0115fe397c0398bb3007208cc02080371cd22efa83cc5fb1791408e258927d178d2e965d28bb5030a41e43e887d51ac61ca4811815b02ba2ebc00280c10422084c04a8073177a2f1c5b882f3233941e65d28bb5030a41e45b880ed088a397c38f874902b6057400a80c9083141e683c84b309622f2c5e382f524f941e681e8bbf00a2115c5e48443233210645e183c121212e960c282db067e2e9483c8bcb0ef237c46b1871f2046056c0ae8baf000a03041088213012a01cc5de8bc716e20bdc8ce4ba585be12cc2fe833f04d21de43be8d630faa2e940ad52958a322f12949c2f501c14a4615d82fe8c4717dc5df9265087e3ef44a78622a51f17dc3158fe7251b14545e2528b80ca1cf46e687db002e119a83bc08f20ed4a160478091176e2f0c25b8fd2a0732f249428bc90bfa12cc5e28bbb0dbe18944108ded1be240e2944c5fd0966385471690398836005c81c4d779aee09a2943cbbf1b3712446cd528588862f12941c06901f24a066ab927f870e2f2293ec4ab178602648ce51cd8ca219ea8e2c57d1b0139ee06085f91bfa1df43de885b0c5218ac5e18e7b1b010dd62fc838705b608ac007800704622edc17782b1056e0ae41bf82ff175e1e44714807716e247145e384b5041e0dd28e2c2ef2339216e1c382db1dd612d45e3885b000e08c45db82ef233a42ec5b8485b8bf20b6c42d8266856717e416d8375011e02340078bb7175e35e4133837f05de0ae43be82b30f7a4186314866086eb0b6c0328dcd0e7641846e3822b046220345d982b9176e19841ba8fb71b2a18a41bd8a0a91b717e446d91c49cf703242d280fb1762080c1048e7a8b4b0f4425f806f0bf2196c1c382db16022bfc7e98bb7046237f46bc87790efa37c415d8d630f7a1c7c5d986610c5244142488bbf1e822dc422a8d431fba16946b4851309de2eec0b88bad22e20cfc07e815a9cfb08541068e7b978e15f45d748db8006003c46d4e4180f62dc2419cbad1fb239ea3e9c7d30e4e39f47de4827978a110c5e44665888a2f122d2cbcb01f211546a184b91a92144c29485f5178e2f1425a8827177a0bac38382150cca20cc40585a50b6e13645d88ea120da068c4914827979603e425c806b1fa62edc1728d430a522f1c25a8bc51a9217d429284551ad22c0457f8bc9070e03841798bb5218a08c42e682670efa1ef4330862b17863eac882810d092245c45df8bb324ca112441348418bfa0f0c25984208403210472040ab873a02ac10050e18272054282ac50b1ece0542520c0f90515248e520892321c215842ad892e86630cc46d48059029136c64ae81230e09316629185271b61315e6f4828a971f315c5c78c970302316262bd0550306066462b4e2781d6389a62ec9c70e122f4638689be979b2f3415f82bb17a12f365e682bd18b9242648491cc926f23dc49b527b8a5a1aa293ccac91f1915ae270856aa4ef0f0c7de500581ca401293ac053029d49ce02d814ea38b0ba43994b3f80ae2cfa4b2c6692389241e2ba81ca91ef241c47b8964a42f1a9431b90a49e3316bc3d180e09827044c0e34b8d81f245ba5c2c4fb087a247a45cc6470cda19ea459c8b30e1622e25becf81072e052a0c4cc13171a06245be8177170915ce78c8408893312642b99216a24700d42074f7189ce2702641c4510bd50e1e64183870126025c36d86d917fd320e1c38c7519053af635d8ebc91a705141cd88cb8b263dc2462c01d005a448c131453f918a14fc2a888d2918b23142a288caa4df394c914c0d901ae19da5ecc65524dd22ae14880990126025c04a80a117ea2f6422f81b51155276e4ed9228a4e309742da526f8b2210048b048a787f63c5a452c8a7114a117c455526d98ea328c01386a51dc1448e1ce889296ff1c2445c495f8126025c73b456b88be257c2b547a38dd2036404c8095224507de049809503ee025c3d18b7e98530afc15e8c2899470e2c6514d3f8cb234fa610c69b0d4a184260ac2770511123e050848e870f0e1c44e485f87160dc21c3c0d7012e02546d38d9f070e1a6c85247a3812e1e8c6108c1502f6217a935c319194546d613f8b938c9e46d25bbc0d70cee47c21c4c097012a0c641c44b75871a0dc25b9cb7517262dcc15d8b7697270af415f8b92a16f1a6c85b5265976617745df4f939b4e23c2770c099012e3b82741c1d504390e1e1b88097012a0e1a5cbc2770c2e1a941aa438787160e1a1c6c097012a0e347c94b9190923a0c8124b7596ea2e441608b968aef19542bb51e18caa17aa842c591080242147bf4f4f806613d40e38f4e9ca7025c04c8ee684a7172c1298f7e9063394c41851a781ee3f7286fc34b0ad93c7e79785329d0b1a4c37b8dd399460dc25adc0ff02b528c62478f1d0bc924463858a3491ab1a14193487b9bda1fda435c0dd083d0c1e46a830710d649b427d8911023e21ec38488d5060e21ac93684fb1222047c43d8551129521ee35586af127a21ec5184b2d80f22c36742919890f7)) (q (ReplayFast.packedGroup 6 0x6040ab8d630e4a199403d4d4195b6384c18e8dad177a0d2c6e78bad006618341a184f31a82045a6d6c31d059e2b6c0198b0115fe0bac1718bcb176e183431b8dad068539ee012802b01f21eda709cadb00623f546e742cf859e373e4108bca97232f1c8128bc2859f12f416b803117220adc1674b9180560b5c0128adb0066007c5808aff1f0e2e4433b8ba58c0a453a5c8c03306d62b6c16b80fd022213dc08a84f3175a120c5d78bc30cee17d43068bc1172216cc5e34adba53e2ed2557c4c30c6a3eaa53acbc503322eea538c6cf04f2184a4d3c0eb032a01d24a7c2e5214d24965e280f9097605745e08269176201a45e48387088603845dc80ef124a0bd41788bb5176e17ec6fe8e2d0f22480a492cbc917822f2c2fb8bb900d203e41c380e1124a466c13f8275176e0b2c5d982bb134d24965e08bcb10b740e45da415d82ba00cc262826900d2216c5d68529245605ba42dc15d01f2008c044826902a606aa0aec4c500d23fec0ae8bb517920e1c07c91da90430b7c5dc415d84d22ec426284310a522eb410285131ff617d403480f910422f2c9418bc9177a0e1c1a080e102ba0bc43a88bb71b9e2f82410c26917622eb4102929c8f7b09a49028bb08f5718e433b42e985d2236a3cac241056d1e062e686390c251dde7ec8b70832f065c5e2474f81de03b45d8826916e1188e6fa87510f56387c5e245a590161f4228fc44f17890ea625a8bb905be03bc3ca9020867b0cf45dd437580de0e1c0708fd305ae0bcc5db8bb51772023c118874f04ce03b4821877d1cf61ef42268eeb177e18ac5e185a51a890d0e263843885fb0bf42fa8d2b059f0b3c5db42fd9772111c1e380cb08361f5439480c3070e2c0457f82d9068601ec5db8039047634ac3058605177606045d68e7f20924422167c2d917710a5e5df83c30c4509a65e2826904fe2ecc14b8bc11776253c5de82cf24762eb2167c33d0a322e945dc429797720b3c25c826904fe2ecc4a78bbd05ba2f241c380f700d203848cd8273176e3ccc15d822f175e0bf43c08296859f2f24134806901ee0b3c5e38387098a03845dc82d723362edc5d6827f06ea2ecc3d382bb0f220bf2167c269129e2ef45d68211059e2f2c175870706ea2eec3d2833d0f6a0ea21bac269129e2ef45e48bbb067a2f140c28e1e859f09a45e4838701ee01a417a82ce84d32f141348bb517920e1c07b806910422efc22484bd06ea2f041e1851f176e3f4c1788bbd1e8e3c1c5e38bad09620d04709451f976a2f241ba8bc10bf609a44108bbf08920e1c034916505ee2ef45dc8aaf0a3e37f45d6877d0faa3d24289816d23fa0ce43bb8bae8a3f0d046e4877d0faa14647a4437588aa03dc1ba8bad0346147a1bac269179220845df844901ee0dd47ee808924ca008c81785ef124a06145dd4375976a0dd413448219792351c5dd86df176a068c5d6833f010e1b944108bc10bf6110c28c8a71142a296c85b8902904309a46a38bb506eb29d45db8aaf177109a65da8bc9070e01a45808aff179617e41ba8051178a351c0b881a3010e2eb45dd833f04d24a6c22187791782358c6a690a909720f2436690c50a261a8c352815b01fa42b2134cbc517922ed45e585f905d209a21bacbc9176a2f2c2fc82e9177e2f14224826997722eec36f8625104237c43eb924104ce09a45de83750c52216a557c23105b62f240b881a3175a2eec19f82650ef21ea470f494f97760bcc07b806917920e1c55780e1178212f41c38069179617dc7a384b7178e2f145e186df088614548cc894f0c492abe03480f7070e0bcc3db4aa79dc6057253ac4c701ee01a404b90bc8e9f0e1c2fd85f917823ad45e542698186038c0348dfd04d22edc04b8bbb06760cfc5de8bad1fa63bd425c8bcb20722f02135c36d0379003e10880630682003c70b8e251c5a004c135400f801a003c3a7465f979612cc2578bc117862f1466b842b220a41b4750893b0cbe2a9c53a8adb0a9e2aba955c205040e2eb41a58bbca55303e45b84e47821e391a720c17102f605a45d6430185b20aec1804d4185e62c0457f8031022635043548dad0d9a09f26a0c0fd006600c40a980950a260bcc0368b0115fe181413e833925522eec5db92ab02b61d446b18dff0e4a39046a08d5701c6480c5dc4e41812a131c21980e1087602140718e40a5572eb40c28bc4a5530d14179823b06fe0adc31b8ffd1b5a36da20fcded0e92107c19c834b175a2eec0c0815c883f34bc6958bc10bea199420f52a781f62ec2749ce9317754a9631482b6a53b144c94e929b254717e45e4529d8ef2358c94c815ca5370ba41349299867e2eea949c36b03a2071a514c70914513b1e10382dd101d375e04782e31c2d05860358171067212a40b08b71178a4a746eb8bc1095612cc94d8bc317962ed404c92929baf01ac0b28161253a2dc406284a902e20ce46eb903b1d8e10e45e18bbf005e2f242578e5b01c22f2c38f82f505e237c45da8dc9176d375e035816103622f145b880c502e20ce494c8bcb095e375c5e152998bea48fc3068bb7176a2f245f0844f2531375e19c817102ca375c5e384a90b61375e06280cb096a12c45e58bc107a240ec6ae8d430bea18342288b71176a2f245df8e5b1bae09a294fc2db177105860b28b0115fe068c0b08bbd068e0d3c94f8bc109664a8681182f71795) (ReplayFast.packedGroup 6 0x14ac5e18635069e202c3548637242e2edc19c8167046237243ba8e2d1c321f6470b829d036e0d0a1a7c41b15fe2c04086810f022209ac5de86230a562f0c015802501c2038c5d780c301fa0d3c1d9836b17720c0c3c7875b204a1e4c5e3463595fe2c04086810f022209ac5de86230a562f0c2fa86030b4e2f02295c6350c7214ac35446238056009420d80e104d62ef4088810f00662c0457f900b0bea180c5e085a71786135423e45a78056009420d80e101c60d445da810d175e030c25582cf859e209c8fc446780ca02341078e03019a0ce43af83b306d640921a1c6290b9a119c1a183c7178114ae1a790a48837134c20d8bb7095203541358bbd06a22ed40868baf018600ac25c8ef509762f045e58bc70bfa083c83b44d389a62dc40768bb889a709a45d880ef1771106e0868baf1d6a12dc0868baf011a030c2548351176a0194066875f0e7a1f6c2698bcb1c2e385407e8031178614ac15b836b204a2f1c2628bc10bfa0f1c413841a8a572f0c254808d0186019439e87db1c2e38a43148f7b0a5615a4709452b895200cc00f846708ca0f1c1e2848517822efc206843b08a62dc453a807a89a712a407e8031098e13242618bc1178e2f0c2b49025078e2b6a135c351176a01940868baf011a043c06180fd00620e7c10684d30b4a188c3af826b0952131c26484c30e7a2f045e38bc30fb615a481283c706da169c233426b8c461d7c26985a5021a2ebc106839f06a22ed40468111021e030c0188b0115fe09ac2fa8603178214b45db85890a5618a431c8bc7178612c42b4928a8a5b083406180fd006608c41b690771bfa06f425587750ace2f0c70c84830c520a72295c5890c6e1aa436685b084d700ac01280e10c461d7c26985a5021a2ebc106839f06a22ed4088810f01fa00cc018880b0a5a14ac5e18aaf0b12356c5db856704d514ae01984d30a5a199c5e085a5021a2ebc04680c3041a0d445da8065021e0444015802501c2202c39e87db078e19dc0328b0115fe18a423385670a561aa431b88fc8a5714ac2d9452d89a616940868baf011a030c1068351176a0194019810f022200ac01280e110161cf43ed86230ebe0e7c07e803116022bfc5e38e09178615a4812836d176e162431b86290d52119c1e38bc10a5a0d0a704cbaf155e120c23e858d0b052abe03286290c7223f647e8bb690172c0457f880b178e12c42568bc1178625ee1a18aaf24f5202e5808aff0cce2f0440584ab1785202e26a897b0d521e4e29585b08ccf14a41a1462389a6030c2d2879306062ee22d2c0250056038c71944d3821a2ebc1a88bb5004a00ac5e584d301c6038425c84bb096e2f045e38bc30ad24a342d245a78c5216245db45a59fca16942d344d3979604345d7820d06a22ed4032808d0186199c3c280cd1c2e202c70a86230a26134c5e085fd23ea1082269c513021a2ebc0198025005614a45e385a70ace15a45e18f1b09a614da311c10d175e0234061820d06a22ed403287850e7620347048bc725461c1c06191ef0c52188a704c351176a04345d7808d041a1e140198f11178217f46a0d0a317751e16087810d096a12cc2578bc717822f0c6c2903a8ccf2f2c1a88bb500ca04342fa87850d2e1b343118667095212d455bc5b1178d199e31485f517962ebc106839f011a030c019801f004a00c439d880d0cce1c1c5e385b109823cfc32286fb0c9a40741574623821a2ebc106839f06a22ed4032810f018600c431147858bea2f2c0868baf041a0e7c1a88bb500ca044408780c300622c0457f86a90b9a188e2c48bb704620db4311829d0c562f0c83b810f021a00cc012802b095212d4259847d178e2f042698d851dad188e04680c301fa1e1470c875f0e6a06f425984af0ace2f046c08bc28b130adc81f82b086a30d445e0862306962ef40b3810d175e0444012802b1a82038c07084b7097a12ec5e1858917962f1c2b48707251a2ada6a0c10d175e188c19c834b177a0d445e08d4117960094015916524193506033820d011a030c012802b006212cc39d87bb1bfe350407080fb17622ee470483a705723a8c1b582af176d350610680c3097639645e34ba58bee2f221a8c623021e04445808aff06a21aa40b380330c0e3aea311c111021e00c45808aff04fa188c5e088218c0e183c354462395fe2c04088810f006209f45d28bcb0bea04345d780c30c4620846a08b709d6b083c709c4bb178d350625980fd006212dc25d8bc3178e2f241e38569088e106c94787cd176e1d6c3ec902515b7119c1b592a490432f2c2598067011a09a45d88bb9040603bc39d87159bfe388a311c02500560384954802b004a03840718aff16020444087803104fa2e945e584b30bea04345d7808d0186188c33287148c4700ac01280e1059f080c95340c380622c0457f82d715b620845e5862304fa030c5d6810f02222e92061c02b05ae00941678821179600c456d862304fa19cc0708d411782031c07e80c301f22dc46e7817b254d373e94a815882bf4a540af40c380560b5c01282cf10422f2c0188adb0c4609f433980e1179235045e080c31ac61c946d6c0fb01f22ec45b8817b088e01ea311c31d067220845e58d4117820b3c56d80c7018603f45808aff17720b6416e8bb7177a18dc1a5834d0d522eb45dd8115175e36b45b8826917622f240b986229b5b))) (q (q (ReplayFast.packedGroup 6 0x3f47ec87ce867b3d5c8fb8420819b09ac5d6833d019a4a645da433d97720cf40668bb502b62f041358bad004a00ac1a884a92046038407d8b71106a2ec21a8cbb90e9e14aa19ec74f067a2f2c0668bb504d606cc6dc8bad0416056c5e080c301fa037c17b82f1177a2edc1a0836d06a214ac0de84b10ace2f1c8d885b2867b03345da826b175a082c0ad8bc1018617f4259835d17721d3c19e83410e662ef21aec15b178203345da85fd04d62eb41ae929902bd0d761358bad019a2ed494c833d82b62f04259826b175a082c061808d019a2ed42fe8e0282bf056c5e0826b175a03f4012802b01c6038425d84b7178e3d145e140cd89a606cc066835d04d62eb40af82f3177a0cf4295415f811a09ac5d6820b018606cc066835d02b62f0407e803104fa0ce40af435d82b62f041358025005600c425484b309622f2c5e382f504fa038418e811709ee13cc1ae40cd836609ac0ad841b03660334179860704d62eb4105815b178203f4012802b097a45945e480e1176236b407c871f16e21d240bd8dce8c0f056c13585a5083514ae0ad8bc104d62eb4046820b01fa030c0afd2951c4903365de81b302b609ac012802b08360bd406684a901c203ec9098bb0819b09ac0ad81b308360bd42d28bad041602345e08063018603f40668d630a5a057a20dcdb918421844351811682b7056c20d852d1779106e1358bad00c6106c57f8b010c461d7c5da8775175e082c061808d0eee1cec40687350eb618345e582750c1e181c2fa815b067203f4019801f004a00ac01883b306d63e1c737882109ee06f4330852b0c5236042d98b908eef188c3af8bb504ea009401580e30f6d1dd6089811510411d7e1358bad2532056a399c2ef17722edc3a790768837056c1358bad08361b7e19e8bbc8837106c5b884a90c4600cc012802b01f203847e982f70cbe350a20dc26b1fb21b7c062841b00f51b7e25480fd019209ac5d6871f0e9205642898bc50a2e2ada333ce231795188e1358bad01fa00cc25c84390866144c22a8b711fb2188c06480c502b2376431a4623806612e4219845516e211445df804104d63f6421d84390a262eb407e8623178e084c0ac8d630e4a01e2311cbb9006612e4219845516e22f241358bad004a00ac3a78623040a08445d88bbd01f6355c1ba8bca8c4700cc25c8433087610e4289826b175a030c07e862302b21f3c6b18003230d188e1358fd88b4f169c5d6415b897209ac5d680c30066007c31184310866144c2fa815b16e209a473d80f917620224102827502e22a9c5da415b97721d3c0198623086209ac5e28fd902b6358c3928ed11791188e135843b0c46358c392845516e22ee47ec874f00f518d62288fd91792396c5df4625a312001c132462384d62eb40198b0115fe18945de8623019208141058bb1175e09a4089811516e2056c21c860301f60b3c5e5415b84d62eb407e85131fb2056a311c26b175a03f4311462584d62eb407e82110c47055c2d3c7bd0eed14b6135833d175914ae26284bf178e15a45e144679fb201ea1a8c75d1c5a08c4159c34104c909ae06180fd00662c0457f810d021e04445d7808d04d60d441598bcb05ee0bc417a8bb9177a2edc5da874f06da019429584671782199c5e3897b178640942568dea88cf09ac1598bcb05ea2ed423382f1176e08c4061907904cd119e13582b317960bd45da8065021a2ebc17b8bbd05e22edc1b6823117721d3c1a880df011a030c07e80330eea38b470c875b1c2e0a740de84ab0c52119a295c26b05662f2c17a8bb505e22edc1188bb90e9e0bdc5de80df021a2ebc088810f01862c0457f85f50c062f04296877b04cd0ace1598bb888cf159c2418bc285670acc5da846716e201840868baf04d61d3c1a8808d018609d43c2873b1bfe147e3a78e2288cf04345d7826b05662ed41798bbd05da2edc1b6874f1c9609fc5d942b386a209ac0868baf011a030c1598bc7096a4a8c3a79077176e0bbc6a08bbc8837147c5e442e985d22f22159c033056612cc2578785178a2f045e185f50a523b5c8cb929708762efc5b88bc91e821c9c41286250dbe2eea159c0650e9e0d440868baf011a030c39d8dff05662ef420d8b7104d243745d8441b86a201940868baf011a030c70b826b01be00cc20d8bc10cca4a2220dc529087210c42fa843b0e650ace3a782b317910d4613580df01a604345d780c3004a00ac06080c9041e080c1068bc717622ef46ab826905e62f2c5b88bb5059e2f041a1c66521990b3e1ba8bc884d70094015841b01c24a9c1678bc106862f2c13584b5178e0d3e29490b084d704345d7820306a22ed41a18bcb25460d445da8065021a2ebc04680c30056009420d80e101c61cec40680cd0ebe0d3c5e18343179609ac5de80fd0066380c19c83b306d606f42b3906109050b3e1a18bcb0056009420d80e101c60d445da810d175e030c2fe84b3059d0d3e1a18bcb095e00ac012841b01c2038c1358bbd06a22ed4032810d175e023408780c301fa0d3c5e0846702ce36141d98bc706d6083c6f5902488cf0d3c5e08343179612bc015802508360384071826b177a0d445da810d175e030c07e8033087217d42338ab6869f0d0c5e58351176a17f42d343438056009420d80e101c609ac5de8351176a01940868baf011a044408780c300662c0457f86230c52) (ReplayFast.packedGroup 6 0x9a41328bc084d301b425c927f01c109960328b710cca01b45e48bb90e9e01945b8838701c212f45e587150fa508b616c9290843f199438741979c822ec20aec4470e1d01965dc8bc9070e01a43a780f9043e12e422a80e105ae09945e5822d04fe3f745da8bbb02e201942fc819702ba388c5e387911bfe12d47168f550e7508b65e4826517960e1c03480f9043e12e40708269176608b45da82f3077908b65e482d70e9e09a45d885f9045a099c6bc8e2d05761e445db90dd05de2ef2132cbc9070e01a407c821f0972038417a828304d22ec45e4838700d203e410f84b901c20bdc5de820705ea2ed41788bb704620b5c22a80111fba2eec0b8833b1e0a09946f18baf0ef207443dc822186a2071a10fc0f90e9e2f241c38269176201a40088bc108360ea41108bcb097a038417a82f105ee2ed45db8bbd011e08c46fe820720861de425584b10ede2f0c5e3821f03a2361c5d78f05177508861d48bc1179209a45d882df08420a5c6a3845702e224945e38209074e2e24110442184fe216a1d4cbc108361d3c5e483a902e2351c5df843f078610845e58e230f963ef2210cbc902e2351c5df843f083603e41c38069097a038417a82f1176a2edc6fe877d0faa3d242a38bc4883703e45e4838700d217ec2fb8bb517960bd471943a997820ea45d680f917920e1c03484210836023c04888f3176e2f0c25b80e123360bc430a442181f22f241c38069002212a425884b301c22f1c5e582f505e224945da8bb70876021c22b8dfd02d62efc3be85130faa3d2220dc2691762106c5de82dd00ce1d3c763878d074d106e03380f90e9e2f241c38269176201a49428ef517960b7c25983a70f1e1e343ec880f0412080c5e38baf1a9612ec85085671fa62f0c4278bb6875309a41de8bbb04d22ec410280f90e9e2f24034928507522ed494f85fb067e40e49508e02875301a407c928517920e1c1348bb105e646740708bc7097a0ea45e543a78e9e0c0a110c74f0441065e1348bb104122f1c0cb892486bb0cf45e4435186d60e9a0fbcbb924260d44955821706721d3c038801106960d341a28bad034e38346ff835d176e07dc93e871f0e4a1d243b78df51c4e42645d7435d8e9e480a1a8c19317750cf619e8bba86030c045db433d867a1c943d4807101a6066462b83391c3d0cf6071826b9776066403d41a985b61d3c0088e291c5a01ec31281711e2a3f620afcbad042220ca0adc06d0e4e37fc1c380e105ea2ee428f8bca819b16dc11040c396e2031406480cb018601b47498bb4818749fc5d88bb924262ec45b880cd176a12a406180e102a62c0457f85b11c62056c8508bc309562f043068c5904fa2f140d48f9509ae369c491415b895216c428980c302f603140088fcd175e056c1b588370766358c1a2834d0e4a49f2066c0c3106a41f419c8bbd07660dac0668fcd175e056e06484a90b6238c42898567183220da066c4a901c22c0457f837d21422f0c2558bc10b6238c429185270aea180c354900f0c6640b2061c2f505ee2ed483e8bbc8023056c5e080cd175e004425884ab178e42845e1401184d62eb406180fd004a00ac0088bc706ba0d440af8bcb0836132407080fb01f22ec45dc8b7102f6425a0b9d0790679057e0ad8bc102e62ed42fe8011178e0d440af835d04d62eb4061802500560cf41028f4717610d461ae8173176a056c5e0826b175a030c1a884d308422f2c2fe800f177a0bbc5db8dfd0efa1f547f28841178635145df442186ba05cc5da826b175a030c07e82f705e22ef45db821106823a1a1a8c35d02e62ed40088bc7019a2ebc1358bad018603f42be8bc30122134c1a88bcb05ee2ef41088e7886a3134c0668baf00222f1c2be8bc30ace0d740b98bb502b62f041358bad018617f40078fe7177a18ac1778bb682e700445e3817305da2edc17a8bcb011e030c5dc874f04d62eb403182f3177a084439e87db0842037c07e835117623a042954421819a2ebc0ad8bc10ace15f44278bc286a309ac5d6815b17824a541348b7102e62ee43a7826b175a0bcc5de821105da2edc04780c306a10d760ad8bc104d64a545d6417380222f1c0af815b178209ac5d6802500563d1c25d8bb101c2081407c8b7102f64a540088bc7019a2ebc0ad8bc104d62eb406180fd0f9e1cdc048844117862efc2be8d4482bf009401580e31ba1004626980cd175e14b4008833900620d745da82f304fa3d645db808f0bea09ac5d6821302b62f0428d8063018603f401287cf0e7a1f544248bc302e6379c5d8401186ba2ed429682f304d62eb4109815b1782146c0668baf022a044c06180fd00622c0457f8ecd0ea61f540af8e25011e02440088bb7178610841bf85f5112e09f431d834d0d51057e0ad8bc10b4a057a296c4d30a59057e5e58ba502bd14b65de815b178203f41358bad0a5a3b343a987d50e9a0d745da82130a3603345d7811300c6030c0188e251bae00445db842105da17d420d827d17963e3438388d886bb0d745dc441b819a2ebc0198031011e02445db841b178514ae0b987ce86bb09ac5d6821302b62f0428d835d16e209a45d890831791120e2fe833c86bb1d3c1358bad0426056c5e0851b019a2ebc061803300620cf42fe8bcb06ba023c0488bb717860bc420dc4c30c720adc0e2848286bb09ac5d680c30426056c5e0851b06a3)) (q (ReplayFast.packedGroup 6 0x240718d2f0ccd00a6001833900522ed40648017175a0024071806516e23f646ed402980124a9c03281f716e1003600b8bad0012019425984b101f62f2c0618bc6800700a40668002800b03ec0044003801a000c5da806f1772005c5d6800901c601945b880611bf600e40028041007e38045df8bb306720342037c00900222c0457f808f012202345db8bc3175e08ec1bf8fe11f6e225c6db864d0af246440554003802e01945b88fd90012038c5dc87230012038c0328b7100e60334001806e819b002400b8bad040a4a9a037cbb9002e2eb400480e301aa01945b88061101e385c6fd8a470e3e38b4003851300f6099c21d84170bea10dc5e0400d97720024071806516e2018400b8bad177a08440068e170e9a203c3b480cd176a0d0403740cd819a005c5d68bbd042201945b880610012038c006880f0e3e056c5df8157007200fc5d980d18466002406980d1019e01945b8801104fa17d401b8bf707922f0c5e08e051791055e0668017175a2ef4108806516e2018400480e3001a00440ab8dfa82b701945b8804102b500360668bbd002e2eb40328b71000600340ad871f0e922eec0c08f2c82b70024071806516e20044039815781f6065a066cbbd177203340468baf001a0ce400b8bad042200240328b71002203ec5d8817b02ae39243a881d10f760882066c339002e2eb4108800901c601945b88061101e385c3b4874d00df005c5d682110012038c0328b7100c2004407d8bb117720d6c79e8baf2526389a014c5a7002f2f140328b71002e113c5e4401780ca2dc45dc8029176a06a43b6806f002e2f042948bc7178a01945b8800901c603ec5d881950412033200bcbb900522ed416d806f0a26056c38f8ded1be2209c83c8267002e10720adc06516e200240718bc5088a09aa014c15b178201945b8802900122f24223815d067a2f120aec01104ee05a20adc06516e200440148169069201bc368800901aa2c0457f85251e422f14410843308760d72037c01102d600a6004806501f606c2007c3c9086100260148009178201bc5dc815b176a0b6c0328b710e9e018425c800f17920e1c07082f1176e023c0ae8e1720ee38a42fa8f411a9a2efa0aec00f00122f0403784b917920e1c07082f702b9003e5e4800f17862f2c0048bc1097200a45dc815b176a0b6c0328b710e9e01841ba889102bb2ef425c8211042a2eb45e385290b61003e5e5802900122f045dc815b176a0b6c0328b710e9e05745de800f20763e8421d8bc902be236c2948215178d003e0ad8009178201bc7038bb91796057417c8bbd00522ed416d806516e21d3c00885f5001e10ec215815f02de0ba43678e7d0f023602007c15b00122f045dc8bcb02ba2ef40148bb505b601945b8874f1aba144c0078bad0a522f145e382151792113c46d415d80122f0425c802900ca0b3c5b8402980122f040378bb902b62ed416d806516e21d3c254802902be3f645de8fd3176e05740b08bcb1a9a2efc02080730e3e2f246f885f91bf905860048bc100de05745e584af178612a45dc815b176a0b6c3a7806516e200a40af8bbd1fa62edc2fa865f1bfa35746f8871f0c6905760ae8bc71772056c5da82db0e9e01945b8802902be2ef40048bc100de4a020aecbb902b62ed416d874f00ca2dc4014815f177a00245e0806f096a12b45e58bc305ee381a014c009178201bc0328b711772056c5da801116022bfc014816902d60ce42928529178a2f1c25a84ad17962f0c5e4927f07a2381c22782f1176e37246f8871f23123d0401c8bbf159226bc6a6402980122f04037806516e22ee40ad8bb50e9e00440b8816102de14a45e28bc7096a12b45e58bc3179249fc703844f00f63bd4178871f177a2edc6f88dc906762eea004c01102ba032401480090a2605ac0b0816e82bb056c5da907917720b6c0328b710e9e087a004c02900d605742558009178505765dc815b176a0b6c3a78172801301945b88e070cca2ee40ad8bb505b601945b8874f219a2f2c5e482f10bf62edc6fe877d1be21f5438f841d00124622014c4151772056c5da82db00ca2dc43a78bad005217d41168bcb179212f41c3844702ba12c45e3929504ca2ef46ab85b120de41fa132c341247a1de46f88d630e3e3ed40029188845b01945b88bb902b62ed416d874f068500a65d68bb902b62ed416d806516e21d3c0308029179617f4259848311e63734701880f000e055483d4029975a2ee40ad8bb505b601945b8874f179217ec22388f3216638146c48bc3178e030c0148bb71bfa37c438f8466805348fc31c8029116a13443f3415b84ca2ee40ad82d705ea2f2c1768bb705e62ef413480df0e9e08b414b878d24050a5e047874f00ca2dc4030877f0f7e1f5c4078663042a08341d28bc7175e16bc14e90a10ace005c42b8bc2845b0bd45e582ed176e01945b8874f09662f042288bc9177e08b47a0426980ca2dc43a7843b0c5218ac5e18d9b177e010403b822d8e4e37fc901415b84ca0bb45db82f517962ee43a7806516e22f240ad8bb31d3208b4314862b0f222f0c7148d9b1e822efa0adcbb904ca2f240ad806516e20bd45e5874f04ea3e845e08e23088e37fc3e9415b84662ee40328b7104ca0bb45db82f51796037c06b806d00222f0c315815b1e822efc02e803707920f3c5e08645088e17dc13a8a6e84cb) (ReplayFast.packedGroup 6 0x46625c8cd650f252e3e01e80eb030e01ca5c4c39904aa0cda493c5131242299c2a38926970f25ec6ba91989703248449e8a5b0aba2af25b8c69b0d4a184a580c6fb0cf5104e37d841295ff2a0c3518f7e8feb150c270859b0fe92b6e18e8e8a8827096485a84130cf519965ed880488270e7437d82591dee104c3324ac789ce1424929924d07923fea53dc4e71f06494c53a83c90a1127b656480370baa3ffa4bfc01d2449130e261847a8ccb03d4332493781260b2a47bc8f7126e25fc08d89ec822f059c08b49eb9ff641ba4b1c24d04ae00da48acd8b24e524164828963023a046c4f54905926a2414091891485cf156453d42e385ce0b8c65c4ab78a062f6c3194aaf97b60caa553c69b0d261a843538794953f043c0b74a9d8d4a1a6c35086a70482225c9198612944b071c2c346b58d761ad45124a8f8e162b0a53fca43159929d6097813d006d1ee610187b894df03ec74f4781842a1e022d9c2030b651056020841485670b9c1594a618d5e3dc252fc46d1e9d29560748e64948f0e5c6194a1981da01ea4e8c647238520ce0188832935f0e5c69d497b895641921a8c68f06a10a5e3668296925f164450c4925834235ea47ec0e5241d23ce01d923491b71b348e948d982f2468246ac515233d22d60e9919490f7194c88148798b163db21aec1eb06b9216e3248f08909f191c921484980d245c2420c0ff1ce520de18e8e66906b191c68b4833803e3e622a0c3130a81209e00f8eb0904b1ac47d748138dd23ff2406c31b14fd202e1e483d30a1d1fe652a8a610b3e297a3efc63d0c86131c85e47db81e63d323ebc45109451f4e81390891a311f2e2738da3230207223dec0f321391eee02c8da48f73039c74147b7828e052c02d8a868f27082c9104785857a488a1e6c05108ae351c90084a115ba09642068409079a3d9a3c0c2eb1cb11df621f92768d2f1a6480b43518d2e1a9434e83508ef7050c09981dc8ef30f246fc47778ca649723bac39722991986330917c8e1f1c3c6c647738366161a3afc13d07fa14323aac3ed0a111d4613b83528e9f10ac39ec6cd09ce14ba39ac6591ed51cce2048c4a8e473b544e4471588022722387c8730fd91c1e09185028dbf448c13146c58bc231e431946678d9a14d2332c2d505960e3c91946638ca609642da90b50e724472330c4bd072a0edc1df80fb1d5d197e2e38d2907f30fe482f463b8b2214222bac575179a2f3a31ac535020a1c020cdc155033518ce185832a8c4b0a04311c2f304f9183e1d583191ef9181e1d189a08c070924409879911aa17822fec3e50b45173e0c58ec88b67061c8d145a78d4a0c7418d8cf520bd169611685d71b3200840a345a386161f7a2bbc61b20ad15d604d8bcd18b60b04632452d9e4210c2295c031006a43ec2bb840e8a4f050409881dc8a47016c778451f81e602f2269c1231135120e0d1835288cf158c3fb87f91bda1db420c80c9018a0872223c4b10b6e145420c887b0ac510863e687210832031403a441f896e11ea20dc4ad0b6e168a20ac44b232638ac4d343bb82021d021d4c3e51f490e9e08590f8874b089c6d7437f84e60ebc4e8436f8c5e21e41b743758bd63c242e48f6486db014c88c435d81e60d6e02980b88337046c1af819b0eaa31221a8cf2108690d0e5218ade8683192c833405f8ca6017a19ec4e709d6456a19dc6e71f450c068b589e11ede33d487342fd8cda3be217cc403213d0bb61c9833685d30e4c8de80591b510b3e21582770c290a76278842d0a690a5e2e786c4851b0c44481426b99ee33741b68c8c84d3013c1314265885636aa11dc39904aa3c4a116c0330046051a0ebc8c903ae15642af8a9c80db026403682f52261088625b849708fd087e04c84c101c100260048c0317da0aec5fd41f78df60eda0ebc8c9157a23242a98a9e8353041c0e441918322252449a853b1279065e18c8ac6802f458c00b8197182e063c5c34197830605e45c04191832244f449741918aa21dca0c6cd6b0b61061634c86a706ad05f61cb838b038d05ee04582d9057a371a0b9c6471ef6485431e416182fa2e3a0afc30b0492497c14882c503ae0caa0aec4e71505056e091904b0a05055e1fb922c81a30fec28686a320bd033634b86991b21032e3d6828c81870e6c7b440ab8c9a0aa4321406f88e23c2a032c107151d00fe1c886eb0d5e3c8a01cc6a50d2e0d52014c65704b241c200bc18d030a06640c8401180d22502006c397077500260048cd9057e32ba004c2c1057a329a002c3931b51000e00b8bad00221b7c008833900522ed400b8bad00ca2dc40028bb102f6000c065800901c62ee416f82d9001a2f2c5db8bc1179234ac17e85f50c162f0c79c9047250d00460148bb5002e2eb40328b71000a2ec40bd80030012038c0088bb905b20b740068bb7177a2f045e4823b088e01ec01c871f1d5a2eba01cc37f1fc23edc6db858f015500a694f8002801b000c16e8bbd05b22edc16f8bcb05b62ed406580c7002e2eb400480e301aa033c0328b7100222c0457f860d1a5e0d141a68bbb22420604289927d083e1c7a001c00901f601945d88289002e2eb40328b7102f62ee40148003001a2f0400480e300722ecc1198fd517922f2c28f8bc50f22113c7554039802e2eb40328b7102f62ee400480e31cbe0c043938dff177200a4001800d1782))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406c1a94e8396e2051a320c1f70cf5090e121864094cb39541de4a5994b22992740cbe9241642ba73ec4e90b16289408385869cf719bc21786109cf30e1c8c780e09ce70ebc4094e6f8d5e1aa4377850a9ccf1abc37484e90d5138ce357890f1bcd204e26784d701c11dee2c086f50d51199e02982d487630ec407046058b261a8c3bd850a8693183430286670692204c7184b71a496142a4f3c6cf070e09dc4f388db16e238cc3308283182a013c564826306aa0d642e88f73075e317c244842f01c2469c6ef8c211d85399637c867a98bf1a8c2929150972f017487749e784ee1b3c1c38661245e305402789e716e22e5c8d3901504c52dc660a922f009e09dc36783871aae2dc404181dd075e477407049e7809e09dc36789e7010e38cc5cb8262927f317c55f855f127d317e2a28c5e935713a44d54b9780620c6c80f452d897214b25b8c2770d9e0e1c1aa8b9716e2131c33880e10106305272fc3871cb70594043837f074a479c07084291b0a43da72cc26f0511392e18c83ab20d644b24f6c6e713d9392679084589c8f0eac8274e4187da29d26abc31d2219009636790db07360c441c38fb9004a3c4c13b8d5706b2236c0b549ab8d5e1ba44d58ec292a30eac4a8498f8e12263a719c311000a149c08283589c4b20dc80f448984ee1222557c4dd02462abc27f49c1874a0382293c9e9237904d646883131afe093c12d8d7b0d621bac1d389c10bb6149c2e68135025a38924e0c3a71381389e27885da9c4b0c4c1c58d7f04b620e44688e23820e0522122c5570489365e33a8994994f19ec3288e5494af3fdc80a8dbd045119d63848e508b3b1fe42ce85a114ad19ce339867501c1279605081b513c915c614885708f63090415a46318b821ebc3d888150f1220b42f182c5090e18c23b9c45b0ee51ece3578d968ae3117c27081b50f6615c22a3c7770d5e164c1c88ca6833708642a3819a9c3f139c2ed4e19921e142a709d2470f6d38361488f5c9c13164c7ca850b09da381e6db81fe9c0b2eac0c08c729c074824206490184ee236c6f340b5873a02d219ec6a306791a1608e89008af7178c342857a985346146144c03a30a300a5e4d1851791305e8c28c16979b46145e64bfba30a2fea5edd18517b52f1e8c28bc6978746145e14c33a30a30ca53dd18514f527b68c289ec8f7746143dd4963a30a258a53ad18514e91f7e8c287de8ef746143bd4a6fa30a29ba330d1850cc1169e8c285a6843f461410f452ba30a14aa1d3d185074d07768c281dc8bb746142ed4527a30a149a17ed18505f938068c28e069bfb46147e24dfba30a46b26fcd1851d5d37ae8c292789bcf46147ad4de3a30a3dba6edd1851e3137668c28eda9baf461491c4dd1a30a4982122d1850489373e8c291649b9b46146f34dc7a30a46a26dcd18523d136be8c291d8860346141804801a30a20026d6d18522a92fde8c28bf68aaf46142ab4941a30a250258bd185162d2b268c28ac893d346144f44da5a30a3e1a55dd185157528268c28a089b23461486a4d8da30a42b267ad18519e936268c28fd29b0f46147a84d85a30a3d1a6abd1851d9534b68c28d5681c346140704037a30a00da487d1851a590476091811d121d35ee189916c9af31ac41cd833a9aeb3c9c2c248058d620c4429647ed8492048c40287ed0fe2205c3d0832b065a1a147f84d5b8246199431940b58cb202d41694d419ace0efa5ebc1b501422f5a69ec70d14c517c620385f10a1d34ee2c6847100de48642c240db94a2036c5354d2fa30a2f348db80369a5718243544d178b1621941ec8609a30a1822246d18509192e062c68e96924f249c5c04b7d8df62df2687c58d08e2192c7bc85851a7a13dc0e34d0187e218ea60ec35d03d6051c759814a828346140a08c1c99ef04140b54cd99c8e05aa657c6511781030e0a280c30d4e142a653c33b004d31963288f8097d3162c7c84b7396e62fa40c1857498b7159c23d4c598ace06ea624c0c100e930fe6ec879290e71fb42df8872979f05141cd92450d4e0cca4b9c5191991206e1f190f08f170fec42d415f80b625ca035c81110361eb43c587a102bd01a61c9813f1b5201a45ba8bce80d301a403581ac979f04fc7d686a70a16164437c8393187e2f3c6244c4f8c7a190c178921a98970bbc5534c49877e089c55a4c478e1228fa5e7c75f23b20fb45e74c3f862a3eb261dc5930a2130ce35686eb189e39ba614c6af137214143dd49f78b9608cc2f64025806600947dc8ecb1e2527c638487e4912f225c16649ef93de27c44fb4c218dee0efa4acc70912b11c1e4de8709137d15ee3838123155d0f5e2bd84c107ad30661c78382982f1b4429a906f0d3e1a9c5fd46b58d721ad2601cd2d0a1d2fee62391348323075c0c84bdb94ea14321f5c4fb00920faa5e7cd2d23a12f3627b84f5006d0b865008633147908c611882e105312f2e45a9147171d0aa61c782a91ced2f2604b90be80030b6c076800123c92f1e37e8e95077e089c75749f1940616844f84a05940a2b525e2c59d0b3629725e1c5d30baa29d25e0c6af1d892efe1c583828037006c43c49eb93d635524d2c5550aa226925dec34b0c452eee27785329773191c33d4bb79a1e34046664bb582ee31ca5d9c00318760af461f4bb19852000a5d7cab10aa62b7a5d6c99b132e0d7c4864ba58a32) (ReplayFast.packedGroup 6 0xe4c8de800505d24054413824f182a406c0cf8d6718be236c16784d106aa0cc44008e3115310d5680a8313000a30546b384d104ee0c44367835920363b541aa83af01ee3c1c04c8951239e39f438488fb111a22bc460888311562382189c54107262dd409d9015076e123401a845b0626234477183ad14162a4e33780651cca2f342398d850b01116e1c983b708b639422a0c393202a210c2a08e7090870edc22d8ef88a471ac429188431de12766374900909de176a245c3110d9e09dc1ac86b102ce27644f4442d806610b42454a3399ce342c75b8cd2891b2c5c2464a2f84b20a2a176c65905d90dce1878372891b36bc018848c85db0e4c35882551af645b454e82cc8277096c09d82ec943b0fec8ba4a1b836204140d74a05870e1a647b9890e8a8f1bac2a344fd87f613f235fc6150c26484435f499d87fa01642884991921e1d540a3803707da300a3aac50b0eaa29d24c7c42b1bad25e65498a0492eb25e42a88b7a816315a45e5405f873a02c402f49698152017a4acceb50051225e44b828492a70084126917a91370e543298ae2905f315c14447e5806a12023f0ccf520bd1e268828d9b08b1056e0438640805300a41a4815b0f12135c8f884bd201619041db83bd010e41423c4c15b1d3d190614582891bd20bd417986408bc7164c6d185e28e0330ec7f68e08873705141cd8bcf06660ff41f68b168bc71b3421584e70c6a3e0a245c4f10e01056e014834902b6009c1cb845b876e0ecc338827523ad00360698225076600320adc15b0052405422d84d70451116e1c38087051209d440941b38d06178a0adc1b30b6a00a44e483ef07fe0f741c384cf22f2135c8f886711ebe091436a86d902b643aa122c38b048906ce0d990ce8643399474a8a6f077d06ce7cb87e506120d844178d1b0daa1c2438689f1222e2a344df85c1014209246c78ebd06421e743cf84db07ba1e243f0882d0eca0b14245862d08b628842c581b317d1122e315848a905f254c867882f1a3625641a4889b131e0c241b0870912ea286c4c84959905e263c124895891371c244b4482f933a20bc091870d1a361b641b0870911362a341f289f0905f048c36c830906c220bc2ee89f0933b346c4ce83490db2048c3848a2f146615fc50e499d86921c244ce8249145d346e268802884cb1b341324bf59fee36d47c04b838caa3b1a571cecd0599187e091882e805319d430f80291d31294e07982d08367161c08c81b303bd1b6e73e8f94805300a433a42378cb22f02014c6db005208da4b8c6af1c3d242e27385911a0221e653a8f8289a70a440508bf4846f1b6411b86db09a62724203864f22b2171473a85b5070e1abc1a488790dd60e2c8078f7714c2493c28388390cf616b47dd866f15c639546a38b831272346a43cc7e5046e1b6c2da825d09a6171473a86d51a52193c384890b0cf619bc43c897092171b5469484d30b8a39d438489c90d9a39ec722890b12e31c348888f9712ba252c54689bf13ca28fa485c4e70b16161c6098e66846f134c36d890b046e1f92485c5b51392101c3279159070e0e2c7bb867b0cde19c47af8edb070508de36a8d2909a6171473a87090b6a09743278349046e19ec33788790e1a445c8888f9712ba2a344df8a3f1e222afa3f2c3491e0908de2da85c50d9a139c3f28f951cde08dc191810f121638c48f847e58c9e45641c3812f17511b6e31089f089a73c2c52986d91e161f942da825d1392091c1ee8d290e121b6c4b884d313bd3c2e78589529e230c242b84f0b8fca272432786ad1e220e2c80791f10cde3c2a557c30b155d3c463f289c90b6a09742aa83dd1a52056a785c49d1e1339541df415b8daa1c2438686db12ba3e5c0ad8a3e9e0b1c243868a2c9df30ecc77bc0d304ea15b2728d0150766037c3388ca68fcb1c243f286211ca13bae6e883bc9dc70e4c76dc9f30aad3b56337842f0c293b462e28dab07922c7a749c4f31c8d2aae1fa8aaa9ceb10048f04e3389da2ea248dc91b1e5d2ea612f8251006d2e9e83889e104be00da555c5c5080e38ca550cf170b16443a4fcc6ad0dce171c4fc49e7981e2ea46388ba719210d264f38349070e47c426b8e73076e3a4c82883bc84f71b3c338827b0c252606229827f1b5525e65558545154119864c089788693279c1a48e750cc1391e368915c8cc3193c1c391f10cc22e4c55a84bd1caa03e41de902d077e391c14485c710b63e6c6558345069a399c81448798b62446c43c4ecd96060b42765c6d109ce39ba73ac9e71cea10141c384d50112499c75541879736310c0c38c969d8f10047d48a829d8b00dc6f18ebb87e6417a73ac9e723e239d47494eb5a0b20e1c759d17d14de21fa758c5cb14e93abe2e489ea9d57135426680e08693279c4e485b500ba1714367864f070e0d247559159163e09e471f8e329d571c8c4e485c507e6456a1a4c9c90b6a01742e2864f0d5a0e1c755834922b2139c756ce3f1bcd0d2636786ad08163e1446d8297085a0d242974eab9c7e0e1c4e485b500ba0fcc56486ad0b8a1b3c73d8bfb14e219c426a80e09b3336644fc4e419f2a39045434ea387da250264fc38b193d279e4f38e9f93e2186c74cc7091d2f1c3456c4e75875e0e1c25e80e1074a03e473a4e93877a3a4c93382f509053a4e1c38dcf077928165028ac49d1742bc2608e7c9d0f)) (q (ReplayFast.packedGroup 6 0x252a012c25b04ba1ac401282cf0916276446788f911be23c445f84df0751064e6858e2d0f4e37241b38cd304fe064a293ce870779066612780c30d62149c6fe8e4882830fb42128458801b0c541978255049e0e4c06186b116ea13441df83b706ba15fc0cc81d10282051429c800d03da07846ca8eb90766210c538833b1bf2384437281910da6285c89b8927066e00a46788ce718222c1c707457f87260edc1cf83bf0186134418a82550232097412386b10dc639c40a2853903da210c19d857f1212445c45790eb0b8227ec1d38a438e1a15644a549fb8e121c2c51e8a2b15ae0c3c148865d06dd15fe88b88af21d615fc49fd1330e121d9a493ccef1a3e303c692920719c919162e986448ff31c2c56b447793f6160a1d3cbaf12990d6623b8f308687249c6d64315872646f46b08d7f062a3fdc14188430c450cde521834314fe166c56142e98e1224fa061d01501860e4c3fc8336826b3c8429a40c39c7e0e9c09a80050186033c06c901503da319426c40c39fee04d4061831105d200148de86b1182a093c1448bbd06b114e6468802703da35e2236c0230d4a1a6c35391450a7242842d7858f08da40025bfc0331d250e9e71f80c30dc6030c09a86d106220ba400291bd074e0e4c3588ba1237240546578d4f1de20d640178b7f0abb3c6c2ae4ba1982a04d632080c31fee04d41448b9f85e60eca5bfcb7f116d23ce2438b86874f030c1c983bf074e089c5cf816511e52e7e1c983bf074e0edc5cf8eb91ca92e7e1c983bf044e030c4688ddd11e7128c55c853087ab23cc3938dff0606295465d43a787260edc1df8229019e35ac06186b1173e46f400282e906221b441d58f2906b2353c0b3834b09ce496c3dd83d51a2e43421acc6d106b208cc60b83a71e42208478d4b9f87260edc1df8acf0766030c09a8640960f34845838ce696fb19ec26a84cd1bf115765d08d15173e1572549c6e70b9a32b4713803694c33e848178f7a825303fc09490c8900b1b9c2e68a608a4700cc2074337a34e2a4a061c8050186148c1c98337077e088c8d3480581860e4c6a041939756064c5be901b193504de51a870b1455030e09b8523072620146948bcb028a030c5e2850a9797148c6948137081238fc6324805826e148c2c985951a52102229ec3bf14de0eda09bce3f0a7a04dc91884b90d9e201209bcbcb0a4604dc4f483930d620cec0138ff71df2190229ec523026e1b945e7853d1742365a420cd3d14d504de111813710812f2e29185950df240541128ab4978b1a7c275805d195e10325d1ce371bde36fc5814b89876607da5bdd1fd06a527a65d190589293470423d492788e60382490c34d051105ee105817a8a47148c03483931c7e32bc80a8d6b1ca9152e2a5892691672b3c1de454b9242152a291c3930a462dec291839313d21fe4291c523033339c480a4181830233240c18c60830306640c08c628c4b193488145f98c4a17e42fd8d028c4b33142fb8cce8a470e4c29191bd1afe358418a845b0c49148e29183930d62093c323833b13e62e2433d8ab512923f7c17e849d108e2e8445949499b4e3a844a44b899712213a5bdd0151527359c19b4a0b80b6103a4f4d1a7077d148e80a8e710a461fe61c98a0b077e0edc6d488d116ea29bc75c8ca68a470a2c5bd812d072601641978dbb22da0edc12782891c7e1b94423883912920d3454e87f90a4600a45d0899490730e4c1db828905e6405412789f3065e45b402c812d182a2dd422d89e901c22a4c41c4b7b87262dea420c39310820ee25d1cc751d652e26249915296f736a45bd4b81993a2fbc15f8cb880e703b41818e6100e52a766858255027605c41928339000a0d9c3d48725153a02dc6e183a5241a0a225bece051a152dee8b381ac960f18ac6934acf81a608a2519cd0b18e6334c19f8a32953f30446738a5519e12a765d58f0118211fe618886b1100a3c846af459d8b3a1fe45e28a6890830ccc42081a692930a2449ec623076d189631283b68abb34545d1454b8a9615742a1893c8a9725242a58abc8883110467c4a99927a2af410c898282ab05545154a719d7216c2505c1a5077d11065cd844119f926c61f19115160d26966f18ac91ffd094e8428bd90802164432a8da11eca015460182531d51268e7e181dd1bcd25de329827723da0b52169c09701260b4a4adc4e70c75254604b809305a124be2c588a691f71ba4826431f871e0c7a2efc5c10bbd23862008be891bb136c46e431f863e0a940d48d728d0b13a47d390ae8d030c9c34086e08267050c0998de2823b0474342895a8e83037c3a0454581ca1512469c5c51d5d04d61c6813491831ba45c0478581ca1e12246c02d09191bc63788b7c915f27c4897439b91a60e6a455c8651c8122362e88a708187164c0614833806620ca441c5c91d750dee1bd8c4a90830d1c54f482789d624ba400c6f10dda0b52331c64f238d104e209866282f703a40bd401180a200423a0c0d91b8d19861c68db88a8b011c7874541841e4722295c03d10810dd632a8374891b0084295441b8412106a1ddc18f07750e668a590548137026c8d54355831e1d02198cacf134626942ad89b085db19842a8854512ed0b3e1678d7b05d90c4e73e847d02a23a2a176c2cf04aa0e643588b891afe0bb454e8c5506ba0efa167d27106261b3c188827706b2) (ReplayFast.packedGroup 6 0xe4c368855b135620e2279c6731fa10e6e323839a822f13cc08b49df9b661644563489ba0b2089c44d442f86fe0594929924d10720e94217858b1bb51d4613b86cf0ea10bee6bb82fa926f025c49b485180620c6c137901e8c373a8c6ec42cf800a0b3a234ca43218d0b3e30d82cf10a21c342344851a3c619fa234cd3908d1156648785fe859f0b3c33f854713be1ddc71d8e36865338fc3bb42cf865219fc1cb89df0ca6478c8be865b0e121b541678f050d7638e48bf88510ab10ca633f86d523c6212c4fa8709185e0b3c78283290ab315643704329859e1b544268799065243aa33fc00506c2188633f89590c42279c36a85d90e121344425824e8cff00144f389df0cb219fc2c886af1c7e35b233fd0cf0e12279c36a867f13f7134449d49dfa19e1c245e8824913bd279e00289e680d701ac43b49e78c36279c1b0d0cf06c23c12234c469139d279e384855b219e091c4efc70d0daa3c14184857718de276656c884b222d245e76991de8fc32dc413145a184de240a069c0d305a915ae2d0856a8a030f9428047678b9a122236cc64705de0e6a2adcb9313e21f8436c89e90e121d9c3f087090ab61b543868705137e02841248c7717d9156e0028a030abe156c48b88a913bd1f863f0861b8c361c244ac8647190e3a5a425c647190d1f864f487090ece1c244e586d50e1a1c144df824901421f844a588a914d20f8451847e184920d9408d8603065a21343ce86e1102e212a33fc6d50e1a1c1487587e10cfd272e36a89a5800a25723a8c751125205aa4c5c50b16e214248298146868700bc1a1400d89d20032342c58b0d091bc637e86f091d313ac68046bf91d21afa4c1c4e7154125963738c4e929300147614631849218c23bdc6e90ef5251e0298c1c91cb2394697401187da00424a2c58b1c263e52495c4e71e6d23de38488f6924f064468548f18aaa19fa476d05910fe35ac0798d888ab3156487548e78aae0eda472c09501321612470c6ad0dd221942748a87101a2aaa468c6d102ce13cc887429f853e2962466c4e717b504ce3518133248922ee3848974870b1b441c2426584ee09922b0c55b0ac1227627383f51c8e1b6a2b0c56112951b6e20383f513490c4e36d8f95150e0f2c189439989d2162c1cc4843958e162c41cc4e70da20594887483589ce3e0c5b8822d1c8e051a418c3ab2155209e0b281ad24a201447774825850248340d3448389060ef240ec70d0cea152455f4399873211da3f4c39711f519fe091867f0fd21b823f0ca0306c228b234dcc1308ed19a64188f008c4705bc0d640d3859a0d6c06982b68bff1b9c69545e193a203822bfce690aa1154e016802f0bad08c66e48e1b0461154611c8f248a7f117c4e5453b951629f42a9892a84a7238412945399bc61f8227ac98b12fa14ec4c144df90b62562245cdb715a111e602b82d4847741a453b40db8476036a034c94900d111ce0508a30826b13c409a446d8c3a2b5a22dced31cd2175a1efcbb1184d0ea6367827712c90e4e273813f07250e165bd838487370bf431f4393a37e36a21b3c86506cd0e3633485cd14910d9e3048e6682773e8409d828d806a0a321a6cab323e63a02199c1c30b1e13d423c8586862f284452243158b7e17fc40e85e0851b174c034425b8c720ad212ac945128e2332127ca7314ee186c536423b84762ab41ef83e3152108ee1f083e314f90666413858b001a289423990d68327020c55a41459a22337c3158d12827710cc8178fa101be090a096ccd70b9a213c33488ec80d3191c41a863c801b00cc2c58479144900160618005010e05140068d7b00d204b44474069800a00340a28d6100d22342096cd93051101a6061808710721902006c0050186021c1c9800d1e2636a4188812d04b61ba40348387076e0a241a6819880d3001400690db047604ec1c98f13049e36a4096825b04ba02fc0a282550186369c03486e921c60c4419c8087064a064c1db425d94be16343d1803684b709540028393001a36a409680c31b4e0c4486d8f1304760ce4034808702e207342d6825d066e38fc26883bf076e31dc144819f069a096c4f3425d84aa00141c9800d1b5204b478981450476438c0618da70622436c19c8069010e0c941a484d1076e38fc63b819385120d340c9825b804a066212ac00500d200348dd80c31b4e0e4c6d4812d02323c4c127831121b6051404386b10da20a3472f8277153a38fc0cc802f0bae1aa426d84d121d6227445d855111ce0ea4472414587261ac40a2838d06420cea0bbce4d159505161c986b1001a369c19d83210053387444e40258a7e233c475853b11ad003600280c3010e116c32040058726030c1928315049e095412d800d000a0ccc4688b750d362c5c18b8d9f09a20efc1db8a57044a365475c839b02d2210c1d980bb0c82188c45c845708aa11b40c880250052271c57a8bff176605dc5e98c6b057a319a012ca331a162ed4629400d862a0954127839301860c9400683391b4e0efc1db8dc307560ebc6ca84d70452051401281910262064e54f8ce703261e42012c0c3072600341db83af004a04c61c38812804b0c5408c832f001a030c6d384d107260efc26b8229026205140f686b106762fd4376802504ba093c1b3802f0bae209426d8e1d119e23e447883a9117d0d9e00680c3072639cc1db42cf8e1a))) (q (q (ReplayFast.packedGroup 6 0x9240da846d0e162912121c46b097a090a0afc15f04d20e5c2c783b706761dd41d7868f0bc109a603e807f1b4e06440028279029624141348c2515320d6426e84ff0fe21e8464f884b20b20ef417083af1026498c1a687a886b324d4554821912f90d16238858d1ef2161434c86a30d4e47f469d835684d301fc03e8da7032200140a58279120a057c2ec8acf193e0634687881302f7036c399415f80fa01fc13c817b072e0efc0bd85ad1b4e064419b8b6b072e07443738225193e191c19d83b705fa39ac67781ed075e349460782df02be1d9c02182b91c1505ee6d38191000a052c48285ad02bf0cdc628407d9b4e327c03e807f04f2057c1ac815f02f60c4c27382691ce60ea2134c5d904d2001488386f9131509a613b8c1504d2377c2b6417b82f60ebc40983130f4909a635786cf13d248bc60a833d009e25220bdc751076e0ef45678d6b0cee2c020afc397076e0ebc7558775072e0edc1d780e102f6167c40985d904d20e5c1db877513d2139c36886af000a17646e5895d222e44cc4e38a810492117c2d08df31b3236dc0af8089017625241408be7068a285c24045a19c62131c86f8f8e8b3f1dd41cb83b7075e0efc2c983430d0a3ca47c1417b8eea0e5c1db83af01c212a41df859f066e16b4409854b19de2db43bb8dcb0b421c046728c7103c20d740318c9102f6303a2cfcf9d0ce509a600289e9245e3054337888d04d10ea627380051d2a23447418f8287130b4416a8235106101f603f859f06b201f2170ca01137a0924170435993be1c3a03ecc9f06b2167c357807f04f21f94273838907521e9c1d78647102604ec3b38d711f1e1b441a3834b02ce17fc03e82888ecf191c07082fd096e090a1c4c27900fe167c1ac87e50ece3a54002838910691d9e27380050bb21d9c74a898a8fcb1c3c1d788130f4b152c3d287a79ce241623d2c3370b5a00144ae87052266271c12480a1196e2624607470f9ce20ef21acc59f0b161abc38783ab075e1e941ac80e106761b4400285d9072a26ac52047a58ce605447ca470f80fe162c357833b077a03ec828447588ea186a0afc5930286057c922447582860ff4922442388ea0fb421145a18b26073c0b58cf709da2b44922459f8d5e164c1cb833a8aeb27345738993141e01ac522454f8d461a9c7124503a1ea14021c4c4e71e2e2dc41f68deb02ce27b21b4ced9081a1432065c31d020a168203fcda700fe09e40b8833906d21e943a480cb012600bc015801d012e00b400285d911ea31d4913826311161f9446388b7206237d41c481650ae901fe065802d0bb201fa1c4c8d711d6226406c801d005a176420b85030712489c13185b111fe167c65a45038a861b042df88ad06161fd446f88651036233a035c24900d5032e36e80ca81c7021c60a40cb84f2038c00285d91b4e478c64f870f072601fc3d387f9072a194c43f8eb5073e25743828123132a0f8c2818ad7147a11b482d82471022032c166450387c61c2c2a78ae510e6140a3fcc95d0e0a271c091824908da1c2c53b83e30ff111b656b8a3d08da16fc36247f98e16153c55b8a448f53277451b89a912de092409186328f4f369c875407f800a27a49178c1500fe098a387cda701c609e400285d90e1e43ac4ae87a7049227a44e347a78f4e1c2c5338abd08da26c23d3ca7715862b9430e89b0869b0f8c1a6470f800a1b3c4f48277245e30546ab807f13e90d3630e85bf0e1d038e0b882790672478c1b487a70f220d344f480e31d560ebc13984830511038e2ec813d0fca280c0028c9f02a2369c07187a88fcb001404388a91cb2098a3d4c0bf0bb2210c33983370b5a271c4ae87052266445c54082490142117c5f58c0d0fca098a339c58b0ce5038e64f8151027a2f0c32389d1104e176405f8a03000a369c72a8843077a42c41d790af01c20cdc07189c712ba1c14899824901422fac6008263046a480c5fc434d84f205c419c83690f521c948f189e7069a3aac1d7827313863b621a6c34d072a194c43f889b13e6254c418434d8bb2280c1a686dd810e499c409434d9b4e327c2ec87f90dba1be437d83bf0a3e28442d683371502271c3829133222e117c0508c0d09020d348194a1197d2482c3394a03800a1b3c13b922f085e355c144807f010e27d613181dd006a456a4f3c27902e20ce41b487a90e4a478c4f4890b0c8e212c3fc864713ce089c41249e7877a277e1d78eaa9217191c413c4d7104b0bf433d47f98bb2001464f8da70dba42c47408337138e25743829133049202840c981710ff2262460080031f9e2de23fcc8250a3e2faa3f6c24105990d063fc8ae480df3de41a0806f20222f2211dc23b15c91b761c984e71f122dfc413467389d211da236c46d14cd09e670e82788b7b21441314279800a09e22d0c27718d109e638482790daa1c344ae8365129509e600282788733016413142798dba1c2413c91e313d20e6436a870d222225748758f970fda26fa1ccc27923c627a41a486d50732183c1c9837f055e1c344ae90eb1f2e26fc51f812304922adc36283e50b7a1704546806f222d0e6613c91e313d2327c38686d512ba43ac7cb89bf157e28fc1248aae84f31b743848c9f13d209e48f183490daa1c348888f97147e06d40e58c9284f3176413c8c9f07310e4e18d85a084f30e4c4ef890b063609e448143939b46) (ReplayFast.packedGroup 6 0x40d48d38c05196221ec72e811d05b2336a071c4a900da33a41d58b5101da038c66d811d05721ddc3298d3f060a102473584b70f1e33e46028d050e5a3cea08ec3ab00fe372a071c0ed00c207440368339011e217416c920319921e3c3c68e7f0e5a203c6368785041630140f18c8880fb369c2a5806d0672038c81a8c0500fa0ebc1d59255192e039c08e85f50d9e09dc4288cc9030e0ae467482db05f5061e0368339055e336c5f08e2d0f222954674411da4aa41644f1811d01f21d9a03ec54b00da40d4602875119d20ef40748d5100fa018c63640e39b4e152c0368b9b00c2305464f8ce901da01f41d78e7120b2278c85880e3023b3aac88340e380da342409d80e3128a0d140a58409030e310c220811d123d038e2ce893908820584755905302d501f60368ce9067233cc1de82dd159e35ac0c68303086e34243c68dff19fa08543da8fe309621e046828feb1a1a1eac66d406d80fa0e94367806d012a44b401581db01c609940b28d33085e34a4391825d221d038e0ed83a504ee1b3c6d5806d01b200bc0718430874b01b41d281da80fb0ea4036807d019e09dc20282650ad9101613b86cf1b56171406c802f0862193c64143a980fa01b41d2c0d91ca62dda03ec00500fa01b444a806d00fa219c1b28f9280db0014036413387f604cc2f5437f959200dc5fd8de1022d0d5e47b8904869b0e541a64351845a40ca1a6ca5315c509e6929842514e9096e4b182ca80db27a40364117863a045a068c7190a3e09e2037c64f230603448ac8eb080db097c12d806d00fa01bc531425b8e1a096a0e5c37f0c9e0d340e542e184be01a212dcda700fa0b84569806d14ce193c2d3830104b61b440b38e7306ad0b8612d81db0c9e0b841a6c301003e00cc0b38e731bd50b860368da72281096e12d825f89ae39cc1db83bd0dba414212dc06d1b4e01f40348a6a8433193c4f086ad0dce171c170821880db10ec036806f80de01a613d806880db01b403e89f084a3193c4f084051d89086632789e1216a27e47d88dfb10b501be5c981cb04be0d42034c64f13c2327c8f884bd00d20dd433b902d201609cc93384830ad901a66948b9304be3aa464f82510c9e45648f889e104b601bc88385c700d101be2c8821880db01bc21d806d069a369c03e8ad306ff27242da805d06a309dc46d8ac91a462ea21a6cda700fa2b4c0e5c6d10d5a193c64f8b9323e212f40e586cb09e217244418965220d072e12f86d117522b244fc816720160d5a036c06f1b4e01f4569843b04f6072c6d38a0100fa2b4c694806d04a30ea4128427b8d9e09ec4e441cb80de369c55e843b15ae105c2d68da7066e01f45698d290c9e26f41a8864f13c2327c5c991f119da097c12d8ea919c20af4605406f9b4e25740e5843b03b60d340378d2906fd097632789e1080a09721bfc64f13c213bc36886ad0dd2327c5c991f104be12f41ba837f0b8a24021bfcc9f220e402c33b825d04e624a21bac5c70cc509ee13b8ed080df369c0ed843b00db193c4f08d29108e1ba464f8b9323e2091c12f8ea9097a2f3412d837506fe2f1c23b827b21623cbc0a88fc11aea01bc1d281ad201601b4241437f920a052c5d94375936626d44ab8aaf1341096e69b863704b63a9a1a6c43b0396076c1d4834c84a31ba4274864f22b2455c5648fc104a10d3637484e90c9e45648ab8ac91f8234a4128cc9f23e2441c55a84bd069a299407c892083b7369c23641cb9b4e257421d8da703b611b41ba8c9f1726193c8f884bd06fe34a40e58251108d0dfe0b2837f13810dd60ed91e31b4e076c236870b159a264c64f8b930c9e291412381cb04a2356c558425184be09448ac8a75121e2b6c5d441db9b4e076c236421988020dd20edc43b1a521c2c566894d1326327c5c982190236291412381db0ec618ca236c07d115d11ae3748a8711c222721d4c8e915fe38cc54142bf857e3352037c85b216a01bc12f8d8b11c90d461a886890bd501be44185c7216a01bc27b8ba886b312fc3ef42e186320b821a6c4e90b1619242e38e67001a17c456442e18bd617b402e8bfa84f71a9c34d4279a4b206c2134d1250bc9093e4d9812312ad05ee0018bb1058230da03fc397077e0edc11283af0ecd01f6002827900fa369c04a807f225a22b4434817b11f231d42e08899070e1764913888b0d8a01ac08c811f1102233c1cb88ca82f705ec1ca895e82f700141c38093003a025c01685d91116098c004415f92ae046c486407d80fe09e403e815f02f60e5c6d383b7075e27a4002824f12ba43ac08f8af4849f00144ae90eb222e271c1248eab22660f942818687100505ee0af807f02f60e5443f90590ca60ebc6b58d87071105ee03e807f000a09e46d389050296176412786cf04ee48bc60a804f04c600c442885d1131e09ec755817a849f01f403f82791b4e057c1278005120a052c170424f800a369c64f890509a217644ae90eb222e1c144e3824908da1f7438583e3049e15d20afc07d00fe09e40af864704d21dd441242699216369c00285d902962414134817b924605ea170c95d21d61c1489989c704920f94050800319a2262461642699b4e0014482814b109613444918b7f163a09a427788c102fa47aa134cda709a2248c00289050296212c5bf8c9f039a307c4f484d11b4e0014482884b193e257438289c71502)) (q (ReplayFast.packedGroup 6 0x331427f80e105fa0b5c66785f9096621aa20ec513070b14541ea419582e6115c5ca843b00ca13fc3eb8cc5199213e4663819519960e141fbc51321610e1600c91990faa1ca450c8cbc832b0f1c00c8515088e0c8464a835d17dd05ce03284ff0fae016c77e84d91c0212f40b98ccd0dca18542fc817992b20d02032cb37167223a40328cc5097205e41fb805b0a0a127c2008d6917820e544a4828282f312e4474859109fe2cdc59c863b150e1a6435186a709ce367c296843915c2333435f838702f235bc77a8ccb138605da0bcc6991b3e139c34b8d5302ee332a032c8e9199213e400c8065192a0654661863b150e10f41e184e7088e05e466584cb0b5506560328c95199213e400c84a109222fbc66383c7032a0e145ca84450642111c28983d5a162332a1c2c1a11a8d0c86222818a832b12446638065192a332424284f918c20654173c4431999065628c83c70032111c5c38ccb0ace352a0c0c79318fd019666480191672019425083f7093e12445f78bc1198e06046b3819f172a31840c7c4450a32062e58688fc830313fc828406599920064661863b150e139c6a980652036332c63f8c610a2e2e4446a417f8032067c64a84470b56332a0bcced7198a10f423b85150b5a332a00cc4ff167205c40bf8c9500322e546648181031e30d480d8ddd0da205e48288da71246139c3a08caf1ca905e659c8b3709fe05c40bf8c9503162fbc00c8b951992063c61a8cbd08760394267822920a207b437f83b70cf236241ea4019999205c46a38cc303162fbc0bf8c9502f230d45c6804d087611540028ccd198a0e1c1e1819503de07440f08c7f003247ec07e810518c2082c28c82e70ace07040dd8d850eba1d8470a8dff197a107452a85f905e232e2173cd4b199214c437281d6803305fc64a81e118fe330c1e180671992062c5f780470116186c89c8a870456354c80d8ccb18c22354081801883df052c0a3810b0a1106560f68e7082f333240b88d47198605fc64a84ff023205e427d8c611aa2414461d81950b2a163c0f28c7f03de331c04c832083df33240c58bef02e2121c53c82e70ad214ec6658d591b3d06560b88d47023205fc64a8cc902f231846a88c3b09fe4144661818b17de07fc08690b923fa0e146d385131c0e248c2b384ef087611547448cc5214223cc663418b82fe32540b88b390aea07ac0f881ef186a062c2428497094a12846638cc3078a06545ca9035087611546648157198a12ac4a187c11bda38844648418832b05fc64a857503d606520c5c17f192a15d40f58c35031627a4078457582fe32540b884ff0451149e002811c832b149c61a418b8a4e2e520bfc17f032a30d40c58cc8832b05c40ca8b951a8e04140b88195172a0134002814723f644e467b454f800a052a2a0c0050299149e0c78cc882ff33240bf8c608a4714546644503889e333227fc0f9051106560ca8cc889ef2c8c59086fe87130e241db417582ea19a227ac69d24ad0b8632f90c0826704cc69441cb83960b82278c0eb1bc913b643a82cf120913764b38123143d09a609182688963351c0d580570126351c22b84a101ea2b7409581390812378c92b44958afa472a249c0e70b710f7e89f80a484bf12ec070417b82f60f7a047c08f1dfd08662b385ac80d3462c729825f1ca601a472982188917248c6214483820215a42a043a383aa301a127c24f132d0df61be8ca4870b0eac1c58319070a30221b7c3a306dd11de52e86e508ed1206190900e88ef1c2452d42ed85da13d2236c91d0e1624621d3c469074d11063848607133510be3279143085e12dc532442f8132242a079c0f31605101602e84788753164c7ca80ad187613b424540398b260ea42028509000a0b3c2ec869f09ce2a2401c440587520b3c13b840522a210bc19e8453051110be35782cf080a09dc8a8842f0b262dc2217c3c91d590ea616780050bb20ea2202c005059e176430283a9918a48ba0bbc337059e05dc4bc8ac086fb0df404b82af234a204a1bec2af1a520df48d283a5000a08d41cc90d90c8e0ea4335867a8753191c55a8e551846291a1d2c0971d550df601390e2855f08d415788b921c50d4e11a800504c50d161248f02860b10ac366863485f701547f4911f1f9623ea139c37d1f9105de4bc817684cb124c24a419d803e148a08ec25f023906368718282823b067408e818c842b03e47ee419d807246d40c6c039145e0b820c3cc0300fb1bf4190403980fa369c10a8191030e01c41328e7300da2d440c68e95077a0d4c01c821702a647f423b8cd90b5a09743598d0906921b8449c88530e3a0672132c07d04e6204a12ec5ad066e342210ac25d00fa061c04281db042a39cc293425d80fa061c739826f0102186c92a83bc842b1abc0408e1904de063428541db90763fe20c6c6990a9d061e0c38e7300f9061e14483bd00fa369c21d806d04e6061c0c6819119e633a45cd8c6d01da0b7410881db029608940f08c8901c2251c04684a91cda30120edc06d18da2e6c19c801718863f3c07f8fee831b21fc74a8187030a09bc3f0828a830f3a541de8da700da47f480d816b022211dc2d6818703223424621893913de047c87541879d2a0ef40b581112036142a08ec0f90ad9038e018801f04c501f66d3854b00fa0e5c1db83af072e074403683bf0eea33a407080e31736) (ReplayFast.packedGroup 6 0x346417f84f9018e0b6420481b9197212741b582c7229226dc39c40a5808e30d463f8071172a32f4074800508ae0174021801909fe0a3c24280a50e5e1d0c4118d1909f21b7c2ec838703e6189a147c4bd08ae13fc26c42658796423c29b41f385fa25620f4c205008e30d40ec801909fe45cc3a5874d0e5a1db48468485090e330c22b8ab90926332a0d4c047186a074c0808019199206a47648b9503cf06bc66141e18406075600c81a5834a32f20d7c3cb00a2115c84841a9808e30d40d480eb23260eec6658cc3232e35146628567088a16ca0d4c203008e30d40808c6103522e54075852b07761d7466181bb0ace35120d4c217008e06ac6308c35020200646a38cc31d921cfc3a492370f2633142899296834b03bc10d418b91aa2cc4764418189fe12f46c4417f9606156a0a7c1bd199105260028146825701044d3410385ce3322072c0f517dd03162228cc880cb333c16f8cbc808f006459b8b3900ca04ac21d81491986053c0c581d10206121424b8bef008e03945ca845506b633246628c610a320314052872f0e9a1e4c63f81e904c9031609580190876062c0e88103090a053c24b8bef0292330c02380e5172a11546628cc900ca0d6c6308519018a039c81e8c950fa207846b1818081cb23f40728f0c8207053c25b812b087601946668103192a3324144845506b606946628c61000a146487f843908f9040e664814919860194095814f031606a40d78cc50786019c5f780e7199a011c04581d10876006422c86e506b6318428c820502fe14c48508c7f02061e4c7e387170e961d4c3ad872d0faa48740518fbd0ace0a3c6678c4d0c7232e20bfc06502fe04aa0d7cbef03a210ec00c845519922e5447e84150e4a332c3b7901918fe16ec3dc41a98352062e0388b9500ca153c043812a82ff021c0c8407180e20a220a7c17f17de01940a7818b02fe2fbc0d4c0531f9607d459b8b3903e5062e082800524e905fe6668065029e0d6c0a4812b172a330c66383c5087600640728487200a417415c85d90bba327402c835319720af465e415985ae03820a7ccc70292330c095843b199a33240a78053009a01645f78b95193a17741f4414f98c2053c289851707a9053e6308cc70292330c095843b0032053c22a8cc523321f343e8872d1ac61e4c63f815903a207840f38c9517de011c073908682b30064095843b08aa33148cc87d11ac61e4c63f81491986056424284871e6a2fba0acc12b08762e1c2b381a8829f31846638149198604ac21d8065003213fc5ca8459008212e40a781590e3e1d243c98c7f1c4621b40d786611e5105665ca801900f1053e0a48cc3008204ac21d801903a215145f781eb03ce325463f8c3f134d0526095843b0032115c2288cc9172a33140a48c610a32053c663818b23322fbc3e880f51ac6079c0c0414f998a33246308519199a366c25b8438829333341c3805b00ca13fc08281491b3612441e584b70c12104421786d91e0d0526032812b06ba32542288cc508ae2e54664843b0032331c0a4814f03a2079c0bf8bef19960fdc0c5414f803203d45f7841d03150526663806502560d7464a810508a2331422b8b951992016c21d801918fe056407a814917de062c0ea8513029e0bb20acc4ff00ca04ac666838706ba325463f820308a2331466384ab08ae2e540758cc9087600640e8817f199612ec07082d702b21cda0bfc51502fe464a1aec10500b6067c2a041598a2616c200acded0e92106400a815886b7041402681a10a810cbe1978bdc825706540958cc9056f330c0dec449199906563728d96825701940958cc90dca211a0a7cda7160904ae289812b198a33240a78b95032a0064250849117de0c846634195825633142228065003213fc8b483cb198e0c848cc8bef0fa20d747a6876f192a07448c98ab91995053e02d84ff029e02220bfcdf72331053e02d806502fe00148f1814e82ff04ac6628065003204140838d8b18c231fc105817f0a261e4c3a68d630eda33240ca8b951ace32542508bef03aa039c10d41958e4a006422288fd09422fba0bfc10518c204ac6628cc90a320b9c23b412b80b6019459b8b391d4a0f242058485032a31fc095817f006203f4084810518c206f42e28cad13721b1c4238cc8837b082c1e480191f4210d42198ffb1d822984663851301be12a466587930ad21d2c3ad87d9037a11941b582b7190105fe0029272825704ac1c38ccc8257019402d8ea507922cdc59c817f0256179c4dc84b91ad104ae27f812b22de0a1a0bfc06500b605fc752419580ca016c7528095020e05fe1e4840b0caa2e9c78d41738a26145c21884c51995019627f806502e6330c0bf8cc7078a06542518ab91996331427c8019199210f428a844708ee24ac64a419582e6330c0bf8cc7078a019427c801909fe10ec6648195027e04e41ad8bef008e121c1f387c10f9237b439488fd172a11544928cc5174a31820cac17302fe331c2528a870329129621d8cc3078a13e400c85131e2e07d45f78047090e0f9c3e087c91bda1ca48cc88fd198a11545ca417f82fe33220cac0190b5a24e4665417f80ca13fc25b84d9087605cc27c8a8708f61b2429b8033078233140ca85130a3231840bf816a832b10ec25b8439199905ce03284ff0fae33246628173087633340ca8d9b096e107421cc629070e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f602a8cc7078a011c61a804900320f9c3e087c70f7e1d1423081270ace07440e9904118fd02ee2438ee4814733240de8cc900e2330405180b981de32f2051c055198e024410382eb011e2e541e28047186a13ec02480191c2e3d4c3e2876907ce12142438bef1e6a07440d2408f80c2112c0758dc5025501c66648ccb042e01546638047186a13fc25d8d89197201c4661804909f60f140518b950362018422580eb02561c7c3908e290f7e1f0c1f3848717de024c6968ccf011e215c10182050ace31fc63081cf021a0ec40b440a3808e30d46648071198613ec6658055198e006427f80a3199e422c6968bef012a121c772810118fd028e0388ccb09fe12ec6c48cb905ca0154663862b0cb6011c61a8cc9198613ec66684490146331422a8e650a22321452740a38efa17dc06e4071999613fc25d8d891972332410b8055198e011c0388b951a8e06ac8cb8cc5078e33341c384431a5a333c6408cbf0bf203747de40719992140c0758047186a00f466584ff0976362466489a70e421cb405c8bef03b2028c5c08071199902e63908dd50e3e1dfc71480eb008e30d401e806109fe12ec6c48cb9073e0154663801901262b7407a8d2d04be0ae40e88ccf19020b5c65e894f011e0a6c7df801304060492046cedf0355022e849851b0ea61f5477d4055808e022c5f782890096023402a8cc30936114c13240558172074404683d1097e045463f80551996083c0238c350202022c5f78cc900323b2439f87590376159c24b847a8173022c5f78289009613fc84a408d81162fbc144804b09fe425402a8ccb199233141448047186a045463f8101003207440c581e680ab0154045849717dd01562608047186a045463f810101162fbc664801909fe04a46618055017a02ec07881d100462e5476483bb08f61cfc06085671db901560238c350252330c024811518fe0404046808b17de332400c84ff057202e4011804b00aa1f9c5ca8c9d0c520184225821f05ae0a8c65c822f05321e0c714871300ea0f0c0f98cc4817304a466183d70982011c61a811518fe04040458bef1992006427f8b37167202e40e88ec90e7e1d640898c9503e205ac23f883307b2159c0dd80c1041608341aa8c6119822e5477681f88227011c61a8cc9022a31fc08080191d921d0c089416b873a2cdc4db412981162fbc27f8b371fda12648f98f4d073a26da08ac08b17de125c08a81d11e6a0a2208ac1290af2011c7ca8b3909fe022c5f78497096e332461a8e01022a02e463b80f51606007c0118cc30ab6071c23e84fb12fa0e3c3268e20822b04a427f808b17de04546658497096e332404c81e303823254104816b08fa0a2431482d7009603c401b82b9054608ac65c8299105207520b5c5b7008e30d400c83c107960f446618cc509f610f428a8466825313fc0458bef022a332c24b84b71992011c61a8019231a40ac29b847b03c6330c66283c1192a13ec21e8446822b125c2be8495044200cc01185d31b6e02ec7188f628117022c64a8251199604548508c7e822b022c64a8047186a076466481010406044c3a185cf0352330c3b58d450eb63162089c76d03c1022e1448cc9008e30d400c84ff166e022c1e88129198613ec22a8d431a9206e410882550a2631840898c7f1a323b3c3c941139b02173404c8dcd022613cc1568db682270f4425f8d691f42357404c8031003e0454089853315264712094c047035d022e02381e7198a3324094816b18c210f40458ccc82d733240238c35003213fc0d18089003e01440b58cc31f122e12094ccc9008e30d400c843b035e330c66684fb011631840d18d510dca30ec49a834912b20b3c42d8930811733141e18047186a13ec03380430116006427f80ff0a320a1c665828f207a3d2406485f9219204a438b8bc90e961d4c1868cb90f861ff411783eb0aee1592147c4fb154a1f42143c8d91aca235212ac1a31992011c27f8d5d1f42022429280511d42143449142518512011c61a80431992006427f80e7041207642db8ef3043a12140d7876d1986385446a8cc508aa06e2108c047186a332427f81b90922330c27d83d1097e35a47d08d5d09de08445dd8ccb008e30d46648cc309f641b475089c9124609547ba82cf14a22aa422585b7172a068c64a42118ace011c61a80190a5215f46308c7f04161f4a0f9c4ff03e611545ca80ed197907ce24b81b9897e1362063c047186a00f400c84b70972331c66284450a2a2c3403a40a5999a02945ca80c7050d029614180a500a20ae465e82bd19720d4c2f4867a814b33341c384ff097a029465e40c780e2113c6644071808e30d40218b3900ba32f40388ccf05be382c15c82bd1602399465c8c8f06a501c665e80e9070e011c61a804309fe12f4038872b0146029615e8cb905e20382038c4bd00e22e5465e80e908ae0e1c04584ff166e2ce405280c70bd2179c26c825109220fcc08681150226331c63086a916fa018c6b48cc1198a0b74108921e818f12f422b84ff03e606e4204849f018d06e627f845703e6011c0dc41f3893a1362063c457008e2cdc59c86ff018e06e67c1921108ee331429190731995031e002845700ba1024747840f006a477c39a839d038d02963ac84bd00e22e5465e80e908ae011c61a804300322cdc63f8101014a0ae412c824d01461cbc39887431bfe) (ReplayFast.packedGroup 6 0x33343728387089201845f7848707ce1f043e387490e8a236468c8ccb18fe2ae43288db9120e129a030cf35000a48b452889590692216c310896c8087011c61a8cc9198613ec02a8cc7078a012400a84550016325400c84ff03a2010c0d18c61094603fc24281270e8e1f24666844907cd010e0238c3b186a332466184fb002a115400c81bd123d00560058c9500aa331c0238c35003233142558015008601840e880630346351c6618cc9187613ec81e892d0f9a33343718dd5126a3b241a480fd03f1018e6628b95018a011c61a803d008601546638cc500322cb2030c0430016325400a8055198e33141e38047186a006427f8d51172a00f46648321088a2fbc8cc842101ea1f443e18cc30ff6250c27d848502fe1592021ccc50a260e146644015998a31844b9801518c201546638cc50086040c8cc404b8992402a021c047186a03fc02a8cc7078e12ac00c84ff0f9a1f443ec8d6308c62d6c8498793149a0ce46658c7f198202546968f59190100560238c3518c203fc02a8cc7198a12ac00c8b37090a010c661848717de00545ca8c8b0116332c25d804b0a2616ac17d82808097012477d87d10faa358c3948c49219100560238c3501fe015466384ab0016325400c804b1e6a1ef40e88c7f1992082c21e85191d92005439f404398c2121466284ff00862fbc0308b9508ae2ae46658213199214640238c3500aa331c00c90c90ea61f54173919880c301546638019031e3322021cc6100aa331c66284ab001632540238c35003203d40f18c7f041632f40468b95007a03b466484450a3201d400a871e8017018402a8cc70086330c00584ad041202440238c35199213ec0478b9500ca31fc031856700e2019c8208c3b037a002c66485b7149501c602a8cc70122010c661800b095a0824030808f172a011c61a84fb078a006421d8455088e3312031c055198e02440218cc3001612b410480611992023c5ca8047186a13ec2db801900e21fdc051843b00c6158a051ccc900e21fdc0238c3500aa331c00580431986019463f8091095a0824030808f172a13ec2db83c5003213fc03380a30836158c404843d0fb2331423084850945028e2cc8055166e2ce428985151f76331425c8ed7086e0f4c7e1910b1236065a038c055198e02440218cc3001612b41048061011e2e541e284ff1bda1efc40388d508c2106c662848500c6128a032c10103a615a42e790891169018e22a85231989018665e82dd05b20b7c6608cb90302333a021c00b008e30d40218c6100c245cc6b1872500c62e3c5ca406380863184005806100e2018c21d8055198e13fc0f48bef0942136425e806480e3002c0218c6100c2011c61a80ff00aa331c2568209042e024400c87cf01ce03ac5f784b117290186289851b00e1010e02180a3172a029463f8095199203ac0308055198e002c25682090122006427f85b7018e056427840a5972a011c61a8055198e02c400540a380860154663800b095a011c61a8cc90b6e028c052848318fd02966a3805100c610ec005859900aa2cdc59c8095021a029466284b9079248446b480370f961494424848c814b332417380628147144c28a8071a4223312031ccc90086002c10480190b6e018c05c821c80c71dac3968071008e30d40058209008616dc0318b95011b0f341414071808e30d40218bef014a3d0a031c03d134e38ac74d4043808e30d40e881d901c9002e10b8055198e011c61a8ccb1992002c2558cc500c6010c5ca803d134e1c7c3a480711986114476f83c918c205cc8b94071842e332c02a8cc7001612ac66284af199e018c6648047186a010c5ca803d134e1c943b787210f861c7c3bf80c909fe13ec1e283e7090a121c22e8bef179232e40ea8cbd03a23efc5818c9c8087085c6658055198e002c2558cc500c633240238c3508aa010c66184fb00ce14a47748ed71d4200cc8198ccd14a20d240b74067808e30d466484fb042e0154663801918c206ac07f903501762fba031ccc9008e10ec2818b95056e010e0468d46801733240058503172a10ec6658217008e010c0608cc2808733240de800b8016333c0388cc1040e33246658055198e02440238c3509fe010c5ca803d01d6019c05e40438016333c0388cc1199613fc05c80630086019e5e482e280c7332c0338cc500c631842948cc9008e30d48cb84551dae330c81984fb1161010e0388cc1040e0154663809109fe1cec4078dff0ed2010c5f7804b0146074405b82b91cc632f2051c20700aa331c048880f0ed20752021c207008e30d400c81d90435002e0388cc1040e3324665821700aa331c0488047186a0064175800b1986028c5f7804301ce076406e80bd172a351c0d59197198a019c7a98769034902f603080bc81bb011c61a80a317de0764073800b198601c466082eb040e33246658055198e024421d80dd172a01842228e17198a14ac76f8c6081bb10ec023800b198633246658217018313fc02880890356465c1738cc48147002c6618ccb09fe028c21d84bb09421362051c07119820bac1038cc900aa331c0488047186a028c5ca8061007a03ac05ecdc5134d028e0058cc3199613fc25d84a108ae1362005c07119820bac1038cc900aa331c0488047186a00641ee84fb011e2e5405180630016019c6308cc501762fbc0a780bd090a3cd461d84551161)) (q (ReplayFast.packedGroup 6 0x440a021c04304ae010c31280571f11053631f84c30c85010e32686e724ba02a418d831d072a193402182d3006e05341e492530d4a2fdc32188ed0c490536054831b072a193402182d3030d04361a383b6808702a4352800500860432099c3ed1f11010e7298042821b02a418d818701520c6c18e803706321a940998155021a05343268bf71c6218f20aac64d072a139c2c9924503fe2fdc1648642829b02a40a6834710fd05362738c1a82730c9c077413381520c7418c864d0dce49740e3410f8ba6175444980368153043c36884e7015205947ca910e8153043c3738fff0ba6171c1ca84e71f1202a402e836901ee04ca054c10f1f12139c32686d1072a1abc16980a901ee0ff42ff40a9900a2dfc054413392be258a054c10f0c9a1b441ca84e70d5e0b4c2ff86250152015c0ed850e821f1b4400286e71ffe17542e98133072a139c357895f14ea17fc0a1810e826702c4085410f8c9a257c373822d0f76199c0a3410b82ce139c36891b118362a1c880402b816200cc00f802b00621ab42f3837e816302c407bc1670da211448d840b181962dfa048c3870126025c04a826b11422212026c3870132025c04a826b114a341a008c28300220a2a004c04d04fe00448de806d0dca024464f89e9076e34d40588093070e0024685888b110e157c43040b185e60d2c07b8a6f04be3aac4098df3094614c408e40919a8e013413f8011237a1bf41cb8b01076a0bd425e80b101ee01b40c280e1124a144404840b180da14246e7809182960e1c4318c44809b09fc008806d077e0e5c58080f905ea12f41c58395245e0ef469a871901c2402c04a83870c5202446758c071c1e3372008c6e5009a00441df80f7076e0bcc085827f0b6a27a40788e01109e364c05880e11ad6009c75c40b1870e02c2085cd4700220efc07b88450ca20edc17991611d5503165898b150dfd0226366842c809b0134136802d004200441df80f710260222026c93d00231bec062801104fa011617a867a80230e541c58d35072e1bec008800504fe1b94010822b13ee01145208088808b1c64085800302f601346158c3d187231140228a550f221dc412585dd08ae3102085c6fd09da351c288410982be265a062c27100221bf442f8109072a0e2c69a800504fe0312084c51100a23862062c6fb20e20e541cb87190dca13b40bd804d1212310a026c061018900460088ff9009a001408483970de2351c094410980220efa068c06112b2249a008c011009a00146b380d1021605340a384eb072e374c01b826d1025034606886fd0de2351c28440d18022374c6b383b705e6204a008c04d000a09fc37286a7047a04240a68323028e40dc1c58a09113e00446b381eb0c360fec04b8387126e02c6004813280230134084814d028e164c1de8b8b04e6004405840c98a22013409440a5821e32b204ec8bb013a0b3c4f88e1d05d201bc05285490ce902963868709157d0276384881d09a21b5488b8c9f05d21c3400280ef00da029408c81390ab6091c196879d102e256443b80c90f2e1eb418980c72186027470e806e813b238c4c3809d1589032654288bd00dd02961748159019200144ac870d0dae03bc063830b01a2055c91682531db20a7c1ee80a502a90346064870d02d20ba4384895901a2156c871806d114226fa0b4c0c9072a0ba4384865320b20e2440e822702ae05fa064c2e91ece164c1cb80c882b30eac80183ab1f2a392c34c8ff482ab27f4080414f9f2a261209ec05d129104ee1678a2a82672224167888a82571c2c063412983de1442006c13d025e0034564836680cb328c032412789d6108a092cee107350436274810c822b0424197408b8d6e022a023c171008e0d7c37289a48227021c0c9410d80660662081c64702750406372884081ff45f425e841281fb23c413040efa19e1b9450040eb8c9e04ca073c3ef1e95027e2738474813b117c0da90ed0402390c103879d0f2e1e7c41687ff0f5a1d94698856f1ec2077c34184e309ca0a4c14a809f013a18b425a871081cb0c2c1248e3d0f3a1e5c41687ad10de1c0c88940dd8c8e1ab42e3837d0fd20b82064c223229607ea063cc470dca28f2062c06d175903060aa8abc817b01b416740bb890a156a05cd1cf059d02de1fd84de816340d46b381fc815f0e5c01383a8814b136c2ef40a3a1fa17b2048cc8d07463262047c9ff0cba283a046c4dd13a5022e35e86c1158501d62fc8bb680e308d443840678d260ddc37f40658aae2efa031c0630b1a1e8c328858d201e1a4c5df83ad1d55018e031806508e2194443882ab074901962c6865100ca1ba437f8379099a16342c286e91cad0196348858d0b0213545e491cc80c719442c6838f0dd21bfc44980630d260e3c449865105a2306405784cd0aad018e1508eaa8093193c1c586ad0901011e03680470092018c3728a2a80c701b41b28005139d018603682cf0669012600286e500da012438689d2809301240234055871636f2024c06d06ca2442023c06d08d9010e0168097003a0264131864d0c85006601a802304c50056148830f06dd002e144801508aa12e40058c95008e00649088d4d00a2351c36681a300863a944698ccd0c260e1c6e84043a0da395200cc00b192a010c00c8d5118c100660218047186a332466184fb00aa331c1e28049002a115425c801909fe) (ReplayFast.packedGroup 6 0x6413185bd159200c42e88c69131e03846ef8c5f234e308435440759862223413140098086015c0b880090cf607dc5c48ef708aa1d5a004c04300fa015c4f486e5008e05c43378d4701f2272400482830ada013c00c84d108aa098c86580311ee6263c34c85b10a1216040eb80d104b9002602b81710011015e0218289182a09d41b88b890cf63bac73f8a6f02c1010e4f4804305161904144826f00ae007491491f104c5015e02182890c82011c9338057069609bc14589e900ea47c41cc801680eb010c3208171008e38fc08e828924ce015c1a586770096131c298405793d20edc1de80911b9e2c02021c17100ba011c37289e90086027c26880f100ae05c413f80a7010a11542678075201641441db40a7877e0ef458084cf2015027e0b8821502e20176004828280af0d044ac8ceb180e337445082d914aa267c4e287910f1e0a54716872d04ce002c13f8cb3014e3a440e880ba8087364c0c64037801a010c2f1874f006e139c1828f950b5e35ac82c40438086193463a88268087010c6d983950ca6497426b867b235e2b8a026c119023602b40a74037810e050402680371e2e368c04383950df225447c4812f150e23344b1831f112d013601b8f891b662a1c026839511262f0c4668d9d1e2e015c31c81f51ced015e01b8e651e2d013601a864d0baa013201bc87f006e368c6d9800d0c9a41643ed834d05520a8c1d9404d854e053201bc87f1b4636cc0068057006e3ae4026403787da017402b8037126e04fc1f684e70ebe368c1ca8a75063e027c6be9058813f14c42d48eda806f139c3af800d072a3e0c37c82d3059a3d641bd82ef07660a9489d803680af0fb4273875f00861abc02b86cd17be1d3c11c81631156357c2d7405780ba0fb4006809f015214c40b1805681533e546a5409f87da00340978057810e015c4b1405d87f636cc273875f0ef1015e06b882e809b36f47a68d890595010e6d9800d0086368c5d188a88087003437586e71c6e3ae434a84e70d421a747378305201637ca006c4e70da200340218057009a02c405980a900ba02d434e8e6f000a093402988c5013d02d602686af001a010c02b80b1016602a436884e7047215fc5ef81671bfa219402e83ed1abe16bc3a740a99e2e3e2489c86ef00b23ffc06984e701522f7a059c329016a030c71f80b1009a015c021800d0da2139c3578fff0afe1694026800d072a139c28790810df202ca05ac04d04ae38fc1ca823709ce010c3578e3f1f861b44026823900ae103405a850f01961eec6af80cf09b102d627380430d5e38fc7e18057081a02c42c980b50216052205ac4e700861abc71f8fc300ae10347c440b3a0b203cc1c440b18086494c92684c5016202cc05a925309ce1abc41089028167493492984c50d5e2b1c21986ef208902c69298da302ca013402b8043001a1b4427386af1b662f7c21285510d3a38dc737836d1bdd013602b8043001a1b4427386af0166059408680b117be013407b839304f10436059816500861b441ca84e70d5e3e2428486f90dde0b4c1668135048229d2058c0b10166494c02b83951da6414c4bf83c914f600dc37c8478816302cc0b284e71b6619644ad8ed9080602c207bc0930aa6200435440d3800a1692026c05700860034368839509ce1abc7c181331f123b2c37c86ef07fa03dc1698971009902ce059805700860034368839509ce1abc069810d1ffe051c7c181330df201320a3c00d021a02cc02180d300ae3ffc2a991bd0b4a027c11f8282821b034c8de80b300860034368839509ce1bb434e86ef05a639bc2848b7100a638dc4d783af01c210a4297804b1be5034e05980d30d3a1222069c0b309ce2f7c0b391bd1b66010c00686d1072a1abc7e1880d021a051c04f89a30f6e41045b8912d0df2034a0a3c0b30e9e036443285ae821b0e547c18f890df20ff41698036816748bc1ca80b31c7e08da059c3950166015c00686d109ce1abc329810d248a143c5f486ef1b323bf416681c9225a1e52086c0570086003471f86d10d5e116c7ff40b38ca60e543338147008604347ff839500ae003405989770bad02ce0598043021a3ffc0a385d113d5051e021810d01661b443578134821b02cc05884e7021902c61ca82d300861b44273853518360f242628ffb016202d637485ae8163139c35780b1134502ce1ca82d300ae010c36884e70d5e059c059805b1c7e39a42068037048202d40028052821b1bbc28440d38fda034a059d139072a199c054c1670291015e1ca865709ea0964169805702ce1b6c2f94057808613d47ff8a1d11a5014e0588146809b175c2a887ec8087416418d8319001a010c026839509ce19640598b9905f10136011801d072a139c5b886f90b2610144668f891b06034a021c6a1072a08dc18c800d0086493c92e8839159e2a9c1a6404380860c6c18e803706320c44350839509ce1be453d804d1b22071c0a38d6b021a202c72b8d1c809b010c18d82250d420e5418e80370d4a1b4427386af076e3bb41d78343221d010e3508395046e003443280d9063201b427385af18360d1c026400d8dce193400280a906360c740218053001a026401b83d124a6015a006c0a90c9a1a9432180970c7a010c18c86d102aa368c926800d1c61055602980a9063a193400280430dce015e92e814680a7010c02c864d00a6))) (q (q (ReplayFast.packedGroup 6 0x4c5ac8b4316522a8c0768183070e186403d8b3d0e4e0bd46ff8d8521ba2cba009c043001e11440318065164e060c37a8025098a135c379867b00e62d04020843b00f21c7c3a48df101662cd47958013056502ce0078b49070e01de37980b90cf5019602086f5004a131400784d70de619ec039843b01da019403b407385ee376a032c7271bfe03b4021800f08a2018c03283030de6003c33d82f509ae009416e8b5f070e097a032c04100ca2c9459d818305ba01ca032cdff01da0b6c18140638de619ec00784d7004a2d8c5a38b6f1e8203b41c387271a5a37fc42c8b5c80870d3c012400f8d16010c35786ab108e1a44012819500c611140328535089e003a032c1010d5e1aac49188470a52038458d40638086018c57680f3020203c2031c19502a6018c0658af680c7010c356868b0d561abc3488847020214d40598aea80872bec01286ad0d5e010c0318b4716c6102459f83c91dbe12145858a0b12aa2cac58e80b51665018e05d81948087065435686af008610245b04043832a2d845b386ad0d5e067424280250dea1a445a38491094203b45b48b0b0076352c2b38063144a25ec0e883de804b00940818b530dea1a3c34986f70d561a441db8c2101f6010c26780bd024a019406280e1044601d47978b510a26160c06b40c5984203ec37b86f50d5e1bcc358822906c603da021c6ab00861bd437b86f301c203140808b5082070094379806d24d203da080c6ab0d5e211c289830681730bd440940258d161a442998024816b0b040ba4025816a00945b540b5804a1bd4347868b0d261bdc34880b516a201b474289f3076e308405c85830ef606b479484b70aad02d605a8b50804b1aac35780250de603de067867a81e72bcc37b86ab0d5e1bcc35880f30a260c1c575810521e63f5c57482d515de0b0448440f38d561abc0c840f195d603860cf8c20817b03ec6c4400f89721bd437b86f3032a02f400780d10a26016c18384f681b70c1c58840d7813a0cda069cb1b0bf62c3a068c6ad0d5e114475240cf8dee14f2065cafd08922bea05ec44f08962d9205dc44d16dd02e635686ab02ed02d635880470d5a1aac0308af48167016c75240b18aaa0982056ce3d018d02a65d480871435029e1be82e080df01bc8bb878b2451028e7828136809f013c3688c9f014e1c3438486d511de27a44df8011115e028c05480ad1cb624ea056c06f08d620e2054c6d50e1a26fc00888af0c9e1ab44778561074e365c27380eb02ba1a343c5892f18ee1ec47cb8a8d22b2445c20f8a2109a5028e36a870d069201b438489e9137e00444578c9f014e1b8435b8ad90b6a439415791170522339a027c70d069201b43848abf11de1ae405186e1129602744ba881d0dce191c3d9806f1f2e2b5402789e9137d029e38680c681471ae42a686e080eb01d45a84097952e26b41488a38802f171435686cf012e0e1c2da80170bd61bb413b88371b56109c5d4409f8312069c57a40178d9e16d44c08e3f07de025c1c383ff15923f041a485c50d5a3a8400b8ba8812f171454a8c3100da2d5c2e286ad0d9e109c3068837012e19247298ba6812f01b457091051a0e2b8421d85c50bb211542288b9d0bde47fc67d8f9f07d2301a00bc1111372005c0d68af48007001400140918ba22c7a042ca2b1446150c50a408182461994195405780ae323a02ec70d00b901fe15e82c1194101d61838b1280bb03bc48981388073193c1c881c3004e0ccc2e380a306fa00e202bc5c70f160fe42cb4011809e1b5438280bd00ae004201ccda51ae5004638480110e1a00e456c4057802202e486786d5049215dc3868309061604ec64f80c680230014167834900da1b5464f80110e12433c124870d21d6311c2fe8a8c80231c24167834900da1b5486782490c0621344fd8010809f1c3438481d10cfe0d2403686d5000a03bc1248c9f018e0c2c035857713b100461a4806d0dc21a0433e8c7a80170b3c4f84007875a2b3c8274003808e05c4001838b076e0eb41df8c9f01f608a49368547102601246dc8eab081212e4372892319f233f406d82cf020210fc6854003809e0024425804702e21b940018069002201744f48bb90cd6001c0058057070e1d9c7558dcf148203e45328289069609bc1cc8188801727a402e84d118ee04c40058d47010204a40f789051889002e144828b046634d41cc88a102123112003c9e900220ce4372884b0c520d2467580570876134463b855b180e0abc07488a119ba0b6474e8231000e002c8f2827f1739015e02b8d0b106a152a02ec3af11650046372884b0dce3fe46b58acf0452033c08e88130022015e0a58357091500462c5800d09ce16bc0818e88800705c4004804f008e0dc4372884b13d2190403e8d470e32216c00880c9055e052c2768c3d1872000c62182bd1211013e004877500ae369c004877500ae01a40b8804f13d201fc462805c80af0dc417e8bb8809f00244258641072e0edc0048069075e013c40988c50515013e1cb83b7075e0efc00486e70c8e1ecc3ba81d10c52011c0b88043124639ac19d8ce9180a07b40f28e0f19b6025c6c4811d0ece274408b805f021d010e357892316a100260b889e90086015c0488009005a00741b88263245d00260b8804300ae02444f48009245e013c03a866f0ce20212048cd471391021602782770d9e) (ReplayFast.packedGroup 6 0x100c057403f870e03ac2c98107000a03dc021827504ee09c4487803f0d9a182c4a083cb109e445c1948add0fc20ac48f1816d0252351c2a3854b07662dcc0a2844101d900fe07b804304ee09d41c380eb020e00140b0803f1d56103201fc03f052d058607b804304e209dc00283872422250401f83cf0c2100fe33c803f1c7e029a021c10701ee010c34c86a309ce289a021c38701d6164c083816109720f249088d690652368c6a38e3f00860a120b0c0f70c2a12f433886791c6a1eca083c0f7070e0ff422881070c363dcc13886950c2a19e43d9410787f613444f480f707fa11445028005115e135c26783ed070e0f740ac81370a16041c093c84b1b35041e09f80bd020e16c40938275131d056662d884f222e17044ae870518ba24fc05082490a7d03de07b86e5023a03740ac415f80d2012a06ec005013a27a407683dd09a20fec06e88af068a20643f1848f02c20172007c00f068903de372811d07ba1c2c0af84d107f603dc45789e9000a03bc383834510321f8c24790e902c3164c00280b10a8e00220afc6e502b30e1c0aa84011dfa47c425e867705fa01a407c882e82af002c09b850a817702ec63c834482ab047400888ae82a712dc62d414f9452034c2cd80d6829b04dc284414b882e06520a4c5670b5d051e2b381cc807b160c01e413f8b0e00f209ec471007904ee0e2803c8273070c01e41378b1600f2029c05b00a501063258040826b1b3414e4127812a097a080c5d3024d03a62d890070b5d00268f180090251012602488ae80ff04d403f8bf305762ff203fc07f057d01ae1f08194809f22bc0358101009e22bc12486c30616170c09b803d01d21e6c40a87eb0c660d1408c88dc81d30924148830b0f0e1ebc41582c505860dcc88991291c1a03a40db83a1112104de124830b09d2162c4dd87af10560dcc3b98e0c816f0c2c18480b681973fcc065413599422f9415e8ca88267204c17991d50ead04c6036815b00a9044638580fa800f1c2c003401b8b32006c0884007800e230a060c007018104be0038a8e812f001c04b409f800e027a046c007011904a60038af4810b001c042404d800e0132047c007011d0496003824e823b001c1a04117800e08ea088c007066d043e0038316821b001c913410b800e38ba084c007117d040e00388988203001c43e40ff800e23aa07ec00711fd03ee0038abc81ef001c54540f3800e2752078c00713a503b600389cc81c3001c44540df800e28aa06ec0071535036e0038a4481af001c56140d3800e2b7a068c0071469033e0038ab0819b001c51c40c5800e268205bc007142502b60038a3a813b001c507406f800e25aa02ec0071325015e0038996809f001c4b340458ce23aaa008c61d0329002e274803c800f0314008838b0dd602b464f91f10c9e151c00584cf00de493c8bb8057000e19da008c0450022013c4f8404586e2002c0628045015a0fec4538f8b0df2033418081051305011602286b5015a002c06280b70f160274370884d0f322e4c123800500b902b64f486d521d603140568339019e15540ca87091c3a11a48f8815b0ce2204a067c0c5015a2e4c12389cb06121aec0228a0d0f421c2438688550dc2256426f80dd07ba187c4c640ad818a3c14027c04f109a1e6400280450e1a327c5c982470159032e2ae8194818b1b5400888ae815b02b4077404580da0112054cdd1015100464f4870900222f4205ec581007900ee857803c807300e401d40618ca20182058c397016102ee124832c8003000409e40b98002156205ac0011c05029600080a4816700042ed40b180020cea053c001241101ee0008aba80f300046c640778002403a03ac001048101ce000823880c3000437f405580c20152031c00112c101560238af480170114002800b032a0154694806312b21b544ae80fd1f2d01962c6803c80c7002c2e392570016018c000885b216a193c248849d201e3ec2031c00b0b8e394c02a8d29032a02c432780051726019448a85731ef63b9c33680ff131232ac1c58dcf07723d644ed806280cb216c005406380161b54694870480ab002c5c1800b0097193c33d84bd1caa2ad45328055077d01160028360808700044cc89488083037c121403d8dca06fa01dc5c7014d00961f1819480270f940d98500801f3c742474001926600040368e85019d00060078001010e2d44000868b0d561abc35886910322144c03a91fb020a115429a400f800206545aa800f169601440688b4d08862d42007cb55032a11245a840018002003c37a86f30d2219ec26884d70026457c2c382fd0f11004e379867b1c620092000c0252142000404a800f004a1bcc33d84d705e2097a000c0130d1e1a2c02186170d561bcc321800115f22bc40208afc80031bdc349800f00261a3c34580430c2e009437986431266012c1c184c9012a10ec37a86ad0d5e1ac401d84d709a2097c16b85b10a260a1474682b905a2404c02291e5007a2c3c27b80d30001011606d8b468077009437b8693001e004c347868b0086185c37986431266012c1c1803b012a1aac26b825f05ae01145a28b49166a01062fd8178807700f4020803b1632404c584404581da003c21d90ba8087003c26b802509761bd437980451bb5004e144801315fa0e1c03b800e80270094262800f08761bd4379804309ae114433d806300e6)) (q (ReplayFast.packedGroup 6 0xc09480070022212c88b85c1016e19ec006865b01a61c1c00a80c6802304740ad801121d6009c382400d800e009400289e9002e22bc02489a5048e18a42e0867b0cb600f4195870b001900860038371000604a41db89f31d7237e401091cd1e110086099815a800f009400b88af009226941238c9f01460c24010893f000e43aa00bc64f000647c409484bd002e00a403b4017a3e2196c0018129004a00144f48049134a091c0289117002e047493785c3039602dc01e832b024a00340378015011900f688b879d105a18bc01e8c5c802f0094001812913d2014400b91f1097a193c02489a500a601b413d8277182a240c00d80831cf20454622405393d2000c094805123e219c4012801706e23aac0254017a3e212f4327808705120bd433b801701ce0dc405440518c9e27848f8884b00d2056c1ba404d98ba445c871803d187101260018062804b000c09491e311522e4c8758049115e009400289e913ae0cc48d982490fba09a488b884b02a90126001812911522e4c457802523c600146d8800512ba00fc38291250af500f60858291025500de71e806f065900ae005813702ae14241f68151027e1f9c01e4007864a001c1f2832b224a1e7c3f78012805300a45e3402187161bac030806509a2008438580ff00f9009e012826880430c2419280cf00ba03f449d8081007e012200dc325000f001c006c04d019d0006371802709ce006c0008005004e0e1c010800d09ce01f44c58021001a1b8c0138155005604d400289e91e2e3e0c48b81a105150006010800d0dc6009c0aa80010b26368c044802a8037006c31d4027801a030c02880271b461b8c01088af001a27a4016cc5d127e00fc382806b08e5009e3718021115e000402a89e9005a164c013803718b901462c88051093e3c5a028c59100ee16443718021115e00044ad8f8307ba04644f48c5d12ba00fc83180b7224d00fe4ae824900f100de058895d222e02dc84d402d8dc604a40238021115e0034382802d02362572016cc5d12ba016c49f402b8042003403d402182ba0034000804a801b00040068f8b114e460c27e86fd026e1a942e580590042355483784290291008608281210a710036010874f001a3e0c09b84cf0291003600280210e9e139c5ef838d08561b3400085e30dc622bc2688037060a0414492875f028211642678d9b07ba141c0ac80e9001a00ac0e340218002056c021401da22e03c402b809d01e6023c00a400d812a026407440019b4e000401f815d249a494c262800d07f63afc32781131829003601f924d24a6131478b8149026d000600286e3000200c401084e700a61bbc00685910b2602fc368807300ea04dc37e888f028e00b2000c053001a007437786d109ce014400c8001119a00fa028c05100a6164c36884e7193e241c78f405180a61644006859300a2147c7fc402d915e3174382809b0059014602985930e0a024c4578051013709244ae4093801a3172028c0530b22003409b86fd005b00b4895806d00a22f8a016c06d036a31f200ec0530b2204dc2c986fd001a0254016801d012649ac13186e301c2228c084810d17ae4032029c6e300a6368c01f40539f06026c0298f168137003404d806d1e2e494c1ee83c9013e0e4c43c409f915e0e1c451810d0b46040a04dc0271f063c5c307805280df01bc09180ac812f117c04b403993d249b401c802680c7478c094402780c6151c00291e300aa04a44f4802700f222bc42590eb134a047404d83e5127d026e08f80ba80f7139c5b890d280f327a462e40398072009a033c0d501b20d6202dc06b20e9014606280a10199013604e812300b9010e372803f800604a2015c13b00f5007e005804c803700fc015801b003e014402d804300ce03540b78623025208a40c440678086006c20388af0806008c01f80f5020e03dc1c384d92162019c011801f004225a412d8b01071e4522033c00507ba0564005812700bd010e002801b080e22bc2018023007e03dc1ee804313d20564273813716e1010e25d84b90e79006e0158107000a03dc021801b0d9a019c03c869d0b8a02d203cc1070056010c00d806701ee1b340028079081a02d446d8b9f1c6d01e600d80f71b82041c015804300ce1b341c383f50b6a3bf472a84d917520ecc07c8e371852029404f406781ee1b34273838700ce0fd42e28c3280cf1bac27380f7070e414c769840d0ef207745fb80b3052e370433c806702921cf2033c6eb026e019c09f401b81ee48445028043005600fc07a8107000a3bf4858801b0766026c8298ed3081a2fdc19181c7109e017c2c491170e0a24fc03c89e908be28a462e84d301b5026e0838efd00560ecc8f884bd14c9006e021810721623bf407b9211140a00ac01f80f50036012c457401b800a17648298ed3081a2fdc427801b00be01e688b8005127e27a422f801905623174606809b19c5017e09b80bc808b04bc07d404381ee127c26a84cd1cf100ae01f8107000a03dc1c3833d04ee010c015840107e22b24022890300a60da2022c0f7020e00fc19e804300560e1c13b9211008a1852015c2770d9e0e1c01592111da2185485b9053097a19c471a8078805709dc1c388db081a16d40158ba8808709dc5cb403f820e03dc2c9803f0046100c0a1805f0086366c0a9812d02720e445684043807e03dc427805f0286) (q (ReplayFast.packedGroup 5 0x123c78e8fda801b001c005800122f209ec025400b93d23174006800f0016001c4f4800122ae193c5c991f1228645640388f9f24de40b455a84cf216203ac1228013029e0052006c00f000a003401c8008801b001408e800f000e002c01388af0002022c88b85c3007e24fc4ae800d0cba15ac00e801102b6006c0944011915e04740aa8010803b1c2c0368c9f01ca031a006c9e900160034007801d18ee000c094815b115201b464f90e302162fc200ec00b115e27a4010400b800e000402280030252478c00389e9001e00045c184d102aa00144578a07023a022c88b85c30296002c036801d18ba0924027810f0629002e08e84d10296000c094800700022e0c2c89231140e001400789e9169e01848588cff029e002c01d801321c205f484f803101c6126c15a807f18b9006e0238007026e002c00f850907ba0fec05d88ae802f001c00080d701a601740cd80d0801f047400380170f1622bc2df800101161b9c002864713d21ecc26784d7001e027407e80d701a60374076805d0492006c0118db901b5008e71e87970ffe1c6c72784db0299006e00380170f160014098400f8046005c00386e70c8e1ecc4f4878b115e134400d811d000a000449f895d18ba1c14385800f01fe031c1ee80cb010e04a429380c901be279409b40238c8e005c00386e70f6613444f48c770002327c03b815b026e04a40b6814f0432003438580c117a9005e3238023000e27a450380410002006c21a811d004a053c10c802900da005c67f4029800a2574003802313d2281c0208025004e138408e814b000208640a78b83115e16fc0aa808b003610d405b8cff107a20fc40f87f30c021474290833f0109009e00380010089009600085b1027a004a010c1550041008e0af88af000e055437387b313d20086002802c8037010c00d85d3000e13ac0178035004204043aa86f9178e18f2010c01b0ba6001c275800100420f6c28484370df2019a010c01b0042327c4f4828c8043001c1fa88e9008613ac7b3801b0ba6008c019802f006a1b9c00280010da6029c05c80ab017e477c0108137027e004c1c085b109921912010c005115e001c000814f043200fc0068bea803727a423786e7000a001c32387b30d9622bc00d81550059006e00286cb004600d413180070dce191c3d983cb11520d4200bc1170296044200ac00d222e2fe404b8c0c8027002c02f401182960c52006cc5d0e0a028449f4007800e0094002804913d2005c0718bdd115e2694123800d00da00dc00d879d0f3e43ac02688170fde212c009811d127e3ecc2688154801b028c00686fb0041003600b88af004a27a412389a50092) (ReplayFast.packedGroup 3 0xdca002c0028007000227a400187150b22134400486cf245e09dc19e801901221f82004c0030016194433d8671000e281c1b88eaa80070024005800d000630540438128801b01240058009001a001c4f48005001e027407e8017025222a4043828900fa038c4ce82711321003e004800f0e1603fc1c584d7099e239a007c0a3000e00040228005001a001c024893f12ba02dc005884b222e00244578079001e017406d85710055003e005884b222e04ac1488631249100260038005001e164c01c80b10011003e005884b000a00344578079222e24fc03580110e160274007805c802303bc874800f8492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30549 : (runProg 6 (evenMask 217) (s30549,get4 s30549 0) p30549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h92 h96 h104 h108 h112 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z704,(R Z5401 u112 112),Z704,Z704⟩,⟨Z1755,(R Z6989 u88 88),Z1755,Z1755⟩,Z2637⟩,⟨⟨(R u84 Z183 84),Z4116,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5719,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z1922,Z7329,Z1922,Z1922⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),Z4739,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6032,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7752 u92 92) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 Z3219 64)⟩,⟨⟨Z554,(R Z5022 u112 112),Z554,Z554⟩,⟨Z1490,(R Z6738 u92 92),Z1490,Z1490⟩,Z2342,Z3519⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z783 u32 32),(R Z5474 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1791,Z7070,Z1791,Z1791⟩,Z2680⟩,⟨⟨Z267,(R Z4344 u112 112),Z267,Z267⟩,⟨Z1051,(R Z5760 u127 127),Z1051,Z1051⟩,⟨(R u104 Z1963 104),Z7505,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2960 121)⟩,⟨⟨Z458,Z4840,Z458,Z458⟩,⟨(R u121 Z1280 121),(R Z6162 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,(R (R Z7838 u108 108) u116 116),Z2215,Z2215⟩,Z3352⟩,⟨⟨Z574,Z5233,Z574,Z574⟩,⟨Z1564,(R Z6859 u108 108),Z1564,Z1564⟩,Z2413,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5579,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z7129 u92 92),Z1822,Z1822⟩,Z2769⟩,⟨⟨(R u7 Z304 7),(R Z4552 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5806 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z7588 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z483,(R Z4876 u112 112),Z483,Z483⟩,⟨Z1358,(R Z6498 u88 88),Z1358,Z1358⟩,Z2246,Z3413⟩,⟨⟨Z632,Z5301,Z632,Z632⟩,⟨Z1659,Z6894,Z1659,Z1659⟩,(R u57 Z2512 57),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z5686 u127 127),Z909,Z909⟩,⟨Z1893,(R Z7217 u92 92),Z1893,Z1893⟩,(R Z2848 u56 56)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4648 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1141 7),(R Z5859 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z7670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3095 u58 58)⟩,⟨⟨Z522,Z4947,Z522,Z522⟩,⟨Z1398,Z6602,Z1398,Z1398⟩,Z2262,Z3447⟩,⟨⟨Z679,(R Z5366 u112 112),Z679,Z679⟩,⟨Z1724,(R Z6942 u108 108),Z1724,Z1724⟩,(R (R Z2582 u54 54) u58 58),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z5410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,(R Z7005 u108 108),Z1759,Z1759⟩,Z2656⟩,⟨⟨Z189,Z4232,Z189,Z189⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R Z5734 u112 112),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z7358 u92 92) u108 108),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z421 65),Z4774,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z6070,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),(R (R Z7763 u92 92) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z558,(R Z5038 u112 112),Z558,Z558⟩,⟨Z1498,(R Z6760 u108 108),Z1498,Z1498⟩,Z2347,Z3531⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z806 u79 79) u112 112),(R Z5490 u112 112),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1796,(R Z7084 u88 88),Z1796,Z1796⟩,Z2719⟩,⟨⟨Z285,(R Z4396 u112 112),Z285,Z285⟩,⟨Z1058,(R Z5772 u112 112),Z1058,Z1058⟩,⟨Z1977,(R Z7515 u88 88),Z1977,Z1977⟩,(R u121 Z2964 121)⟩,⟨⟨Z464,(R Z4848 u127 127),Z464,Z464⟩,⟨(R (R Z1311 u30 30) u58 58),Z6202,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2233,Z3359⟩,⟨⟨(R Z594 u108 108),Z5256,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1578 u32 32),(R Z6878 u108 108),(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2438,Z3585⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z5663,Z882,Z882⟩,⟨Z1832,(R Z7141 u108 108),Z1832,Z1832⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z315 7),(R Z4562 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R (R Z5822 u112 112) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R (R Z7593 u92 92) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z488,(R Z4887 u112 112),Z488,Z488⟩,⟨Z1381,(R (R Z6526 u88 88) u116 116),Z1381,Z1381⟩,Z2250,Z3422⟩,⟨⟨(R Z647 u79 79),(R Z5306 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1689 65),(R Z6899 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2541 121),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5692 u112 112) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z7235,Z1899,Z1899⟩,(R u120 Z2852 120)⟩,⟨⟨(R u7 Z337 7),(R Z4666 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z7693 u88 88) u92 92) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z540 u79 79),(R Z4965 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z6658 u108 108),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,Z2310,Z3469⟩,⟨⟨Z684,Z5376,Z684,Z684⟩,⟨Z1735,(R Z6955 u108 108),Z1735,Z1735⟩,Z2605,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R Z5424 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R (R Z7032 u108 108) u116 116),Z1763,Z1763⟩,(R Z2660 u116 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5741,Z1032,Z1032⟩,⟨(R u104 Z1951 104),(R Z7392 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z428 65),(R Z4792 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z6126 u88 88),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2188 u108 108),(R Z7783 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3319⟩,⟨⟨Z562,(R Z5053 u127 127),Z562,Z562⟩,⟨(R u126 Z1536 126),Z6794,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2391 126),Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5502 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,(R Z7091 u108 108),Z1813,Z1813⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z290,Z4473,Z290,Z290⟩,⟨Z1072,(R Z5788 u127 127),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R (R Z7527 u92 92) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z472,Z4862,Z472,Z472⟩,⟨(R Z1336 u92 92),Z6370,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R Z2237 u108 108),Z3378⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5270 u112 112),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1590,Z6886,Z1590,Z1590⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z5670,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1845 104),(R Z7167 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u71 Z319 71),(R Z4594 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u88 88),(R Z5839 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z7602,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u121 Z3060 121)⟩,⟨⟨Z492,Z4928,Z492,Z492⟩,⟨Z1387,(R (R Z6554 u92 92) u108 108),Z1387,Z1387⟩,Z2254,Z3428⟩,⟨⟨Z652,Z5321,Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z6906 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2548 121),Z3647⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨(R u84 Z947 84),Z5700,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1905,(R Z7287 u108 108),Z1905,Z1905⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z361 71),Z4688,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5978,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z7728 u88 88) u108 108) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3199 126)⟩,⟨⟨Z546,(R Z5001 u127 127),Z546,Z546⟩,⟨(R (R Z1470 u30 30) u61 61),Z6713,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2320 u46 46) u61 61),Z3491⟩,⟨⟨Z693,(R Z5383 u112 112),Z693,Z693⟩,⟨Z1743,(R Z6972 u92 92),Z1743,Z1743⟩,Z2611,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,Z5458,Z771,Z771⟩,⟨Z1787,(R Z7049 u108 108),Z1787,Z1787⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5749 u127 127),Z1046,Z1046⟩,⟨Z1955,(R (R Z7451 u92 92) u116 116),Z1955,Z1955⟩,(R u121 Z2956 121)⟩,⟨⟨Z440,(R Z4806 u112 112),Z440,Z440⟩,⟨(R u121 Z1274 121),Z6138,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R (R Z7813 u108 108) u116 116),Z2198,Z2198⟩,Z3326⟩,⟨⟨Z566,(R Z5207 u127 127),Z566,Z566⟩,⟨(R u126 Z1544 126),(R Z6841 u92 92),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2401,Z3564⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R u65 Z847 65),Z5540,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,(R Z7108 u92 92),Z1817,Z1817⟩,Z2761⟩,⟨⟨Z295,(R Z4512 u127 127),Z295,Z295⟩,⟨Z1076,(R Z5796 u112 112),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7568 u92 92),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z479,Z4868,Z479,Z479⟩,⟨Z1341,(R Z6412 u92 92),Z1341,Z1341⟩,Z2241,Z3386⟩,⟨⟨Z620,(R Z5292 u112 112),Z620,Z620⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z6890 u88 88),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,(R u64 Z2464 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z5676,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7198 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z326 71),(R Z4619 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5846 u112 112) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 Z2078 104) u112 112),(R (R Z7641 u88 88) u116 116),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u64 Z3088 64)⟩,⟨⟨Z515,(R Z4936 u127 127),Z515,Z515⟩,⟨(R Z1391 u92 92),Z6570,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2258,Z3441⟩,⟨⟨Z663,(R Z5356 u112 112),Z663,Z663⟩,⟨(R u65 Z1704 65),Z6920,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z3663⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4092,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z958,Z5709,Z958,Z958⟩,⟨Z1914,Z7308,Z1914,Z1914⟩,(R u120 (R u104 Z2907 104) 120)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4716,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1177 u88 88),Z6002,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,(R (R Z7744 u92 92) u108 108),Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨Z550,(R Z5014 u112 112),Z550,Z550⟩,⟨Z1481,Z6728,Z1481,Z1481⟩,Z2330,Z3503⟩,⟨⟨Z700,Z5395,Z700,Z700⟩,⟨Z1750,Z6979,Z1750,Z1750⟩,Z2620,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R (R Z5402 u112 112) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R (R Z6990 u88 88) u116 116),Z1756,Z1756⟩,Z2651⟩,⟨⟨(R u84 Z184 84),(R Z4120 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R Z5724 u127 127),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨Z1923,(R Z7333 u92 92),Z1923,Z1923⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z398 1),Z4745,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6034,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7753 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 Z3220 64)⟩,⟨⟨Z555,Z5027,Z555,Z555⟩,⟨Z1495,(R Z6744 u108 108),Z1495,Z1495⟩,Z2344,Z3521⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z796 96),Z5479,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1792,(R Z7072 u92 92),Z1792,Z1792⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨Z268,(R Z4368 u127 127),Z268,Z268⟩,⟨Z1053,(R Z5768 u112 112),Z1053,Z1053⟩,⟨(R u104 Z1965 104),Z7506,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z459,(R Z4842 u112 112),Z459,Z459⟩,⟨Z1282,(R Z6164 u116 116),Z1282,Z1282⟩,⟨Z2226,(R (R Z7849 u108 108) u116 116),Z2226,Z2226⟩,Z3353⟩,⟨⟨Z577,Z5248,Z577,Z577⟩,⟨Z1566,(R Z6861 u116 116),Z1566,Z1566⟩,Z2423,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R (R Z7133 u92 92) u108 108),Z1826,Z1826⟩,Z2770⟩,⟨⟨(R u7 Z305 7),Z4554,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5816 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z7589 u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z484,(R Z4882 u127 127),Z484,Z484⟩,⟨Z1364,(R Z6502 u88 88),Z1364,Z1364⟩,Z2247,Z3415⟩,⟨⟨Z635,(R Z5302 u127 127),Z635,Z635⟩,⟨(R u1 Z1663 1),Z6895,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R Z5687 u112 112),Z915,Z915⟩,⟨Z1894,(R Z7223 u108 108),Z1894,Z1894⟩,(R Z2849 u56 56)⟩,⟨⟨Z334,(R Z4649 u112 112),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5862 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z7675,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z523,Z4950,Z523,Z523⟩,⟨Z1404,(R Z6614 u108 108),Z1404,Z1404⟩,Z2264,Z3454⟩,⟨⟨Z680,Z5371,Z680,Z680⟩,⟨Z1726,(R Z6949 u92 92),Z1726,Z1726⟩,(R (R Z2585 u54 54) u58 58),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),(R Z5411 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,Z7019,Z1760,Z1760⟩,Z2657⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R Z5736 u112 112),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7359 u92 92),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z422 65),(R Z4777 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z6086 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u108 108),(R (R (R Z7764 u92 92) u108 108) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z559,(R Z5040 u112 112),Z559,Z559⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6775 u108 108),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u126 Z2380 126),Z3534⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z5492 u112 112),Z811,Z811⟩,⟨Z1799,(R Z7085 u92 92),Z1799,Z1799⟩,Z2735⟩,⟨⟨Z287,Z4408,Z287,Z287⟩,⟨Z1060,(R (R Z5773 u112 112) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1990 7),(R Z7516 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z467,Z4857,Z467,Z467⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6218 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2234,Z3372⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5261 u112 112),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u96 Z1580 96),(R (R Z6879 u108 108) u116 116),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R Z2449 u79 79) u112 112),Z3586⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z5665 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R Z7148 u108 108),Z1833,Z1833⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z316 7),(R Z4564 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u88 88),(R Z5827 u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u104 Z2057 104),(R Z7594 u92 92),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 Z3048 121)⟩,⟨⟨Z489,(R (R Z4888 u112 112) u127 127),Z489,Z489⟩,⟨Z1384,(R Z6538 u92 92),Z1384,Z1384⟩,Z2251,Z3424⟩,⟨⟨(R Z649 u79 79),(R Z5309 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1692 65),Z6900,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2542 121),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4048 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5696,Z943,Z943⟩,⟨Z1900,(R (R Z7244 u88 88) u108 108),Z1900,Z1900⟩,(R u120 Z2854 120)⟩,⟨⟨(R u7 Z339 7),(R Z4668 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5958,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z7695 u88 88) u92 92) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z541 u79 79),Z4977,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,(R Z6690 u108 108),Z1447,Z1447⟩,(R (R Z2316 u46 46) u61 61),Z3470⟩,⟨⟨Z689,Z5380,Z689,Z689⟩,⟨Z1736,Z6956,Z1736,Z1736⟩,(R Z2607 u116 116),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z5429,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,Z7038,Z1764,Z1764⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4288 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R Z5742 u127 127),Z1038,Z1038⟩,⟨(R u104 Z1952 104),(R (R Z7393 u108 108) u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z430 65),Z4793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z6130 u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z7793 u108 108),Z2189,Z2189⟩,Z3321⟩,⟨⟨Z563,(R Z5056 u127 127),Z563,Z563⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6795 u88 88),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u126 Z2393 126),Z3548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z5505 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z7092,Z1814,Z1814⟩,Z2746⟩,⟨⟨Z292,(R Z4488 u112 112),Z292,Z292⟩,⟨Z1073,Z5790,Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R (R Z7529 u92 92) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨Z473,Z4863,Z473,Z473⟩,⟨(R Z1337 u92 92),(R Z6386 u108 108),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R Z2238 u108 108),Z3382⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨(R (R Z1605 u79 79) u127 127),Z6887,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R (R Z2453 u79 79) u127 127),Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5671 u127 127),Z897,Z897⟩,⟨Z1848,(R (R Z7168 u108 108) u116 116),Z1848,Z1848⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u71 Z321 71),(R Z4596 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,(R Z5841 u112 112),Z1127,Z1127⟩,⟨(R u104 Z2069 104),(R (R Z7628 u108 108) u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z3069 u127 127)⟩,⟨⟨Z493,(R Z4930 u112 112),Z493,Z493⟩,⟨(R Z1388 u92 92),(R Z6558 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2255,Z3430⟩,⟨⟨Z653,Z5325,Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z6913 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2550 121),Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4064,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R Z5701 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1908,(R (R Z7288 u108 108) u116 116),Z1908,Z1908⟩,Z2863⟩,⟨⟨(R u71 Z362 71),Z4703,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5986 u88 88),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R (R Z7737 u92 92) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z547,(R Z5005 u112 112),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z6717,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2323,Z3498⟩,⟨⟨Z695,Z5388,Z695,Z695⟩,⟨Z1744,Z6975,Z1744,Z1744⟩,(R Z2612 u116 116),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z779 u32 32),Z5462,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1788,Z7056,Z1788,Z1788⟩,Z2668⟩,⟨⟨Z247,(R Z4310 u127 127),Z247,Z247⟩,⟨Z1047,(R Z5752 u127 127),Z1047,Z1047⟩,⟨Z1957,(R (R Z7484 u108 108) u116 116),Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨Z452,Z4807,Z452,Z452⟩,⟨(R u121 Z1276 121),Z6142,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z7827 u108 108),Z2207,Z2207⟩,Z3327⟩,⟨⟨Z569,Z5220,Z569,Z569⟩,⟨(R u126 Z1545 126),(R (R Z6844 u92 92) u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2402,Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z5549,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z7114 u108 108),Z1818,Z1818⟩,Z2764⟩,⟨⟨Z296,Z4516,Z296,Z296⟩,⟨Z1077,(R Z5798 u112 112),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7577,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z480,(R Z4869 u112 112),Z480,Z480⟩,⟨Z1346,Z6414,Z1346,Z1346⟩,Z2243,Z3388⟩,⟨⟨Z621,(R Z5294 u112 112),Z621,Z621⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z6891 u92 92),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,(R u64 Z2473 64),Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5678,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z7203,Z1871,Z1871⟩,Z2825⟩,⟨⟨(R u71 Z328 71),(R Z4620 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5848 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z7648 u92 92) u108 108),Z2083,Z2083⟩,(R u64 Z3089 64)⟩,⟨⟨Z517,Z4940,Z517,Z517⟩,⟨(R Z1392 u92 92),Z6574,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2259,Z3443⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5357,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,(R Z6922 u92 92),Z1706,Z1706⟩,Z2563,Z3670⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4096 u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z961,(R Z5710 u112 112),Z961,Z961⟩,⟨Z1919,(R Z7309 u88 88),Z1919,Z1919⟩,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4720 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6014 u108 108),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2151,(R (R Z7746 u92 92) u116 116),Z2151,Z2151⟩,(R u126 Z3208 126)⟩,⟨⟨Z551,Z5015,Z551,Z551⟩,⟨Z1484,Z6731,Z1484,Z1484⟩,Z2332,Z3505⟩,⟨⟨Z701,(R Z5396 u127 127),Z701,Z701⟩,⟨Z1752,(R Z6980 u116 116),Z1752,Z1752⟩,Z2623,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5406,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R (R Z6997 u92 92) u108 108),Z1757,Z1757⟩,Z2652⟩,⟨⟨(R u84 Z186 84),Z4200,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5732 u112 112),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1924,(R Z7339 u108 108),Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z415 65),Z4749,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z6050,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2171,(R (R Z7755 u92 92) u108 108),Z2171,Z2171⟩,(R u64 Z3221 64)⟩,⟨⟨Z556,Z5034,Z556,Z556⟩,⟨Z1496,Z6749,Z1496,Z1496⟩,Z2345,Z3522⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z798 96),(R Z5480 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1793,(R Z7078 u108 108),Z1793,Z1793⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨Z269,Z4380,Z269,Z269⟩,⟨Z1054,(R Z5769 u112 112),Z1054,Z1054⟩,⟨(R u104 Z1966 104),(R Z7508 u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2962 121)⟩,⟨⟨Z461,Z4843,Z461,Z461⟩,⟨Z1288,Z6182,Z1288,Z1288⟩,⟨Z2230,(R Z7850 u108 108),Z2230,Z2230⟩,Z3355⟩,⟨⟨Z583,(R Z5251 u112 112),Z583,Z583⟩,⟨Z1569,(R Z6865 u108 108),Z1569,Z1569⟩,Z2426,Z3581⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z5586 u127 127),Z859,Z859⟩,⟨Z1827,(R (R Z7135 u92 92) u116 116),Z1827,Z1827⟩,Z2771⟩,⟨⟨(R u7 Z306 7),Z4556,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5817 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z7590 u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z485,(R Z4883 u112 112),Z485,Z485⟩,⟨Z1378,(R Z6506 u88 88),Z1378,Z1378⟩,Z2248,Z3417⟩,⟨⟨Z644,Z5303,Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z6897 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z5689 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,(R Z7227 u88 88),Z1895,Z1895⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z335 7),(R Z4652 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5868 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z7682 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩,⟨⟨Z529,(R Z4951 u127 127),Z529,Z529⟩,⟨Z1410,(R Z6622 u116 116),Z1410,Z1410⟩,Z2266,Z3456⟩,⟨⟨Z682,(R Z5372 u127 127),Z682,Z682⟩,⟨Z1729,Z6952,Z1729,Z1729⟩,(R (R Z2586 u54 54) u58 58),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z5414 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z7024,Z1761,Z1761⟩,Z2658⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4252 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5737 u112 112) u127 127),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7360 u92 92) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u65 Z424 65),Z4782,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z6094 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2186 u108 108),(R (R Z7765 u92 92) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z560,(R (R Z5041 u112 112) u127 127),Z560,Z560⟩,⟨(R u126 Z1533 126),(R Z6783 u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2382 126),Z3545⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5493 u112 112) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z7087,Z1805,Z1805⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z288,Z4416,Z288,Z288⟩,⟨Z1064,Z5777,Z1064,Z1064⟩,⟨(R u7 Z1992 7),(R (R Z7518 u88 88) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z469,Z4859,Z469,Z469⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6286 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2235,Z3373⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5266,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u96 Z1581 96),Z6884,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z5666,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,Z7149,Z1834,Z1834⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u88 88),(R Z5837 u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z7595 u92 92) u116 116),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u121 Z3058 121)⟩,⟨⟨Z490,(R Z4903 u127 127),Z490,Z490⟩,⟨Z1385,(R Z6542 u92 92),Z1385,Z1385⟩,Z2252,Z3425⟩,⟨⟨Z650,(R Z5312 u127 127),Z650,Z650⟩,⟨(R u65 Z1694 65),Z6903,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2544 121),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R Z5697 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,(R (R Z7253 u92 92) u108 108),Z1902,Z1902⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z340 7),(R (R Z4670 u112 112) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5962,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z7715 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z544 u79 79),Z4996,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1461,(R Z6692 u108 108),Z1461,Z1461⟩,(R (R Z2318 u46 46) u61 61),Z3471⟩,⟨⟨Z691,(R Z5381 u127 127),Z691,Z691⟩,⟨Z1740,(R Z6957 u116 116),Z1740,Z1740⟩,(R Z2608 u116 116),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z5452,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z7041,Z1765,Z1765⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z5745,Z1041,Z1041⟩,⟨(R u104 Z1953 104),(R Z7413 u92 92),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u65 Z431 65),Z4797,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z6132 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z7799 u108 108),Z2194,Z2194⟩,Z3322⟩,⟨⟨Z564,(R Z5201 u112 112),Z564,Z564⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6808 u92 92),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u126 Z2394 126),Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5508 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z7097 u92 92),Z1815,Z1815⟩,Z2757⟩,⟨⟨Z293,Z4494,Z293,Z293⟩,⟨Z1074,Z5794,Z1074,Z1074⟩,⟨(R u7 Z1997 7),Z7549,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z476,Z4866,Z476,Z476⟩,⟨Z1339,(R Z6406 u88 88),Z1339,Z1339⟩,(R Z2239 u108 108),Z3384⟩,⟨⟨Z609,Z5283,Z609,Z609⟩,⟨(R u96 Z1635 96),Z6888,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u64 Z2460 64),Z3606⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5672,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1851 104),Z7185,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u88 88),(R (R Z5842 u112 112) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z7636 u88 88),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3071⟩,⟨⟨Z503,Z4932,Z503,Z503⟩,⟨(R Z1389 u92 92),(R (R Z6562 u92 92) u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2256,Z3433⟩,⟨⟨Z654,Z5338,Z654,Z654⟩,⟨(R u65 Z1701 65),Z6914,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2551 121),Z3651⟩⟩,⟨⟨⟨Z163,Z4082,Z163,Z163⟩,⟨(R u84 Z950 84),Z5703,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1909,Z7295,Z1909,Z1909⟩,Z2864⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4704,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),Z5994,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z7738 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z548,(R Z5011 u127 127),Z548,Z548⟩,⟨Z1475,Z6719,Z1475,Z1475⟩,Z2325,Z3500⟩,⟨⟨Z696,(R Z5389 u127 127),Z696,Z696⟩,⟨Z1746,Z6976,Z1746,Z1746⟩,Z2613,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,(R Z5463 u127 127),Z780,Z780⟩,⟨Z1789,(R Z7058 u92 92),Z1789,Z1789⟩,Z2669⟩,⟨⟨Z262,Z4332,Z262,Z262⟩,⟨Z1049,(R Z5754 u112 112),Z1049,Z1049⟩,⟨(R u104 Z1961 104),(R Z7491 u92 92),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2958 121)⟩,⟨⟨Z453,(R Z4812 u127 127),Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z6154 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R (R Z7828 u108 108) u116 116),Z2210,Z2210⟩,Z3337⟩,⟨⟨Z571,(R Z5221 u127 127),Z571,Z571⟩,⟨(R u126 Z1546 126),(R (R Z6846 u92 92) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2404,Z3568⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5570 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R (R Z7118 u88 88) u92 92),Z1820,Z1820⟩,Z2766⟩,⟨⟨Z297,(R Z4528 u112 112),Z297,Z297⟩,⟨Z1079,(R Z5800 u112 112),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z7578 u88 88) u92 92),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3029 57)⟩,⟨⟨Z481,Z4874,Z481,Z481⟩,⟨Z1347,Z6418,Z1347,Z1347⟩,Z2244,Z3390⟩,⟨⟨Z625,(R Z5296 u112 112),Z625,Z625⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),Z6892,(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,Z2507,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z5679 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1874,(R Z7204 u88 88),Z1874,Z1874⟩,Z2836⟩,⟨⟨(R u71 Z329 71),(R Z4624 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z5849 u112 112) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z7650 u92 92) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3090 64)⟩,⟨⟨Z518,(R Z4945 u112 112),Z518,Z518⟩,⟨Z1393,(R Z6586 u108 108),Z1393,Z1393⟩,Z2260,Z3445⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5361,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R Z6928 u108 108),Z1712,Z1712⟩,Z2576,Z3671⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4113,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,Z5715,Z969,Z969⟩,⟨Z1920,(R Z7310 u92 92),Z1920,Z1920⟩,(R u57 Z2939 57)⟩,⟨⟨Z387,(R Z4730 u127 127),Z387,Z387⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R Z6022 u116 116),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7750 u92 92) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨Z552,Z5019,Z552,Z552⟩,⟨Z1485,Z6733,Z1485,Z1485⟩,Z2336,Z3506⟩,⟨⟨Z702,(R Z5397 u112 112),Z702,Z702⟩,⟨Z1753,(R Z6985 u88 88),Z1753,Z1753⟩,Z2632,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z5407 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,(R (R Z6999 u92 92) u116 116),Z1758,Z1758⟩,Z2655⟩,⟨⟨(R u84 Z187 84),(R Z4228 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5733 u112 112),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1931,(R (R Z7343 u88 88) u92 92),Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R Z4750 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z6066,Z1235,Z1235⟩,⟨Z2180,(R (R Z7757 u92 92) u116 116),Z2180,Z2180⟩,Z3231⟩,⟨⟨Z557,(R Z5036 u112 112),Z557,Z557⟩,⟨Z1497,(R Z6754 u92 92),Z1497,Z1497⟩,Z2346,Z3530⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z801 96),(R Z5488 u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1794,Z7083,Z1794,Z1794⟩,(R (R Z2692 u20 20) u56 56)⟩,⟨⟨Z270,Z4392,Z270,Z270⟩,⟨Z1056,(R Z5770 u112 112),Z1056,Z1056⟩,⟨Z1975,(R Z7510 u116 116),Z1975,Z1975⟩,(R u121 Z2963 121)⟩,⟨⟨Z462,Z4847,Z462,Z462⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6190 u88 88),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2232,(R (R Z7851 u108 108) u116 116),Z2232,Z2232⟩,Z3357⟩,⟨⟨(R Z593 u92 92),Z5253,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1574 u32 32),(R Z6867 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2427,Z3583⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5661,Z864,Z864⟩,⟨Z1828,Z7137,Z1828,Z1828⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u7 Z314 7),Z4560,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1107,(R Z5821 u112 112),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z7591 u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z487,(R Z4884 u112 112),Z487,Z487⟩,⟨Z1379,(R (R Z6518 u88 88) u108 108),Z1379,Z1379⟩,Z2249,Z3420⟩,⟨⟨(R Z646 u79 79),Z5305,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1672 1),Z6898,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2538 121),Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z5691 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z7234 u108 108),Z1897,Z1897⟩,Z2851⟩,⟨⟨(R u7 Z336 7),(R Z4660 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5871 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z535,Z4964,Z535,Z535⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z6638 u108 108),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,Z2295,Z3458⟩,⟨⟨Z683,(R Z5375 u112 112),Z683,Z683⟩,⟨Z1734,Z6953,Z1734,Z1734⟩,Z2596,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z5417 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z7031 u108 108),Z1762,Z1762⟩,Z2659⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4274,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,Z5738,Z1028,Z1028⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7366 u108 108),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z427 65),Z4787,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z6118,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R (R Z7768 u92 92) u116 116),Z2187,Z2187⟩,Z3318⟩,⟨⟨Z561,(R Z5046 u127 127),Z561,Z561⟩,⟨(R u126 Z1535 126),(R Z6789 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2384 126),Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5498 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z7088,Z1808,Z1808⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z289,(R Z4420 u127 127),Z289,Z289⟩,⟨Z1070,Z5784,Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z7520 u88 88) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z470,(R Z4861 u112 112),Z470,Z470⟩,⟨Z1322,Z6318,Z1322,Z1322⟩,(R Z2236 u108 108),Z3375⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5267 u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u96 Z1584 96),Z6885,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5668,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1838,Z7151,Z1838,Z1838⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u71 Z318 71),Z4584,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u88 88),(R Z5838 u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7596 u92 92),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u121 Z3059 121)⟩,⟨⟨Z491,Z4922,Z491,Z491⟩,⟨Z1386,(R Z6544 u92 92),Z1386,Z1386⟩,Z2253,Z3427⟩,⟨⟨(R Z651 u79 79),(R Z5320 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1695 65),Z6905,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2547 121),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),Z5698,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,Z7262,Z1903,Z1903⟩,(R u120 Z2857 120)⟩,⟨⟨(R u7 Z342 7),(R (R Z4672 u112 112) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5974,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R (R Z7727 u88 88) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z545 u79 79),Z5000,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6694 u108 108) u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2319 u46 46) u61 61),Z3472⟩,⟨⟨Z692,Z5382,Z692,Z692⟩,⟨Z1741,(R Z6961 u92 92),Z1741,Z1741⟩,(R Z2610 u116 116),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,(R Z5457 u112 112),Z758,Z758⟩,⟨Z1773,(R Z7043 u92 92),Z1773,Z1773⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4306,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5748,Z1044,Z1044⟩,⟨(R u104 Z1954 104),(R (R Z7449 u92 92) u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z436,(R Z4798 u127 127),Z436,Z436⟩,⟨(R u121 Z1271 121),Z6134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z7801 u116 116),Z2196,Z2196⟩,Z3323⟩,⟨⟨Z565,Z5206,Z565,Z565⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z6818 u88 88),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R Z2396 u112 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z5530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z7107 u88 88),Z1816,Z1816⟩,Z2758⟩,⟨⟨Z294,Z4508,Z294,Z294⟩,⟨Z1075,(R Z5795 u127 127),Z1075,Z1075⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7561 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z478,(R Z4867 u127 127),Z478,Z478⟩,⟨(R Z1340 u92 92),(R Z6410 u92 92),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R Z2240 u108 108),Z3385⟩,⟨⟨Z615,Z5290,Z615,Z615⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),Z6889,(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,Z2461,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z5673 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1857 104),(R Z7192 u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z325 71),Z4616,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5845 u112 112),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z7639 u88 88) u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u64 Z3077 64)⟩,⟨⟨Z514,Z4935,Z514,Z514⟩,⟨(R Z1390 u92 92),(R (R Z6564 u92 92) u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2257,Z3437⟩,⟨⟨Z657,Z5353,Z657,Z657⟩,⟨(R u65 Z1703 65),Z6918,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2556,Z3661⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4084,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R Z5707 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,(R Z7303 u108 108),Z1911,Z1911⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z4707 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5998,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z7739 u92 92) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3206 126)⟩,⟨⟨Z549,Z5012,Z549,Z549⟩,⟨Z1479,(R Z6720 u88 88),Z1479,Z1479⟩,Z2326,Z3501⟩,⟨⟨Z699,(R Z5390 u112 112),Z699,Z699⟩,⟨Z1749,(R Z6978 u108 108),Z1749,Z1749⟩,Z2619,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z782 u32 32),Z5471,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1790,(R Z7064 u108 108),Z1790,Z1790⟩,Z2674⟩,⟨⟨Z265,Z4340,Z265,Z265⟩,⟨Z1050,Z5759,Z1050,Z1050⟩,⟨(R u104 Z1962 104),Z7498,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2959 121)⟩,⟨⟨Z456,Z4839,Z456,Z456⟩,⟨(R u121 Z1279 121),Z6158,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z7837 u108 108),Z2212,Z2212⟩,Z3351⟩,⟨⟨Z573,Z5230,Z573,Z573⟩,⟨Z1553,Z6856,Z1553,Z1553⟩,Z2407,Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5571 u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R (R Z7124 u88 88) u108 108),Z1821,Z1821⟩,Z2767⟩,⟨⟨Z298,Z4548,Z298,Z298⟩,⟨Z1082,(R (R Z5801 u112 112) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z7587 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z482,(R Z4875 u127 127),Z482,Z482⟩,⟨Z1349,Z6458,Z1349,Z1349⟩,Z2245,Z3412⟩,⟨⟨Z631,(R (R Z5297 u112 112) u127 127),Z631,Z631⟩,⟨(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),Z6893,(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128)⟩,(R u57 Z2509 57),Z3620⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨(R u84 Z906 84),(R Z5680 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z7212,Z1879,Z1879⟩,Z2839⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5852 u112 112) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z7656 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3091⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨Z1397,(R Z6594 u116 116),Z1397,Z1397⟩,Z2261,Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5362 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z6934,Z1723,Z1723⟩,(R (R Z2581 u54 54) u58 58),Z3674⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4114,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z999 84),(R Z5718 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1921,(R Z7322 u92 92),Z1921,Z1921⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),(R Z4732 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6030,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7751 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z553,(R Z5020 u127 127),Z553,Z553⟩,⟨Z1487,Z6736,Z1487,Z1487⟩,Z2339,Z3517⟩,⟨⟨Z703,(R Z5399 u112 112),Z703,Z703⟩,⟨Z1754,(R (R Z6988 u88 88) u108 108),Z1754,Z1754⟩,Z2634,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30549 ok30549)
