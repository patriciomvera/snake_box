import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s38392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 7305631310497920057364) (lf 90117)) (node (lf 6912532515) (lf 1117015861950873696) (lf 6912532515) (lf 6912532515)) (node (lf 100344827939109294114897932) (lf 116553870213178) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584129097) (lf 9150621013826612281444) (lf 7584129097) (lf 7584129097))) (node (node (lf 5167489029) (lf 83572212203544) (lf 7674737332057157451802) (lf 5167489029)) (node (lf 16040583343) (lf 1053925882802470936) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1080976068271767616) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452495) (lf 909804095508938760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 1035927978913873974) (lf 7453376409769309945894) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 119852807749676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136903762043093) (lf 1053959967663112264) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781943) (lf 972868784883023880) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214813717) (lf 112159514787912) (lf 2214813717) (lf 2214813717)) (node (lf 56630687883331) (lf 1080963973643714614) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944727638820388896) (lf 8855419056655101018196) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440925) (lf 6051225687487578062860) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138823) (lf 3490145) (lf 7674728321559367811092) (lf 1138823)) (node (lf 319497) (lf 1117019160485757030) (lf 319497) (lf 319497)) (node (lf 7449731143) (lf 139646433034298) (lf 7449731143) (lf 7449731143)) (node (lf 109412288176133265261412394) (lf 104461859536904) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433739) (lf 1008889888743620632) (lf 882806692772347936) (lf 1433739)) (node (lf 1466515) (lf 9150503878454858579992) (lf 1466515) (lf 1466515)) (node (lf 118761551708308) (lf 1035947767908483136) (lf 118761551708308) (lf 118761551708308)) (node (lf 132507191877809) (lf 720658405899026440) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 9060286522) (lf 882806693846089776) (lf 100615582834835)) (node (lf 139650796011694) (lf 136347495497772) (lf 139650796011694) (lf 139650796011694)) (node (lf 12765696388745191374922) (lf 1035953265466703944) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 893021) (lf 107764488110088) (lf 893021) (lf 893021))) (node (node (lf 4228112407) (lf 136348770959432) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1026920777310076982) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 9150666041026793046100) (lf 15504007331) (lf 15504007331)) (node (lf 3506477) (lf 7453205258689818394636) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 828753600967917590) (lf 2483134469)) (node (lf 1053937981793255562) (lf 918817891967926296) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192777) (lf 1026943867054456890) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 792721503199559712) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957257) (lf 9328607276) (lf 828755800930730020) (lf 5435957257)) (node (lf 34638307581975) (lf 8855446045267516456984) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1053968763756265536) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 909811792090447880) (lf 811059) (lf 811059))) (node (node (lf 48930482233367) (lf 139647305891898) (lf 972886383511928902) (lf 48930482233367)) (node (lf 13624713411) (lf 981902372551442476) (lf 13624713411) (lf 13624713411)) (node (lf 794717) (lf 8265096220299510841420) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 909835981346619400) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 1026937272601968724) (lf 6510092321) (lf 6510092321)) (node (lf 5973286921) (lf 9150539923744552026166) (lf 5973286921) (lf 5973286921)) (node (lf 15369535652) (lf 8855491115348650704982) (lf 15369535652) (lf 15369535652)) (node (lf 3440961) (lf 7010555458514021908492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3391869) (lf 828750302701420570) (lf 1368199)) (node (lf 7449485359) (lf 83567179153432) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 1144050653250650170) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361578709332299202606) (lf 118759604789336) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 136347495268363) (lf 7969930278730879074340) (lf 1812127763)) (node (lf 135801968320663) (lf 954863182198259756) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 1080976068271767624) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147479) (lf 765702099425329160) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428072601) (lf 123154631229504) (lf 119309428072601) (lf 119309428072601)) (node (lf 117111747289283) (lf 1080990361923141676) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114554575) (lf 9150611993433217990732) (lf 17114554575) (lf 17114554575)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 9150593966940080570422) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720846502) (lf 9150639022727563657306) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293515) (lf 6051225691885624573972) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 6493992585651732906004) (lf 155659)) (node (lf 127005875298467) (lf 1035953265466703883) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 126450682822714) (lf 114912724033677) (lf 114912724033677)) (node (lf 827465) (lf 9372063007504822370404) (lf 827465) (lf 827465))) (node (node (lf 918813498284261508) (lf 83572212318232) (lf 7010501426313609642016) (lf 918813498284261508)) (node (lf 7583703085) (lf 918817891968155672) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1008922871206674496) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 693635708220506120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295441557) (lf 1053942377423388726) (lf 828759099868315690) (lf 14295441557)) (node (lf 35738356244535) (lf 131948912050220) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043033) (lf 1008926169741606984) (lf 136903762043033) (lf 136903762043033)) (node (lf 1693419988264583256) (lf 855777391849848840) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6241394701) (lf 117657073008712) (lf 6241394701) (lf 6241394701)) (node (lf 98531217821735768159698950) (lf 963870381587300406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709622460577) (lf 8486511196778003169364) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3391845) (lf 7674539171474529533974) (lf 1204363)) (node (lf 401417) (lf 1144040758518464614) (lf 401417) (lf 401417)) (node (lf 16040730831) (lf 1080980466318344250) (lf 16040730831) (lf 16040730831)) (node (lf 131407411765419) (lf 720652914447876108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 7969849211738563002400) (lf 1695879)) (node (lf 12416606373) (lf 8855392002071987912728) (lf 12416606373) (lf 12416606373)) (node (lf 1761367) (lf 1144034160575987776) (lf 1761367) (lf 1761367)) (node (lf 132507124760752) (lf 101165136265224) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 118209782145171) (lf 119856096297018) (lf 8781505959779352690736) (lf 118209782145171)) (node (lf 1144019320927797406) (lf 1026932871938015276) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12765696388194831515674) (lf 1144039658134208584) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 118759604551688) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319071) (lf 1008918475777507404) (lf 1319071) (lf 1319071)) (node (lf 5973286983) (lf 1116992771199664182) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 8486484176279750525014) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7010501415318493364236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 6494019608349008805910) (lf 11074117765)) (node (lf 59926403964965) (lf 1080947480969183256) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901350691461298454544) (lf 1144037459110920250) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315497005) (lf 909815093511405600) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 116553870049291) (lf 7010555471708161441828) (lf 10805715085)) (node (lf 101717107957911) (lf 8855464059666025971736) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 1080992560946430016) (lf 16577650887) (lf 16577650887)) (node (lf 2023635) (lf 747685501624123400) (lf 2023635) (lf 2023635))) (node (node (lf 48929945329673) (lf 112155286831115) (lf 7969876249829001691198) (lf 48929945329673)) (node (lf 14161600707) (lf 1035947767908483116) (lf 14161600707) (lf 14161600707)) (node (lf 15101288663) (lf 9150539935839179931724) (lf 15101288663) (lf 15101288663)) (node (lf 3383707) (lf 936859778536783880) (lf 3383707) (lf 3383707))) (node (node (lf 123705863905425) (lf 1080980468130512980) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829174317131) (lf 8634040096878999814198) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449927719) (lf 8412724223781565628506) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 891813890684928012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 7453205266386399789082) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 1035911484024504344) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 119852807815232) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090831) (lf 1071971068376105040) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 100059450884107) (lf 7305703377987562766374) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1053942375476805676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 981901273039798344) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800631) (lf 891802890870751240) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878685320454294) (lf 126452897726528) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 117111747289221) (lf 1117021358502264876) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144037465285902542) (lf 9150666036628746534988) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3211543) (lf 7674512144379207122956) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 1117012562409111563) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 9150611981338590085174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076870067985174806694) (lf 9372063002007264231514) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 7010456383720266088468) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 6494019607249497178132) (lf 548883)) (node (lf 1035927981061849222) (lf 1117018059967332363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 116553870278714) (lf 112713499443340) (lf 112713499443340)) (node (lf 991305) (lf 9150666053121420951658) (lf 991305) (lf 991305))) (node (node (lf 647185) (lf 83572212432920) (lf 7674593220167616217120) (lf 647185)) (node (lf 16107577518) (lf 1008889885857742872) (lf 16107577518) (lf 16107577518)) (node (lf 102762974708232082422267924) (lf 1080980466318344256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 101165002031112) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 1080963973643681803) (lf 909828291207708714) (lf 47830836387863)) (node (lf 69823216705591) (lf 116553870278700) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930329) (lf 1117012562409111624) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905708208312) (lf 972870983906312200) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1279072873453092876) (lf 123154631229512) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 963883583311200390) (lf 1053942375476887606) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181475939) (lf 9371954912317672259668) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 7969687071156861091852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3391851) (lf 828750302432985110) (lf 1597587)) (node (lf 58827831861283) (lf 1117024657037197323) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 1080981565829988410) (lf 1695943) (lf 1695943)) (node (lf 130857655943338) (lf 936830094205911060) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7600842271574581133446) (lf 1080947480969019403) (lf 6494001601647080685604) (lf 7600842271574581133446)) (node (lf 12013838485) (lf 9150548914451132366872) (lf 12013838485) (lf 12013838485)) (node (lf 12618104419557713788950) (lf 1080987063388209216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958547) (lf 936831191234035720) (lf 958547) (lf 958547))) (node (node (lf 7896026202252887867526) (lf 126450682773515) (lf 882809992917844030) (lf 7896026202252887867526)) (node (lf 1441187619047604256) (lf 1117004865827602476) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 120410684874907) (lf 1144040757645852744) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783935) (lf 909831583300042760) (lf 17114783935) (lf 17114783935))) (node (node (lf 12819095703) (lf 1053954472319729740) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 8633995060882726027318) (lf 5436416069) (lf 5436416069)) (node (lf 6778560549) (lf 9371927891819419615318) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 828753600296828940) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 7453367393773962166294) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 819738699897421848) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132506252353741) (lf 1144039658134208570) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574823) (lf 101166076616740) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027071633) (lf 119856096297004) (lf 855785095276511268) (lf 14027071633)) (node (lf 101717107859607) (lf 8855491081263790243864) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1144050653250650176) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 855771894291628040) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462613) (lf 116557561364544) (lf 7969885260326791331908) (lf 101715094462613)) (node (lf 1613893) (lf 1144034160575987756) (lf 1613893) (lf 1613893)) (node (lf 15101255887) (lf 9150548943038434689100) (lf 15101255887) (lf 15101255887)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 123156108132496) (lf 981902375839809622) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291233317385788735498) (lf 8634058111277509328950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 9371954915616207143002) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 5682272796012252938260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 352267) (lf 3408255) (lf 6494019610548032061466) (lf 352267)) (node (lf 11879702695) (lf 1143997876692008984) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 128649974579264) (lf 5839151171) (lf 5839151171)) (node (lf 132507192058031) (lf 738667307118723080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 100064886784054) (lf 882806693175001126) (lf 14161207443)) (node (lf 16711622839) (lf 4295442476) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 1053958868151468104) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114800375) (lf 765703198936973320) (lf 17114800375) (lf 17114800375))) (node (node (lf 6107389979) (lf 128652189450304) (lf 6107389979) (lf 6107389979)) (node (lf 954875284410613892) (lf 100060390441014) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1144037465017401502) (lf 8412679184486756958292) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3326231) (lf 6051207673089068548108) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9150620988537844842550) (lf 44535388921869) (lf 44535388921869)) (node (lf 843877) (lf 9150612004428334268512) (lf 843877) (lf 843877)) (node (lf 3244369) (lf 7969687075554907602964) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 882806691967041556) (lf 1138821)) (node (lf 2617548809) (lf 1053968763756265483) (lf 2617548809) (lf 2617548809)) (node (lf 5436465223) (lf 125351037042746) (lf 5436465223) (lf 5436465223)) (node (lf 59930564976683) (lf 87968782221320) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302673) (lf 963853892201398296) (lf 828759099197227040) (lf 1302673)) (node (lf 1466419) (lf 1080947480969412632) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1008923970718318656) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 909808493555515400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 1144014369366392843) (lf 7969876238833885413418) (lf 84023517438318590189256710)) (node (lf 96114251522628260181950494) (lf 125351037042732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1117012018962530456) (lf 1053965465221333064) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1007723) (lf 936845484885409800) (lf 1007723) (lf 1007723))) (node (node (lf 2214846487) (lf 126453166161992) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 954863182198407222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 8855473099850629562452) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 828750301761896460) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 95668988559498) (lf 1144050654123114616) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750412361) (lf 1053962166686400570) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742821) (lf 936831193717538838) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 1143997876691730443) (lf 7674593222366639472676) (lf 3288473613)) (node (lf 1351829) (lf 9371927857734559154200) (lf 1351829) (lf 1351829)) (node (lf 14564384967) (lf 1053967664244621376) (lf 14564384967) (lf 14564384967)) (node (lf 974931) (lf 101165404733448) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 131950724382778) (lf 891820490707484740) (lf 18143619768341)) (node (lf 4765294659) (lf 1008922871206674476) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 1117024657037197384) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 891820483057057800) (lf 3195139) (lf 3195139))) (node (node (lf 6509830175) (lf 963886877550231636) (lf 6509830175) (lf 6509830175)) (node (lf 4899512329) (lf 8412670160794827784246) (lf 4899512329) (lf 4899512329)) (node (lf 15369781444) (lf 9150611998930776129622) (lf 15369781444) (lf 15369781444)) (node (lf 3309887) (lf 7010528436916257636364) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3539321) (lf 7674755344256643710998) (lf 188423)) (node (lf 1433647) (lf 8486322012608304431128) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670284) (lf 1117021358502264890) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438324327) (lf 101166881923120) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 126450682658827) (lf 7969849213937586257956) (lf 1543675923)) (node (lf 105015642841239) (lf 100059450884140) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 1008918473160097864) (lf 53332287348809) (lf 53332287348809)) (node (lf 958549) (lf 936836688792256520) (lf 958549) (lf 958549))) (node (node (lf 119309428007063) (lf 119852807749643) (lf 8781560015069509140550) (lf 119309428007063)) (node (lf 46734143692805) (lf 1035953265466703916) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114603679) (lf 9150593979034708475980) (lf 17114603679) (lf 17114603679)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1035945568885194763) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 8412724203990356328502) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941351) (lf 9371972930014716657754) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424585) (lf 7305586274501646270484) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1400971) (lf 9328607239) (lf 882806692369694746) (lf 1400971)) (node (lf 12819226795) (lf 963853888912883736) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 981896874993221696) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994831) (lf 101164465094664) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 972878685722574886) (lf 1220629)) (node (lf 34638576115755) (lf 136347495383084) (lf 34638576115755) (lf 34638576115755)) (node (lf 103971162662587912732344344) (lf 981902372551442504) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783975) (lf 882796790993436680) (lf 17114783975) (lf 17114783975))) (node (node (lf 981871590588432522) (lf 136347495432203) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839556) (lf 1008906378532044854) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1585320401323098192) (lf 9371909876321398472788) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277083) (lf 7231799293808627335180) (lf 3277083) (lf 3277083))) (node (node (lf 15369281669) (lf 1035951068926492768) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 9150666024534118629430) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121016393) (lf 9150639026026098540640) (lf 8121016393) (lf 8121016393)) (node (lf 3424597) (lf 6493974571253223391252) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 7453205263087864905748) (lf 155653)) (node (lf 6912663591) (lf 1117015860944044043) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082885) (lf 117653516058682) (lf 114912724082885) (lf 114912724082885)) (node (lf 925797) (lf 8855491123045232099428) (lf 925797) (lf 925797))) (node (node (lf 5167751181) (lf 819738704125280280) (lf 7674755346455666966554) (lf 5167751181)) (node (lf 8781505959783715651750) (lf 1080947480969347096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1117004865827602496) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 936825693675814920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 1035927976698888203) (lf 7674737338654227218470) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 123151745286188) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311441764505) (lf 1080981565829988424) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577650871) (lf 1071947978161569800) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214813709) (lf 116557292929096) (lf 2214813709) (lf 2214813709)) (node (lf 98530627489893313900199942) (lf 1116992771199549494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101272273) (lf 9150566961834990714964) (lf 15101272273) (lf 15101272273)) (node (lf 3473693) (lf 6125012663782550487052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3514795) (lf 7674737328758622568468) (lf 1204359)) (node (lf 3288637449) (lf 1117019159478976523) (lf 3288637449) (lf 3288637449)) (node (lf 14027448523) (lf 1117004865827602490) (lf 14027448523) (lf 14027448523)) (node (lf 109412288167125515646877738) (lf 108859503460360) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695883) (lf 1026904286984699928) (lf 891813892027105312) (lf 1695883)) (node (lf 12282388643) (lf 7896161310237346398232) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 1053962166686400576) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175186128) (lf 738672804676943880) (lf 16175186128) (lf 16175186128))) (node (node (lf 100615985504407) (lf 9328721978) (lf 891813893100847152) (lf 100615985504407)) (node (lf 139650796011678) (lf 139646433034284) (lf 139650796011678) (lf 139650796011678)) (node (lf 12765696388745191374874) (lf 1053967664244621384) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1711434936395595868) (lf 108863999754248) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805829787) (lf 139647037456456) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 1035927976699035702) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442819) (lf 9372026969911710318676) (lf 15772442819) (lf 15772442819)) (node (lf 3522861) (lf 7674566187574735667212) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 7305658333195195957270) (lf 4630618117)) (node (lf 26941055131685) (lf 963853888912719896) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1035951066443415610) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194605) (lf 101165808132128) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 4295327755) (lf 7010528450110397169700) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 9150593950447406153752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134471) (lf 1080990361923141696) (lf 14430134471) (lf 14430134471)) (node (lf 679987) (lf 936833390257324040) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 9060286528) (lf 1071965575314260038) (lf 48929945346057)) (node (lf 14161584323) (lf 1026938369496236076) (lf 14161584323) (lf 14161584323)) (node (lf 6241820749) (lf 8412670172889455689804) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 936857579513495560) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 1035944471588290644) (lf 53330676293657) (lf 53330676293657)) (node (lf 99135164195684672269221896) (lf 9371900852629469298742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 9150639020528540401750) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7969786150348663422988) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3416479) (lf 7010483408616565243930) (lf 1630343)) (node (lf 3154468903) (lf 83567716024344) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898653840) (lf 112155286896704) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110621361574202983892762670) (lf 936853183950094398) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3422740499) (lf 136348770959404) (lf 828755801064947750) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 981884780365135916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1117004865827602504) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147447) (lf 792723697592205320) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278484) (lf 125353386082368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125907840311491) (lf 1117019159478976556) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114554527) (lf 9150621000632472748108) (lf 17114554527) (lf 17114554527)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 1035947770391609434) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 9371954895824997842998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071983720075411622) (lf 9371999951612480929882) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342667) (lf 6125012668180596998164) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 6494001592850987663380) (lf 286731)) (node (lf 127005875364007) (lf 1035953267949748324) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260804) (lf 131948912050234) (lf 114362968260804) (lf 114362968260804)) (node (lf 8121098313) (lf 9150639029324633423974) (lf 8121098313) (lf 8121098313))) (node (node (lf 112159850864778) (lf 83571943931928) (lf 7969732118148251156512) (lf 112159850864778)) (node (lf 62126769446957) (lf 954846689523990552) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1026937269984591936) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762365821102) (lf 720657306387382280) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295408773) (lf 1053942375476805643) (lf 7010555475006696325162) (lf 14295408773)) (node (lf 69823350956091) (lf 136347495432236) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930389) (lf 1026940568519524424) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 882798990016725000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279039888104259596) (lf 119855827861576) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 118211393151171) (lf 1008906378532094006) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709555343520) (lf 8634085149367948017748) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244321) (lf 7231817308207136849932) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3424613) (lf 6051252714582900473878) (lf 1335435)) (node (lf 1400875) (lf 1080992562758418538) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1117009263874179130) (lf 13893198023) (lf 13893198023)) (node (lf 129207851638955) (lf 792710508083281932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 1035911484024225803) (lf 7969876233336327274528) (lf 1433759)) (node (lf 12416606357) (lf 9150539907251877609496) (lf 12416606357) (lf 12416606357)) (node (lf 48934106488855) (lf 1026943867054456896) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174940336) (lf 855766396733407240) (lf 16174940336) (lf 16174940336))) (node (node (lf 118209782210711) (lf 123154631229498) (lf 7969885249331675054128) (lf 118209782210711)) (node (lf 35738356162593) (lf 1035940071326973996) (lf 35738356162593) (lf 35738356162593)) (node (lf 14698569931) (lf 1053968763756265544) (lf 14698569931) (lf 14698569931)) (node (lf 1720444884832141374) (lf 130854232637448) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10671579287) (lf 1008918476045942860) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 1144014369366540342) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693667) (lf 8634058128869695373398) (lf 7315693667) (lf 7315693667)) (node (lf 3522871) (lf 7969732107153134878732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 7010555464011580047382) (lf 13221601413)) (node (lf 59926403964941) (lf 1116976278525018136) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 1035953265466703930) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 936836691275677728) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 116557561364524) (lf 7305703376888051138596) (lf 11879456909)) (node (lf 105015777091751) (lf 9150611964845915668504) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 1117021358502264896) (lf 14430036119) (lf 14430036119)) (node (lf 2023603) (lf 765699900402040840) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233353) (lf 112159514787904) (lf 7674737351848366751806) (lf 48930482233353)) (node (lf 15235342531) (lf 1053962166686400556) (lf 15235342531) (lf 15235342531)) (node (lf 15101288655) (lf 8265105227498765598796) (lf 15101288655) (lf 15101288655)) (node (lf 3178761) (lf 972888576092618760) (lf 3178761) (lf 3178761))) (node (node (lf 88521290481808) (lf 1117009264881107028) (lf 88521290481808) (lf 88521290481808)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 6912794663) (lf 8486511200076538052698) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 972878683977744396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 3539325) (lf 7674566195271317061658) (lf 1138699)) (node (lf 7449468967) (lf 1053925882802421784) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 123151745351744) (lf 5704933443) (lf 5704933443)) (node (lf 132507192090799) (lf 666609712007053320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 100064886734902) (lf 7453277330577507614758) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1080963973643681836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1008922871206674504) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798679) (lf 936838887815544840) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878685320454292) (lf 126450682822667) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 125907840311429) (lf 1117024657037197356) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008926177661403294) (lf 9372062994310682837068) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3227927) (lf 7969660049559096819724) (lf 3227927) (lf 3227927))) (node (node (lf 15235080355) (lf 1117012563684425818) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 9371972910223507357750) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584145509) (lf 8486529217773582450784) (lf 7584145509) (lf 7584145509)) (node (lf 3539277) (lf 7231817312605183361044) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 7010555462912068419604) (lf 548899)) (node (lf 1035927981531652230) (lf 1117018061242564708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968211596) (lf 117653516124218) (lf 114362968211596) (lf 114362968211596)) (node (lf 1925227) (lf 9372063010803357253738) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 918817895927611416) (lf 7969741125347505913888) (lf 81605370723245044590002182)) (node (lf 131953275027600) (lf 1026904284635660312) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726246480931749908) (lf 1117009263874179136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211053) (lf 855765297221763080) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447000599) (lf 1080963975456096310) (lf 972878685991010346) (lf 47832447000599)) (node (lf 69823216705567) (lf 117653516124204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117015867454570708) (lf 1144034160575987784) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905708208312) (lf 101166881308680) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1279072873855746060) (lf 125353654517832) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1035941177349128326) (lf 1080963973643763766) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181492323) (lf 8486529211176512684116) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 6051252709085342334988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3457387) (lf 7969714098252183502870) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1117024658312331376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 1117010363385823290) (lf 16040714439) (lf 16040714439)) (node (lf 129207784521898) (lf 720658411603361814) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 1116976279532273688) (lf 828753601907441700) (lf 1187857)) (node (lf 1515685) (lf 9371909843336049639448) (lf 1515685) (lf 1515685)) (node (lf 14564384979) (lf 1117015860944044096) (lf 14564384979) (lf 14564384979)) (node (lf 958515) (lf 972859988789870600) (lf 958515) (lf 958515))) (node (node (lf 7896026205551489900678) (lf 126453166161978) (lf 891817192172601406) (lf 7896026205551489900678)) (node (lf 1441187619047604256) (lf 1144026463994478636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 120410617757850) (lf 1080992560946430024) (lf 120410617757850) (lf 120410617757850)) (node (lf 17114718399) (lf 936853181466918920) (lf 17114718399) (lf 17114718399))) (node (node (lf 1302679) (lf 1080976070084001868) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 9150503894947532996662) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930162274341) (lf 8412724221582542372950) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473723) (lf 7453232280287582666764) (lf 3473723) (lf 3473723)))) (node (node (node (lf 882795696851353733) (lf 3424633) (lf 7674728322658879438870) (lf 882795696851353733)) (node (lf 11068532859376786292748) (lf 7527091320773662916632) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085556881) (lf 1080990361923141690) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897071) (lf 101166210785318) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027202705) (lf 123151745122315) (lf 882806693040783396) (lf 14027202705)) (node (lf 135802102669479) (lf 9150638986443679940632) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 954875276826345544) (lf 48934106603593) (lf 48934106603593)) (node (lf 135255098540210) (lf 882793492458504200) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307280507029) (lf 117656804573248) (lf 7969903274725300846660) (lf 119307280507029)) (node (lf 46734412161093) (lf 1026943867054456876) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603735) (lf 8855419052257054507084) (lf 17114603735) (lf 17114603735)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))) (node (node (lf 1008894837821472912) (lf 1008923973335646294) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113813212455107) (lf 8855419040162426601526) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 8486529214475047567450) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 5903633724897170210836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 614411) (lf 3441023) (lf 828755800259641370) (lf 614411)) (node (lf 12819243183) (lf 83567716073496) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 131948912115776) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735759) (lf 747674506507681800) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 100064618414134) (lf 891813892429758502) (lf 12013756563)) (node (lf 136901614297241) (lf 4832313388) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287234073) (lf 1080980466318344264) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130791) (lf 792724797103849480) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 131948912050187) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 954863182198292534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144034166482518174) (lf 8634040113371674230868) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3424537) (lf 6124994649384040972300) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 1026943869671735392) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 9371981917422762115126) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121098343) (lf 8855473106447699329120) (lf 8121098343) (lf 8121098343)) (node (lf 3342673) (lf 6051252713483388846100) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 891813891221798932) (lf 1204357)) (node (lf 319525) (lf 1053968765970890854) (lf 319525) (lf 319525)) (node (lf 7449747535) (lf 126450682888250) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 87969184874504) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 963853892469833752) (lf 7010555469509138186272) (lf 1433745)) (node (lf 3959873587) (lf 1116976278525247512) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1117010363385823296) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194641) (lf 936830091722391560) (lf 7584194641) (lf 7584194641))) (node (node (lf 84023517546404981246148614) (lf 1144014370239397942) (lf 7969885246033140170794) (lf 84023517546404981246148614)) (node (lf 140200551833775) (lf 126450682888236) (lf 140200551833775) (lf 140200551833775)) (node (lf 1117015867454570648) (lf 1080987063388209224) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007707) (lf 972874282441244680) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 128652189450312) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 963870381587365942) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 9150621005030519259220) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 7010483400919983849484) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 7969732112650693017622) (lf 2483101701)) (node (lf 1053937981793255562) (lf 819738698689380376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750395977) (lf 1080983764853276730) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742797) (lf 972859990736568342) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 100059182366731) (lf 7969741127546529169444) (lf 5435957261)) (node (lf 101167016476820) (lf 8412724187497681911832) (lf 101167016476820) (lf 101167016476820)) (node (lf 16577667287) (lf 1080989262411497536) (lf 16577667287) (lf 16577667287)) (node (lf 974899) (lf 855768595756695560) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 136347495383051) (lf 936856486981271620) (lf 13745439023113)) (node (lf 5033730115) (lf 1026937269984591916) (lf 5033730115) (lf 5033730115)) (node (lf 761947) (lf 1144046255204073544) (lf 761947) (lf 761947)) (node (lf 3227907) (lf 909834881834975240) (lf 3227907) (lf 3227907))) (node (node (lf 4362346521) (lf 963886877818667092) (lf 4362346521) (lf 4362346521)) (node (lf 5973352521) (lf 8486457137089800208438) (lf 5973352521) (lf 5973352521)) (node (lf 15369781412) (lf 8634112172065223917654) (lf 15369781412) (lf 15369781412)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3187075) (lf 6051252716781923729434) (lf 319495)) (node (lf 3288719403) (lf 8633895965198249279512) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 1144042956669141050) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438324303) (lf 855780694075883568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 126453166161964) (lf 8781505953182282924068) (lf 1812111379)) (node (lf 100617327796375) (lf 100059853537324) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 1026932871938015304) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 972865486348091400) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349909) (lf 119856096297024) (lf 7969930297422576746566) (lf 101715631349909)) (node (lf 55531042086981) (lf 1053967664244621356) (lf 55531042086981) (lf 55531042086981)) (node (lf 14698602703) (lf 8486529206778466173004) (lf 14698602703) (lf 14698602703)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 1117010364392734806) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 8486511180285328752694) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143297191) (lf 9150621008329054142554) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7674521155976508391444) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1663115) (lf 123154362793995) (lf 891813891624452122) (lf 1663115)) (node (lf 16040452267) (lf 981868287690801176) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1026932871938015296) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 855760899175186440) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704458261) (lf 1008906378532012043) (lf 1071957877524906022) (lf 5704458261)) (node (lf 34638576050203) (lf 139646432919596) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048106303450790821912) (lf 1008923970718318664) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783959) (lf 891803990382395400) (lf 17114783959) (lf 17114783959))) (node (node (lf 119857371897994) (lf 136348770959424) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630279) (lf 1026920777309962294) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098144) (lf 8265123246295321624660) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 125355399856260) (lf 1053965467436007520) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 9372026953419035902006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 991335) (lf 9150666047623862812768) (lf 991335) (lf 991335)) (node (lf 3490133) (lf 828750302298767380) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 7674566191972782178324) (lf 286725)) (node (lf 56628540137507) (lf 1117015862219309152) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 123151745286202) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121000009) (lf 9150639028225121796196) (lf 8121000009) (lf 8121000009))) (node (node (lf 81000834017446539126980612) (lf 819738698689216523) (lf 6125057710773940551712) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1116976278525181976) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 963886874261880896) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 972854491231649800) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876933) (lf 1035927979182309430) (lf 7969885243834116915238) (lf 10268876933)) (node (lf 11585104749883086422042) (lf 125351036977196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930391) (lf 1117010363385823304) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 792726996127137800) (lf 2039929) (lf 2039929))) (node (node (lf 1812111373) (lf 116557561364552) (lf 1812111373) (lf 1812111373)) (node (lf 98531217785703672605851654) (lf 100060390490166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272225) (lf 9371927890719907987540) (lf 15101272225) (lf 15101272225)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3539297) (lf 7969885233938512265236) (lf 1335431)) (node (lf 401445) (lf 1117019160754192486) (lf 401445) (lf 401445)) (node (lf 14027448519) (lf 1008922871206674490) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962059) (lf 108859906113544) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 1026904284635267083) (lf 909828290536620064) (lf 1302663)) (node (lf 12282388627) (lf 8265096191712208519192) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 1080983764853276736) (lf 117112082825364) (lf 117112082825364)) (node (lf 16175186096) (lf 747680004065902600) (lf 16175186096) (lf 16175186096))) (node (node (lf 118209782161559) (lf 112159514787898) (lf 909828291610361904) (lf 118209782161559)) (node (lf 139650795946142) (lf 954875276826345516) (lf 139650795946142) (lf 139650795946142)) (node (lf 12765696388745191309338) (lf 1080989262411497544) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089087) (lf 111063023042568) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 954875280517398604) (lf 10805829783) (lf 10805829783)) (node (lf 5436416071) (lf 1053942375476953142) (lf 5436416071) (lf 5436416071)) (node (lf 15772442787) (lf 9372062998708729348180) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7969714092754625363980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 7969741119849947774998) (lf 4630683653)) (node (lf 26941055131661) (lf 1008889885857513496) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 1080987063388209210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693645) (lf 101165808181280) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 9328656428) (lf 7969759141945038684196) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 9371954879332323426328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134423) (lf 1117019159478976576) (lf 14430134423) (lf 14430134423)) (node (lf 111830139851395718072385586) (lf 972862187813158920) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619751945) (lf 4832362507) (lf 7305793463174249873470) (lf 18143619751945)) (node (lf 15235326147) (lf 1080981565829988396) (lf 15235326147) (lf 15235326147)) (node (lf 761941) (lf 8486457149184428113996) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 972886377069330440) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 1035944469373550603) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 8043744286519220420662) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 9150666042126304673878) (lf 7986864231) (lf 7986864231)) (node (lf 3506497) (lf 855785093665898508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677795333) (lf 3441021) (lf 7231844337501482516506) (lf 1677795333)) (node (lf 4228243499) (lf 963853888912834584) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 116553870278720) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 936857581996605510) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 139646432804875) (lf 828759099599880230) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1026920777309929516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1144026463994478664) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800679) (lf 101166075904008) (lf 8523800679) (lf 8523800679))) (node (node (lf 972865490711134356) (lf 125351036977163) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377182403) (lf 1144040757645852716) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114521807) (lf 8855491109851092566092) (lf 17114521807) (lf 17114521807)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 1053962168901124186) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 8486529194683838267446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1108012517094375590) (lf 9150666044325327929434) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391821) (lf 6272586620770541846548) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 828753600833699860) (lf 548875)) (node (lf 819750800901554310) (lf 1053967666459263076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936861435992506508) (lf 136347495432250) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 991345) (lf 9150666050922397696102) (lf 991345) (lf 991345))) (node (node (lf 112159649513604) (lf 83567178874891) (lf 6494001599448057430048) (lf 112159649513604)) (node (lf 7583834161) (lf 963853888912949272) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 1035944469373550656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762097385646) (lf 747678904554258440) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954846693886673028) (lf 1053942377691824182) (lf 7674638261661448142890) (lf 954846693886673028)) (node (lf 35738356211759) (lf 139646432968748) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622493337) (lf 1035947767908483144) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712122584) (lf 891806189405683720) (lf 16712122584) (lf 16712122584))) (node (node (lf 1279072873855795220) (lf 119856096297032) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 127008023044291) (lf 1026920777310011446) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 8855446078252865290324) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 7305604284502109274124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3457381) (lf 6125039690877872898070) (lf 1597579)) (node (lf 58827831877675) (lf 1117021359777448042) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 1144030862041055290) (lf 1695947) (lf 1695947)) (node (lf 130857656139978) (lf 792710508485935116) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 1053925885017407512) (lf 7674737335355692335136) (lf 1695903)) (node (lf 1466533) (lf 9371900836136794882072) (lf 1466533) (lf 1466533)) (node (lf 65426780905495) (lf 1035951066443415616) (lf 65426780905495) (lf 65426780905495)) (node (lf 974965) (lf 891795194289242120) (lf 974965) (lf 974965))) (node (node (lf 6715326495144419672198) (lf 125351036928011) (lf 7969930285327948841008) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 1053954470104891436) (lf 175926223028272) (lf 175926223028272)) (node (lf 14698569883) (lf 1080990361923141704) (lf 14698569883) (lf 14698569883)) (node (lf 17114783983) (lf 882809985133166600) (lf 17114783983) (lf 17114783983))) (node (node (lf 12819095707) (lf 1026932874555457612) (lf 12819095707) (lf 12819095707)) (node (lf 4899528713) (lf 7896125297933001785398) (lf 4899528713) (lf 4899528713)) (node (lf 6778806341) (lf 8855419057754612645974) (lf 6778806341) (lf 6778806341)) (node (lf 3359035) (lf 6272640659568023879692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 855785094336987158) (lf 11074183301)) (node (lf 26941055082509) (lf 819738698957897752) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 1080989262411497530) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856929895) (lf 972865488294707232) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 117653515894795) (lf 7969786163542802956324) (lf 14026940557)) (node (lf 105015777091735) (lf 9150620972045170425880) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1117024657037197376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 792721498568917000) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421438472) (lf 116557292929088) (lf 7969885257028256448574) (lf 10330573015638421438472)) (node (lf 14161633475) (lf 1080983764853276716) (lf 14161633475) (lf 14161633475)) (node (lf 17114603739) (lf 8412679180088710447180) (lf 17114603739) (lf 17114603739)) (node (lf 3211529) (lf 972891874627551240) (lf 3211529) (lf 3211529))) (node (node (lf 1008894837821472912) (lf 1117009265149542484) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99739700883462732043010058) (lf 9371909859828724056118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808365639) (lf 8855446081551400173658) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227973) (lf 7969885229540465754124) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106507) (lf 3359103) (lf 7969714100451206758426) (lf 106507)) (node (lf 7449600047) (lf 1080947480969297944) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 125351037042752) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735783) (lf 693631310173929480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 100064618348598) (lf 7969786164642314584102) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1116992771199516716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 1026937269984591944) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986798647) (lf 972867685371379720) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 126453166161984) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1144050653250650156) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144037465285902494) (lf 8043744303011894837332) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 1144034161180262490) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8634112154473037873206) (lf 1679437) (lf 1679437)) (node (lf 8121016421) (lf 8634103170363527299168) (lf 8121016421) (lf 8121016421)) (node (lf 3178833) (lf 7305604288900155785236) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 7969786154746709934100) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1144039658134208523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 119852807815226) (lf 1695823) (lf 1695823)) (node (lf 61030211084363) (lf 9372063014101892137072) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187979) (lf 918817896196046872) (lf 828755800662294560) (lf 1187979)) (node (lf 131953275027600) (lf 1035911484024619032) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726248130400518164) (lf 1144030862041055296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211025) (lf 882786895388639240) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832447049751) (lf 1116992772206690358) (lf 7453340383171314171946) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 119852807815212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008925627905638552) (lf 1026943867054456904) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16711876792) (lf 855780690384781320) (lf 16711876792) (lf 16711876792))) (node (node (lf 1302559) (lf 126452897726536) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 1116992771199598646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504023779) (lf 9150611997831264501844) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 6125039685380314759180) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 6125057705276382412822) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1144046256076603504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 1144031961552699450) (lf 1958095) (lf 1958095)) (node (lf 1071985919098699946) (lf 720658412006014998) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 1116976279800709144) (lf 7010510435711887654948) (lf 1140957193)) (node (lf 1515669) (lf 8412697165899917639704) (lf 1515669) (lf 1515669)) (node (lf 119311441748167) (lf 1144037459110920256) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007735) (lf 720660604922314760) (lf 1007735) (lf 1007735))) (node (node (lf 7896026205551422750854) (lf 128652189450298) (lf 936853188446388286) (lf 7896026205551422750854)) (node (lf 175926222913568) (lf 963886874261880876) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321755) (lf 1117021358502264904) (lf 6510321755) (lf 6510321755)) (node (lf 140204243271870) (lf 972881979022753800) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1564831) (lf 1117004867103031372) (lf 1564831) (lf 1564831)) (node (lf 5973286981) (lf 8043735279319965663286) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 8855446079352376918102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 6494019602851450667020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7674737329858134196246) (lf 1105927)) (node (lf 11068532857727317475340) (lf 7896026202248525037592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178579089) (lf 1117019159478976570) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574799) (lf 101166210834470) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845490254913676) (lf 123154631229484) (lf 891813892295540772) (lf 936845490254913676)) (node (lf 135802102669463) (lf 9150666008041444212760) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 963882476215304264) (lf 66526426882133) (lf 66526426882133)) (node (lf 991349) (lf 891800691847462920) (lf 991349) (lf 991349))) (node (node (lf 101715631349911) (lf 117653516058635) (lf 7969930296323065118788) (lf 101715631349911)) (node (lf 55530505183301) (lf 1080987063388209196) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101255839) (lf 9150566957436944203852) (lf 15101255839) (lf 15101255839)) (node (lf 3195149) (lf 5903624713299868942348) (lf 3195149) (lf 3195149))) (node (node (lf 123156108083344) (lf 1008923973604081750) (lf 123156108083344) (lf 123156108083344)) (node (lf 129206509478091) (lf 9150566945342316298294) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 8634103167064992415834) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 6493929535256949604372) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155211) (lf 3506559) (lf 7969786158045244817434) (lf 1155211)) (node (lf 16040468655) (lf 918817891968090136) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 136347495497792) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 765688905285599240) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 909828290939273254) (lf 14161240211)) (node (lf 16711622809) (lf 128649974464556) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 1117009263874179144) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 101166210138120) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820755) (lf 131950724382784) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276495052932) (lf 963870381587251254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1843297) (lf 8855401042256591503444) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 6272568601973985820684) (lf 3522841) (lf 3522841))) (node (node (lf 6778363941) (lf 1035951068658057312) (lf 6778363941) (lf 6778363941)) (node (lf 42336231399437) (lf 8855491097756464660534) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584145481) (lf 9150621011627589025888) (lf 7584145481) (lf 7584145481)) (node (lf 3375445) (lf 6125039689778361270292) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 972878684514615316) (lf 1335429)) (node (lf 3288653833) (lf 1080990361923141643) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 131948912115770) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609034) (lf 91267719806984) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 981868290979348504) (lf 7969786161343779700768) (lf 1695889)) (node (lf 1499315) (lf 1143997876692123672) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 1144031961552699456) (lf 119311307415701) (lf 119311307415701)) (node (lf 7583965233) (lf 972858889278226440) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546408279848181766) (lf 4295442443) (lf 7969930282029413957674) (lf 84023517546408279848181766)) (node (lf 140200551833759) (lf 128649974579244) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117015867454554264) (lf 1117015860944044104) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1007675) (lf 1071953475719790600) (lf 1007675) (lf 1007675))) (node (node (lf 2080595991) (lf 131950724382792) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 981884780365283382) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772475619) (lf 8855491114249139077204) (lf 15772475619) (lf 15772475619)) (node (lf 3440941) (lf 7231844329804901122060) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 6272640665065582018582) (lf 4630585349)) (node (lf 128654538793098) (lf 83567179038744) (lf 128654538793098) (lf 128654538793098)) (node (lf 62127843418185) (lf 1117012562409111610) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315742765) (lf 720660610626617370) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 100064886702124) (lf 8781397866791225835556) (lf 2214731785)) (node (lf 1499191) (lf 8486511163792654336024) (lf 1499191) (lf 1499191)) (node (lf 14564384919) (lf 1117018059967332416) (lf 14564384919) (lf 14564384919)) (node (lf 1007699) (lf 882790193923571720) (lf 1007699) (lf 1007699))) (node (node (lf 48929945346069) (lf 136348770959418) (lf 972885284000301124) (lf 48929945346069)) (node (lf 5033746499) (lf 1053958868151468076) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 1144050653250650184) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 936856480001851400) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 1008922873824018516) (lf 6509830169) (lf 6509830169)) (node (lf 48933703852041) (lf 8634031089679745056822) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909249589412) (lf 8855473100950141190230) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375425) (lf 7969759128750899150860) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3219847) (lf 6125039693076896153626) (lf 581639)) (node (lf 3288719399) (lf 9150404799263056248856) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360118928) (lf 1117024657037197370) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 110620845065368920025317422) (lf 936845487368699952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422724115) (lf 128652189450284) (lf 7674737337554715590692) (lf 3422724115)) (node (lf 105015642742935) (lf 100060390408236) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 1035940071326974024) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523817079) (lf 1071944679626637320) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394325) (lf 123154362794048) (lf 7969930299621600002122) (lf 119307817394325)) (node (lf 97926090784102505085681668) (lf 1080989262411497516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114554583) (lf 8634103159368411021388) (lf 17114554583) (lf 17114554583)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 1117010364661170262) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 8634085132875273601078) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805189808295) (lf 9371981937213971415130) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 7969669061156398088212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155085) (lf 136348770959367) (lf 909828290133966874) (lf 1155085)) (node (lf 12819226791) (lf 1026904284635594776) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1035940071326974016) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485263) (lf 882782497342062600) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981044251920580612) (lf 1008906381418037302) (lf 7305766428382346068006) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 4832362540) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297584074776) (lf 1026938369496236104) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783927) (lf 909818389160312840) (lf 17114783927) (lf 17114783927))) (node (node (lf 119857170497674) (lf 139646432968715) (lf 119857170497674) (lf 119857170497674)) (node (lf 47834058006599) (lf 1035927976698921014) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401323032608) (lf 8412697198885266473044) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375389) (lf 7674521151578461880332) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 1080987064931844192) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 9372062982216054931510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 843849) (lf 9372063005305799114848) (lf 843849) (lf 843849)) (node (lf 3539285) (lf 7010483405318030360596) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 7969714097152671875092) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035953267681312868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 125351036977210) (lf 112713566560397) (lf 112713566560397)) (node (lf 991333) (lf 9150666049822886068324) (lf 991333) (lf 991333))) (node (node (lf 79174300680324) (lf 83571943882776) (lf 828752502127362080) (lf 79174300680324)) (node (lf 4362477613) (lf 1143997876692058136) (lf 4362477613) (lf 4362477613)) (node (lf 8043744303020015894674) (lf 981901273039798336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017710) (lf 675621309442588680) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235077) (lf 1053942375476805639) (lf 8781559997477323096102) (lf 117108257235077)) (node (lf 1564735) (lf 126450682822700) (lf 1564735) (lf 1564735)) (node (lf 123709622509721) (lf 1144031961552699464) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147481) (lf 101166478606344) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214764557) (lf 117656804573256) (lf 2214764557) (lf 2214764557)) (node (lf 98531217821735768226848774) (lf 954863182198341686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101206689) (lf 8412724220483030745172) (lf 15101206689) (lf 15101206689)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3375461) (lf 7674755343157132083220) (lf 1597575)) (node (lf 303113) (lf 1144040757645852683) (lf 303113) (lf 303113)) (node (lf 1712335) (lf 1026937269984591930) (lf 1712335) (lf 1712335)) (node (lf 131407411962027) (lf 720652914045222924) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 1026904287253135384) (lf 972878685319921696) (lf 1433735)) (node (lf 1515699) (lf 8412670144302153367576) (lf 1515699) (lf 1515699)) (node (lf 118761551593620) (lf 1117012562409111616) (lf 118761551593620) (lf 118761551593620)) (node (lf 132507124760752) (lf 792716001010696200) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985488019) (lf 116557561364538) (lf 972878686393663536) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 981896874993221676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 104576584816600607743361050) (lf 1117018059967332424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832141422) (lf 114361557975048) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12819112095) (lf 981896878281670732) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 1080963973643829302) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 8412697199984778100822) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 6493992581253686394892) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 8781397859094644441110) (lf 10000375941)) (node (lf 24741897609229) (lf 1026904284635430936) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 1117015860944044090) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693613) (lf 855771897982861344) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 9328721964) (lf 828759099465662500) (lf 5436219409)) (node (lf 101717107957927) (lf 8634103130781108699160) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1144040757645852736) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 738678302235164680) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233365) (lf 9328721984) (lf 7674728344649111994430) (lf 48930482233365)) (node (lf 13624729795) (lf 1117010363385823276) (lf 13624729795) (lf 13624729795)) (node (lf 761933) (lf 8634031101774372962380) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 1071965570347876360) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 1035944471856726100) (lf 123705863954585) (lf 123705863954585)) (node (lf 50033081294923) (lf 8486466144289054965814) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927751) (lf 9372062999808240975958) (lf 7449927751) (lf 7449927751)) (node (lf 3522881) (lf 882806691430170636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 7305631313796454940698) (lf 4899151881)) (node (lf 7449468971) (lf 1026904284635545624) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 117653516124224) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 936859781019861066) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 139647305891884) (lf 7010555472807673069606) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1035927976698888236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 963886874261880904) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 855774093314916360) (lf 8523800663) (lf 8523800663))) (node (node (lf 972878684850667668) (lf 125353654517824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125908377247941) (lf 1080992560946429996) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114521759) (lf 9150639015030982262860) (lf 17114521759) (lf 17114521759)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 1080983766665396314) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 8855464076158700388406) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108016365720617126) (lf 9372026973210245202010) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457357) (lf 828747003763834900) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 7305658332095684329492) (lf 286739)) (node (lf 1035923583015338118) (lf 1080989264223535204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968260748) (lf 112155286896698) (lf 114362968260748) (lf 114362968260748)) (node (lf 925769) (lf 9372063008604333998182) (lf 925769) (lf 925769))) (node (node (lf 253969) (lf 83571943997464) (lf 828753601639006240) (lf 253969)) (node (lf 11879694480) (lf 981868287690866712) (lf 11879694480) (lf 11879694480)) (node (lf 102762974726248130400632852) (lf 1053958868151468096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 792714901499052040) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 1080963975187660854) (lf 7969786166841337839658) (lf 1237015)) (node (lf 69823350956087) (lf 112155286896684) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762026649) (lf 1080983764853276744) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712122552) (lf 909820588183601160) (lf 16712122552) (lf 16712122552))) (node (node (lf 1279072873855795212) (lf 123154362794056) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 127008023109831) (lf 1035927976698970166) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 7674539165976971395084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3359083) (lf 6493974572352735019030) (lf 1335443)) (node (lf 58827831894059) (lf 1144042957541720170) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 981902372551442490) (lf 16040714443) (lf 16040714443)) (node (lf 130857656139946) (lf 936825696159399948) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 1080947482513244184) (lf 7969885240535582031904) (lf 1695919)) (node (lf 1466517) (lf 8265105198911463276568) (lf 1466517) (lf 1466517)) (node (lf 12618104419557713788998) (lf 1053965465221333056) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958563) (lf 909809593067159560) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 125353654517818) (lf 8781623053369664536624) (lf 7895918115861830975622)) (node (lf 175926223028256) (lf 1080976068271767596) (lf 175926223028256) (lf 175926223028256)) (node (lf 14698504347) (lf 1117019159478976584) (lf 14698504347) (lf 14698504347)) (node (lf 140204310388927) (lf 891817184522125320) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302683) (lf 1035940071326973963) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 8486421108292781178934) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 9150566962934502342742) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 6494001588452941152268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 972878684648833046) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 819738699360550936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132506252353743) (lf 1117018059967332410) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574827) (lf 972865488697360416) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 119852807585803) (lf 8781442902787499622436) (lf 11879587985)) (node (lf 135802505339063) (lf 9371981900930087698456) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1144046255204073536) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 101165807435784) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 116553870213131) (lf 7674737355146901635140) (lf 88520954929301)) (node (lf 15235375299) (lf 1117012562409111596) (lf 15235375299) (lf 15235375299)) (node (lf 15101288607) (lf 8486466156383682871372) (lf 15101288607) (lf 15101288607)) (node (lf 3227913) (lf 1071975465952673800) (lf 3227913) (lf 3227913))) (node (node (lf 123156108132504) (lf 981902375571374166) (lf 123156108132504) (lf 123156108132504)) (node (lf 99740291179273090748661770) (lf 8412697182392592056374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 9150593986731289870426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7969930265536739541004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 221195) (lf 3383707) (lf 828753601236353050) (lf 221195)) (node (lf 11879702699) (lf 1116976278525132824) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 126450682888256) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 720652908340805640) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 100059853537291) (lf 855785095410728998) (lf 12013723795)) (node (lf 12416639129) (lf 1144014369366392876) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865689) (lf 1035944469373550664) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 1071946878649925640) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107160603) (lf 128649974513675) (lf 6107160603) (lf 6107160603)) (node (lf 1026937276964839618) (lf 100059853570102) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144037465285836958) (lf 8265105231896812109908) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3293463) (lf 5903633720499123699724) (lf 3293463) (lf 3293463))) (node (node (lf 15235113123) (lf 1144034161448697946) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 8855473083357955145782) (lf 44535388921925) (lf 44535388921925)) (node (lf 6913040457) (lf 8855464099248444571744) (lf 6913040457) (lf 6913040457)) (node (lf 3211601) (lf 7674539170375017906196) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 855785094202769428) (lf 1106053)) (node (lf 3288653861) (lf 1144039659006836836) (lf 3288653861) (lf 3288653861)) (node (lf 5436465227) (lf 123151745351738) (lf 5436465227) (lf 5436465227)) (node (lf 61030211084331) (lf 82471626653704) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 954846692946640920) (lf 7969759139746015428640) (lf 1187975)) (node (lf 16107577488) (lf 1053925882802536472) (lf 16107577488) (lf 16107577488)) (node (lf 119311307530437) (lf 981902372551442496) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 891794094777597960) (lf 7584210993) (lf 7584210993))) (node (node (lf 84022336846697872777953286) (lf 1116992772475125814) (lf 7969849217236121141290) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 123151745351724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9150593986187843240088) (lf 1035951066443415624) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1040507) (lf 882802288551657480) (lf 1040507) (lf 1040507))) (node (node (lf 2214846491) (lf 126450682888203) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575865442438) (lf 918834384642572342) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772459235) (lf 9371972926716181774420) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 6272613637970259607564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3244399) (lf 6272631657866327261206) (lf 872488965)) (node (lf 129204361715875) (lf 1144050653250650123) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 1026940568519524410) (lf 1712209) (lf 1712209)) (node (lf 7584194667) (lf 101165137043478) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214731789) (lf 1143997877296545816) (lf 7305658340891777351716) (lf 2214731789)) (node (lf 12416491669) (lf 9150566928849641881624) (lf 12416491669) (lf 12416491669)) (node (lf 119311441748119) (lf 1035953265466703936) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 747682203089190920) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 131948912001035) (lf 972881985465417790) (lf 1253401)) (node (lf 1597507) (lf 981901273039798316) (lf 1597507) (lf 1597507)) (node (lf 6241869909) (lf 1144042956669141064) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 1071961172301299720) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 1144026464867303500) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 8265096208204882935862) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 9150593984532266614870) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 828755799320117260) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3506553) (lf 7969885235038023893014) (lf 73735)) (node (lf 11068532859376786243596) (lf 8412535036313332006936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353681) (lf 1144040757645852730) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574767) (lf 101166881873968) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 125353654517804) (lf 972878685588357156) (lf 1204243)) (node (lf 105015642841255) (lf 9372062965723380514840) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 981896874993221704) (lf 48934106603545) (lf 48934106603545)) (node (lf 958565) (lf 909815090625380360) (lf 958565) (lf 958565))) (node (node (lf 119307817394327) (lf 117657073008704) (lf 8781623064364780814404) (lf 119307817394327)) (node (lf 55531042054213) (lf 1117015860944044076) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114603727) (lf 8412724216084984234060) (lf 17114603727) (lf 17114603727)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 1026938372113596502) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 9371927874227233570870) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941383) (lf 9150612001129799385178) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 828744804740546580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1269899) (lf 3539327) (lf 855785094605422618) (lf 1269899)) (node (lf 11745452199) (lf 954846689523925016) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 139646433034304) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 792710503452475400) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7748434236364146507923) (lf 981884783653765174) (lf 936849888703545382) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 131948912001068) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426767385) (lf 1144030862041055304) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712130743) (lf 855775192826560520) (lf 16712130743) (lf 16712130743))) (node (node (lf 86871821664394) (lf 136347495432199) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172895966150788) (lf 981884780365168694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 9150548947436481200212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 6493929530858903093260) (lf 3195163) (lf 3195163))) (node (node (lf 15369281699) (lf 1035951066443415563) (lf 15369281699) (lf 15369281699)) (node (lf 59928551710733) (lf 9150639002936354357302) (lf 59928551710733) (lf 59928551710733)) (node (lf 925799) (lf 9371981940512506298464) (lf 925799) (lf 925799)) (node (lf 3391829) (lf 6272613642368306118676) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 7453367392674450538516) (lf 1597573)) (node (lf 401447) (lf 1080990363735162982) (lf 401447) (lf 401447)) (node (lf 7449731147) (lf 136347495497786) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176133265261609002) (lf 104461456883720) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302667) (lf 1008889888475185176) (lf 855785095008075808) (lf 1302667)) (node (lf 1466531) (lf 7896125281440327368728) (lf 1466531) (lf 1466531)) (node (lf 118761551708356) (lf 1026940568519524416) (lf 118761551708356) (lf 118761551708356)) (node (lf 13577312605488510795824) (lf 1071938082556772360) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546408279781031942) (lf 9328656442) (lf 855785096081817648) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 131948912115756) (lf 105015575691422) (lf 105015575691422)) (node (lf 1794139) (lf 1144037459110920264) (lf 1794139) (lf 1794139)) (node (lf 1007709) (lf 104465953177608) (lf 1007709) (lf 1007709))) (node (node (lf 4228112411) (lf 136348502523976) (lf 4228112411) (lf 4228112411)) (node (lf 4899528773) (lf 1008906378532159542) (lf 4899528773) (lf 4899528773)) (node (lf 15504007363) (lf 9150639019429028773972) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 7305631306099873546252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 6494001593950499291158) (lf 1409392645)) (node (lf 128654337392778) (lf 83567715909656) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192781) (lf 1144034160575987770) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 936833392740794394) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473609) (lf 3892674571) (lf 6494019616045590200356) (lf 3288473609)) (node (lf 30239992635415) (lf 8634085116382599184408) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1144039658134208576) (lf 135804250415303) (lf 135804250415303)) (node (lf 811091) (lf 891797393312530440) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 139646432919563) (lf 936857586492899398) (lf 18143619768329)) (node (lf 13356277955) (lf 1117009263874179116) (lf 13356277955) (lf 13356277955)) (node (lf 6510321741) (lf 7896161338824648720460) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 972885277557686280) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 1008922874092453972) (lf 6509830161) (lf 6509830161)) (node (lf 5436416009) (lf 8855392018564662329398) (lf 5436416009) (lf 5436416009)) (node (lf 125909249589412) (lf 9150621006130030886998) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408193) (lf 828759097855049740) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3375485) (lf 6272613645666841002010) (lf 1237127)) (node (lf 4228259887) (lf 9371765728147973521432) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966672) (lf 1144046255204073530) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 110621361578709332567638062) (lf 104465953677374) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5570207763) (lf 131950724382764) (lf 7969885242734605287460) (lf 5570207763)) (node (lf 135802505322647) (lf 918834384642424876) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 1053954470104891464) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 747687700647411720) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428007061) (lf 123151745286155) (lf 8781623070961850581072) (lf 119309428007061)) (node (lf 97926681079912863791333380) (lf 1117018059967332396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14698602655) (lf 8855464088253328293964) (lf 14698602655) (lf 14698602655)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 1026940571136852058) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 8855446061760190873654) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108016365720846534) (lf 8855491117547673960538) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244363) (lf 5903651739295679725588) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5167521805) (lf 83565836697611) (lf 972878684917268506) (lf 5167521805)) (node (lf 16040452263) (lf 1035911484024553496) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1053954470104891456) (lf 14430134467) (lf 14430134467)) (node (lf 140203773485231) (lf 891789696731021320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876947) (lf 1026920779927552054) (lf 7969849215037097885734) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 112155286831148) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622509781) (lf 1035945568885194824) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 936839987327189000) (lf 16577781975) (lf 16577781975))) (node (node (lf 981871590588432522) (lf 139647305891904) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 1053942375476838454) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401054597152) (lf 8486484175180238897236) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391773) (lf 5903651734897633214476) (lf 3391773) (lf 3391773))) (node (node (lf 3691307043) (lf 1080987065200279648) (lf 3691307043) (lf 3691307043)) (node (lf 100344827939107644646129676) (lf 4832362554) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098341) (lf 8855473108646722584676) (lf 8121098341) (lf 8121098341)) (node (lf 3359063) (lf 7231844334202947633172) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p38392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe521cbc063072d0e460318390a5a71bcc38651bf868e46fa8b5c06122d54b461409268a59f017c0d2815502591e460d2805f029e1e42966c5a300691e7e420879e810f01d404352cb8dea1c32964c1a9039546ce2c391b2a58f0124962c0750192021a1ccc06307314b0e2c281cea58315bc2b892bf88fa14ca3dcc8190f711f8e3dd87e2a57b036409c8116a57701dc0d79296a31706940584ccf83be07ea605c07923151d7e6058ccf06222e4a049c75f01254ae6069842501614a5e069876b884e02c23aec0570126015c3ae884d0ed64a5c08b46998d32111a95bc07124c14ad63e7874aa53f015c0398741253d4ace19e9298a5631f443eec85d0fb94abe03c826f01610f9e03d83e6a48f033c0e647d38126491c08c475981261d643ae885b109a1d2c3e98069000e0e0a956c2dd06510fae03d83eaa557018413880b0a5530ecc2225263a4c60712952c19f00de4a92953c4270ae54a9607082c124c14a8e01b8084a53f105c02b833d253d4a8602b929f874e0e123b1c76301254a7615b82e6a537015c09f8118a533186c1e85297857a083294ac74f0fe14a4e3ac8092908b218c42286c4a5230bbc173528f80ae00f41dc806896ef0c2c5bb523d802a024c91e8738848301e4120528d84ea1a3a945c05f036612f409747cd909a1f323ebc7bb0fad1d6e3ad8092a51309d43515287a4ee0cd2921c1df24854a163a78756a50714d42378522a45b0184916528184e60c92119c071046549fe1438334a4fb0c2c196527b90e21ebe43187aea4f3032c147525980ea032c92c527790a61f0293ac271041949ce391885110c621823a2c7450ff548b6138922c88c7118c2bd480f90c6203a938c28d0659487e37182c3043e0cb23d6c7ad10de487a429c85510a51d863b08092a4df200c41188748fef218c3fb526d865a1d263a487ac8e571b9c395526b85360c44180486d90de21b490c5269885202c2933c4350add1e5e11a8093247a1e5a3cac85b0f2949960ee85cf040d1e3e426878ea4c71e2c3a7c84d0e9d498602c8093248e047a8c6c86f0f591d5642e875490871b14391918d1085497e92d872aa4bb1b5490c925b8e46463443652598092021a92bc85d0f2d1d063eb80930e821d8a92ac75d0125494e04983850eba494642687d2a49f10b42b9524d81c24912925c07b084602c2922d24501254926426876aa48f1dac426875ca48b1d7c8e38116a46301d4918476790b61d9a919c09324661d2a921c27d24830184165820c8ef320e43bc523f833a045a3bbc85d0eed09060f082408f9f216c3e7523d90ba1d6a0bdc07702f548ee04c828e8f230394096476d8eda20e43c852358ece216c3a5476590ba1d928dec07924691e4e03d91bc8e7f1cfc3c9523990e220c64318830a46f1e4c049873f0ec148d613c823c82ff01dc076817ea467216c3ac5231808e021a917c09901360ca2916c1df041948ae178870ea453018413e81df041d489e03b817e864710c42b94321864602ac1905225815a0c923d5c66d0e691d1e3a387aaa44707a40f586d28e8b1d1442b52218a8206f42bd521f8f7a0cba90ec12505d1486e0b8818ca4331b7490152178dd60dfc25752058e4615f49028860a42b1bdc1788710a42720843a287c5065d48468e080348e931d243de520f851a2d72906c6e90e55482e19782c524131ef43d2c86f0f49481e2bc87f7240b218c40e52038e2e1caa900c4370d451c2636a8708a3ff044c1624847908e1b128fec7810ff321543fc480d901a21bc3be51fb8de21cd28fcc06709c23aca8fbc81510461ed28fac7f523e721bc40651f1819e0a3a3a1c7430f520b128f7c5230d8a204442a8846a3db12bc8f5c7f50fff21bc3ff51e98da600bc01885a6a3cf1bbc26e81130961479613c8238a3c709dc11d51e186ce102a8efc50b0e1947761ed840a88c7214c42a881e88b3116404e8462a3b71ba418782c2a3b31b6426984670919475e00d803106e147560f08238a33f0d1c8cf51d380f610ac1a383eaa3a347447a683a51e8947461dd83a91e85473e21881b3099615aa8e6c09d015a07328e5c06307261bfc1c851c98faa471e41c876ca38b028c0548034a3871c8c415885510c947060f181e50da546fe031842b072146f621683eaa3771bc437a8568a3731a8c3558275236f10d405851b581d6121a8d9c427236306a42b551af86860d1415886d2a35b057428e51ab829e039408651a9812e075605281d0839f075404c81cea34f1bc438851a5884e11828d1c0ab03a1468613a868ca33f01ec21583e2a33701ec1a0919aa33b10942b6c063067e0e4a2b4c56d015a15a28cdc40308460f8a8ccc4250721465e391832d10c2218c3df519583f207dc01a51938a721c6c1e5863b232314848c7c723101a4636437885ea31709ec11e518983ce08e2414c8631051461e12891858e461e7c4208866a3071c6c29c83cb0a4d460629a8522a2ff213c8bec86f10d945ee36a86e109c61c228bcc6c922ef0bcc8bac5110e2105e607a8178a2e71b3436485e50bbe09fc1064db5a2e6363426a8db4a2e7136c2738d74a2e31b543718708a2df11e423d8034a2db1c7414d830905fd45ae0f38277042945a629a91678e3611bc2904c999932136c26f8c6a9933319c2788c98a2cb326c65984d918e9458e145864304a1458621e84411ab1) (ReplayFast.packedGroup 6 0x4e762cd8034a7371fe424753998dba1c229cbc27906491fbe3e587eea72b207440f87f710a6123c35c8708a727070c2c053858c820ff29b6c59b0b3200d29b5c54126d94d869b589f726c215344f05361a6c228749c2937d90261e7c9be806d00e223649c1c28904a54d869b0936b13ee4e0c4d7939188a21a8a9c1d3850e3614e49c186f114461b549c4918ea7071cd41839385102e1edc037807127054d863338a19270a204c41993610c7a2362294c52913c14e3e0d68176a6bf14dc9af538d8cea02c29c5c6e10e1249de93b832ea713192446c5385a6d64e144fb53878516094a9c2c06f00e615342a989e113b211bc2945383860624c29c0c4d526ff49cc384537d8c8623629bbc83310954dae9bb936b1412191c46c536b92624dac46c537ba31a1df29b5d3770e424dac037807300e2192431e8643135e286450e85970cce18b439a830707b60c0c4f087b5102a14929bbc54112d64ddc49853798b2e16ea9bbc06f00e24ddc35983050f6a1e149b653778e3a1c8c3c3936ca6eb01bc03886b10d86217c8c6830512614dce3f38812a6df01cc036936ea6c701cc0389362a6e307d412a536f887e0ff29b6c06f00da4da29b5c6fb13b21bc451184db0dfa240c038896b22e221443d7916d12614da60e0818ea6cf4a0c40888530e114d96213845701614d8603980710c96199c9b053638b22187a9b0c62114314d7e2348526a6bb1f9c3c1535b80ea03240585359867e0e429abc04b01110c6617d8318a6ab0f9c1f5834108254d4e06892d68ed706a4068876aa6a31674316431584be0cac3b087b906294d3e01e83a1070a4d3695a8068a69709d435084290d114d260119226a68f06ac076817682f314b40bc534581e605da9a1c1a10582045a9a0c12d026a12f40b5533f81ce068c0bb533d867e132c979533b8176010c1fc8084a673034c14a52cd8b4a4b3299bc275265d17462e885d70da54cd62d386d2a667033c0e553318156072a997c6a105294cb61a583490da54b2606792c8a6574a4c1b85329884a0e4a993c83910221482992c27524f14c8e2348520a64302ac91d531f8b0e074a98ec1b302594c6e904832ca633005c04353178b2e16e298ac6670c614c4e13a828ea317017c8c5531184ce4952987c28f261b02bc22d530b836a0c7a984c273036a4a5a8dbc1b5236d4c1e2ce8632a60b15dc222530386720e0a980c66901614bfe139828ea5fb039409a52fb80a20dc2968c1b100be4b4297cd29306e946de14091b6a5ef165c31952f58b3a1792979c43107214bc615486d2802b04648e38014a5df109422d52ed80920baa975c33f25d312e41c852e7867e0dc2972c03306e54b8e8e081fa8d8b1edc36252e185021a3296fc73306414b7617e8842a5b71ccc19252d986720e1296bc58703a14b56072812ca57b1f1c39152b9886602c2959c63f10454aa63998281064d470e8e183cea54b200c39e52a3a3e61482950c33f06e54a7e066840901114a6e19f8374a5331c8c3e3832ea5270d141a186d2a4d721944108578a4cb034422d525f87f61fa4432525d827e48fa175c0cd010d0b8e17186cb05d5483606481ca8ebb01843ae51818e2e497a8b2c41d253d21be06092a890d701cc94c486980e64aca433c2692549218e02e926490c31c5c92e485d9932459242dc1992579215603192b8909b066494d484788324a82420c06d254520f638e926a8c471c5c906406980ae01a2310c7190c41187e38c86228c3b1c6430f45b58e321872294c71b0a51149638d85248a431c6c29043cf8dae16d2042c06d010908d6038823482e701bc0b9438580ba0e121c4c073079d0e0e02e8382870f01741c4420780ba0e1a02dc05b040d047e02c811e8233016408c411b80b2046a08ec0590239045e02c8116879b01cc1e644918db2124224ac6d90929124e36c8492891f1b6424743d180e60f42393c7170e4d0bfe38e82fe8a4f1c6c29345238e36148a41dc71b23010c1638e830486071c7418143018e3a0c02246c6d909191ca638b872890732154423480190aa20023ecc8550fb11ea642a87a88ee721543b9482b90aa20aa411c86310c11f9643187e48f37218c3cd477f90c61dfa39dc84d0e75201e42688068fb7216c949473790b61cda3e4c85b0fb51f1e3e487c68f6f1f243db47a38f921e8a3c3c7c90f0d1dd63e487749043208c410481590462052401c82310051fee41187fa8fd3208c3f4478590461e12419c84110651f9e42087e6905b2104416482f90de20ba3ddc7bb1079202e3dd880a8fe71eec3f94819903220ea404c83910111ce642e87388f9721743e5472390d61c8a432c8690e452186430872290bf217c391484b90ce1c8a424c8650e451b1642586c48e7b212436240158e7a005239dc73b00291ce639c80148e6f1cdc00a523f81c2016491f527580c249d2941c71b25051cae38b872aa3c701e48f151e580f247928eac07923a94666031919887c701ec1f1408d80ea0232106c06104190f9603d83e487d301ec1f4421580c20852108c0610421083e030820e84270184109423980f208e211dc079047508f603c823ca31301e48c4423f80f208fa1c9c063072504b602f812c8267017c099413580be04d2044c0750111022e03a808a8263017c098412f80be04ba0bcc07702f105de03b817682fb01dc0be439580c6)) (q (ReplayFast.packedGroup 6 0x50727e2c029013e04b40a8815502b223ac09a80a100ea01dc17a893d063e247c7e281c11256154c4a0830f202e42967f481871f11405e0c081831ec13f1648f807500ee405c495855312820c3c7e2501780ea429480b90071f4b06147d250a580ee41b480bc4f112453f167cd9063030a3ff23a0c029013e04b409a8741127a21e637a85090e211d0648f88eb0052027c096813501420c7c03a8879283e05bc3a0830f0aba250243cc91f11d6027c014813501420c7c04a807500ee1e440e8855312820c3c83b8fc5030a405a0b7c075283e1d04184816f12511d067e28183213d05bea0f816f10f212a403d807500d60c3418789410aa624ac0e08f99214a06147fd815309963b3c85390a3016a13c419e841d0e820e0aa0fc07720c241dc0e08309061e24ac2a98940a83b407483f81851f954a3e13b81e7041d48d69479235022d506e1389412a83318f4116941790be463417f541583da07bc369541383be083a22fc5710132117aa08c41d067a0e1c95883d0a81f16142b8540d81c21f4aa05c0b9018639baa04c1430239501e309823aa80b1b943945403819e50060d380b0a7ff033c9fec1a901614fee2198396a7f309bc8ea53f780624ea48b7810c90db21b442753f58b220f3a9f9c05125f14fc61f883ef1ec549ce36a927322e14fbe1459196a69b4d341c153ed9ed6050c7a853eb81a203247b453e9874e081a9f3c50106e14f9613e831ea7c7208443253e180f209e405853dfa3363d9a9eec27d04194f6e24584f8a7b303cc913855d06414f5e06c80e11ea54f5639c874ca7a7026c18f47d380b21f4a9e8c05100694ea62cf82358e021b4a0edc25b03b6090c11a537d835603b409a537589724dc621883968a5310ac2944fd99fba12e47ec535d8a7a15e440e87f7073e12528bcc547010610049ae8190944713fc1b8429781960222148c29701360a4250cc435234127de8be872693b3144438a49c588ce134424749978af625ae410887492631fe443948ab8dee1c3a1ffd371138a0ffc8bc8931144601bc03684cf12d627dc28885051156276407d8467032247f4247496b932e4dac4b54997899e45e44988a230f021e1c3fc8801104a4dd40de88ab0a12265c4ec846723b228642bc53758f0e209426791790af54dc68bc8931144601bc03683ff099e142c28789f7115606f4910818f26c31dfc40e51799262288c2a28541138a27dc28583fe944f1b342dc4a19899e4d8451386e7095e0e6c4cb4a0988ee127a4d7c27b23a9236628593888a530d1c1c943ff87fe14a407c89971262288c4d786c90dea127c4ec89c508ce134c36c8545091e23649be93a8935f24c451187eb856a1c421ffc8d90a520ffc3f589c526fa0d444cb8931144626bc269917893c31bd448149af8a5203e436c8545275212523f5c0f906ce282408488ab0fd6191c036807126e11fae037806d0f421e140c581bb12d50ffe4d7854706a201b403989af0a5227841ff87eb0f0e03e4037819093c318ec3228a1914120de615c937886df0dbc00f83788a53265c29489c513c227dc9ba88d8a79f033404453cd86820dc29bac53d26c2289c36c893114461c5c036807126fa4ea4425879f04aa07cc9ba8a0927731c349d8c6c70b754dd69b08a270e2e14f4272835726ea12329bec9311446191c31e8a091432165c38a8a1d856616ea4f0c9970a522714037807326fa4d7c4f093b111b2191c32186490c7a282450e89af143211442cb83db0b1616ec963840ea763265c29489c500e601bc9be935f13c2151436c9361144e1c5c2a489d908ce134c9d4848d091e0d441ab8a09109624c4511806d00e21e7c46c80fb04aa22ac0f982f505761b3c2df53a9a6c2289c38b93a58ff621929bec529138a1b642a288170f0e20549d2937d14394e969b08a270e2e01bc036886511b219240c789af036e4eaa8bcc9d909da1bd4455890385ea1c42294d38926c2289c250846508ea14a44ec8811102a1b9c4008875275212c490185690d9224c451187111262288c8bc88ab02260bc448151799262288c9b08a2722f24e9448153a9a6c2289c37389311446136427089f7115645e4481896b061e480a9c4c477094124c649893b08a5301bc039846508ee14a2310c6370c4124c649893b910a2203c9c489af279a213c8be9361144e1b7436a871700de01cc41188d90c7a286439385250c9627841ed93a8a79b14ec2a289e1278e27129e5c47709494f261858302a713151c9dc885126c2289c36a87172712208a9e3c477278b0d9c25253c38e060b9a9e0c47509454efe3258726a7734d8451386dd132e4ee438453bd909620cc30f53bb8d9a16ec2dc805106860dc29dcc931099e13ac26f89c513b24ede23a84a0a76b0d9c25353ad853a0aea9b1c82f0f3124c649893630a8a27129b1d3ad13c211dc4989361144e1b742a389af26c61c24267849f06ce4ec64cb860514114d8e4988547135e4eb44f084770e4201cc036807110a21e6c41888d904aa07cc9d883db14324d8c30f8a090b1a4ece1b385bea76324c42a089f7275a2784299854f275f039c0bb53ad8a7624c29d5c4510b154e8e381812505cd18863278620926303e49b08a270dba4e8c438920312620c2c4b553a98c8e18f45048a19274f165c31653a5861e25aa9d1c77f00de01b40c853a18f0a21929cfc09902ed) (q (ReplayFast.packedGroup 6 0x227aa4bd4871145258e4ae81bd111515fe052809703a61bc4054806300c2525c23094a70afe250c44580671daa3b242e5860912d2521c4b154a7a952227a2bfd4970afe20943e394a6a953018c030898f00ce3b5476485cb0c1227d4a4389f0a94f0184a548ec9043e529c76654a984524234a53c3330d420c1c8fd54a59d92087c766532f814e025c99754a380c252868468ec9293f086c763508d844208a4846549d8a7a15e2a4dc0611fea088474554999d1e0884805494d912e26f40e1894ca40f481c246549780c23b641109090a92b0a3c35550b980c2525485c82211dd55256030821b044e3bfaa49c8a9111e0dfc44c51ef8dda47baa48c21d0432431aa47c6f10e1d5236030805f053a0ba2a45c6f129130bd4387548780c60184a42c5950bc9485e37592a5242d520e00e820ca9031d443ea83a70706001c034547f8c5218ac2ef547da4120cbaa3dc339073a0e0aa3cd1c5072551de2198392a88f01ec03c864b0c36511c49a893328eb167431a52ad84fa4ab2a39c40728e30d041f148198dfa1cd23f0d223041919761c4865d10321f82a37c19d01c2047aa36c47f28d70d3c3695469829e04baa33c26300b5405e0d0811e968b154c5a24dbd8ff21f026d6c6d31b0310bc312834f07c930c629d85451b012d163708b450a9a36b25a2c6e10d761ae45a28dbd1861370642588330b6936f6183817106021ed440a853b0a452d1637086b70db61aec36f8dbd0e6a192c33b8b451861204e4198812968b37040b890171689519602f812f005202c2a31c061041e00ac0585461810628ea8f7c53b0e360a6c0b891ee901b148c406818ea8bf11d4a2ec7030da526be2cb92f7135e18b2a2dc3db08214f362dd85b900a24f32a2cc6490106515e42587e70801515629a8520a8a7191c0fa828704ad5146187832ea89f14349c4544d80960232983c07b00f24c1aa25cef521e20e8487954498e2e1c644a08f891269511e03d80790cb218c449a544580f601e43638632a887151407d9076a8831bb42c988428f571be43d5543f85360c4447a543d849a3eda829c30711e90fde31d83f69ef3414c7be83ef1ef1414e1f883f520a550ee379870ea87300ac1065437887e49aaa1ad3e30af550ce2828fc4a8631b342dd542780f601e497b8075005a0064a13473d8e7a1fec246542f8a864dfaa16c7fb0e7950ae1e591689f3719247cd54298c961ca27f3cffb1fce060c7af542786ea1042a11c07b00f2191431d88d725ee2372a0fc4ff276d506620f866110321d829bbcff303063d5a967c5fb0c0e282a808c07500f23ed40c29010a417091c1218fc09f533ea412290c89fef01ec03a8451081d3f9603c8fe52416060c0c28ff6a4173f9403a80791eb606047cb4f9b80f601e431e86471f3547fe1e58520a3d713a4234848e82df01ec03b816e9fa33f447a881831fa5429637791fea0ef119c26b848ea0c71514377811309ae03ec25891eb091d1d0638e93a487ef164411683cb0c3d05be23b853282a3418c0b787410052027c096813501420c7c1fb815110f20a6c03d807720ee1edc1808171257e27aa83bc07710ee42944f5817120ed42962ae862314710fde014809f025a04d448b85091f8a05460aa815107ed418e0b787410052027c096813520c6278628489e0a0fb01d403b905d1fc6061c7c15063922e0c244bd50178c7a08b4182861d0f6720cc3d94fe580ea01e403b8f8520be061c7f24ffda6ee18727f4d25b0e513e6e4d892f713593e2603d80792629246e48d8a2b0c86237248dc6370c7a237a47ac71d283122f645e863f0c7228aa45eca0d0c6e283a1fbc07500ee0b1647a907c82df1d0404f8029025a05bc162815902ae054c45e42c58052027c096816f026a054c83982c482df027c014813520e605bc1fb82c48e8f1b8c3a348f5a02e3ff40c28f9a858b1d0447b86e30536043c050809f00ea0c7c4ad830924160b1480b830111e31ebc3d343f7813e00a409a816f276e1d04050807500ee0c7c1fb88f102e223d42a9891b06163fa47c4818720c64b3c83b48f5813e02540e888f487ef00a404f813507ee429418483112856508a852c10f02e214ec14d807500ee0c047f48f890f6a061c40a920b12a241fe234852287ef00a40b883f7259e507a3a1c74310e541f6852906291eb509c0b883f780ea01dc1fb8ff0917b05c403a807720c23e1c0c38fe68e8f0b14384874710b10fde83681871f2105be04f80a1063e00a404f813520e641f40b788f5117a01ec03c863d0c8e50a4486416f8052027c096879102a204d48398741026e05bc0b888f500ee41fc1fb907709e20c444b0942b8aa625fa47ac09f005223d4096528588c2103a47ac109013e00a409a907320fa1e44096815101f21b543a0871d250a23d429d817108d2509643288150a454a1683986d50e3a05bc29d895108d24a14a12939aa50b154c4bf831110c141f63c88029013e04b40a8813511ee05bc4ad507380f601dc95f43f780f601d403c807720c241f47c390731d720fdc05b824b108300dc0349285108150a697b88fea84f23d427388fca84b25442738960a847508c2738951061223d2a11c961061223f283fc07900ee41fc88982fb226d482e371829b0612482a7e2c6f50e211d067e287409f1f061c0c08f8ea7374e6c4245421a74a1232a0fc07500ee) (ReplayFast.packedGroup 6 0x179a9a4c4f109ca13644ed89cb201f1bfc4b1488b8152029404b806322b61184a4f85710dfe222a2f3c3ad0bcd0e1e19e841d015202942e1949f0ae215bc254851f293a0e1a2f3c06300c2088480745e38bce1b1c2f1531982c252d296dc3c1075a4502833c21d224d3e7e89f8f8d874244ea712c3ad1c47018c030822121e5056e0ad80630e770e94330c3bf1e45197e04b931888e311c483381851f3d11c60c381811f19110e23a93c488731bfca4342bf8dba1c9a102c3db0c59056e1df83a5112e018c10284cf09e21394279857709b2276c4e588b31daa056c9db4205888210ec1d280632692388c0308efb1c4a017c75684390886225c05480a500aa009c7a294ad026e057c0b08e971daa03640cc92db0952144c2b585710a3e11dc39284a52972491492a875b0ec60afc16087dd0f763cbc3998f470cbe19843098593040a485c238873b079a00fc7a08e7f080e0f92a5cc06100c63bec13582691e8e1ccc79752db80c6017c756819901b2018477d80a7014a1f4c13582691e8e4b6c797534980c601cc0378f411d7e14bc9a454ad80c60e940528097295a073476a54ad912e018c1d28f450a3a017c756843b07623ce4a518e97027222cc44994ab8c0a0d9c45154a988ee15aaa51c15f093a1472a4fc6f92951527695883cca9370c2c90c5495856a1292a46c33d079950360ce940ca69302949a453d58df6258a8f5c2b5271142de1609244931724047458e6b03063a22480c9011cde061475a4901830e060473648f9a5523c8a457d3d500d1225e85b84cf0afe029404b806100be22bc09b81d3112e1bd4280908b11f252344c794ab130640ec29e881d10361fdc8be8901292a15744c594a323d552564d1949d0c45240609b94ab014a025c0e9806300c2017c7648ed51d42172c1608901132952360528097026e074c1df949f292a04e47ec894c92a7018c1d28f22929b018c4a648f9814a025c09b81d311e623e41df949e929b0e9474b4897915e254c44b894d02265232874d48f217140ee29e857a929b254c4c34897912e254c0528097115e04dc0e994ab00c2017ca4d489792a6029404b88af026e074c02f889729563a8244bc953115e225c0898986920340ec7684897814a025c457813703a602a4874894d0ae2018c76a80611d92172c053809700be24042f285e729521b3c399829505da225c7664901a1162402874c8af211623e24a9c0a5012e22bc09b81d30afe02a4031806100be25342b883bf293e254ca4a811311f243a42f285e70d9e1ccc176549580c6017c1d28eaca1d343a40528097026e074c033949f03865252a4fc063074a3b52874c5fd12d122be45782f521d152562fe89f4915f52542bf949f129a22bca5485fd1151525685b857f293e10dc05480a7014a025c2b88509292a22baa4fd0b701520294a4f948f295a223aa4fc2f5111d523684588f2a69f017ca5c52a9874e0ecc89c50e9929a1c3a85bc94d0e1922be44f8441115d424e233848ca1171bdc178948ca08b0a3419a502d86724d3a487c06300c23bec85b822321d123b6031806107460ef477d489791da0a34487457fa97a0bd42bf4883842e086478d457f8afe52f48168883113e531444b488b81520294031805f0ae252fc2b748839116227c052809703a6018417888830382424a441d2d3110540ee95485e6a05b029404b81d3297a15fc02f902d208a422c7598edb02723a7415b821b2075422e052809703a640b4822805f211604fc0a282191fba0adc81d508ba08a017c819813b200e0adc10c903aa05b018402f908b028605240a58fd3205a0adc10c902aa117018402f908b0282051c7528e87056e3a8e10d8ea2a117018402f8ec91d4204f474582b7293d40ee02f903b1dda04fc84554c5929a258ca61504580c2017c7809045027e424aa61d4c3298a274c2798986a98b1374270898ea987227c44784d91131258e031805f08ea133244bc89709ca223a4a6c0a9014a1bd44a6488392c6220aa60c6f10e1952f62bf94bca97f11f426654bd815202943888fc5129b1bc42b848879e520504754457f8152029402f857f110e04dc2b88501296a25347ec94b99fae52e4748805f297704e475454b980be3f5c7674fd98046005c0864fd79fb204fc0a28fd69fb33fec09d9030929b221c09b857f296a02a405285710a0212ec030805f129a3f640a294a38276526e110902c9fb315fc44380a5015215c425d8501026e52d415a894d099e526c09b805f1fb252aa4a6c137056a52d40318061004e005c4a68e8b1d1a3a5c2e594ab073e3a541ba948712d2070c4fa494d826e52d44a694a2a96f016c3b6811ea947029c04b82b3051e528a4a6c13701f62532a5ac0a5012e074a443d4b5110d27de4fb881aa96b15fc05280a9295b14242b8549d93460c3c4a148878afe221c85c8883113e15fc45b84cf01520294445830f0c4615c443a85011042527444b50b9814e0294030805f064a0b8a443c2b30afe1c2c85c94ad11160a1445b806300c24cbc2f388a90dca221ca589202a9670c3c31194b1865a52be3e38876a95b227c052809703a6222c0e094a2910f0c2c44348f991f2070c47654ab931e223c0e189429fb304fc0a283ad1fb1254e4e981c312a552a603180610cda179a2bfd48b099e15faa53d48706e9258e10188a88aff15fc4b181bb0382)))) (q (q (ReplayFast.packedGroup 6 0x4dc05b80d900aa0df44de80551e7a0ce4022873903b20acc775437d8ed20df43ad49bd921e536ca0394b926ba07542bf8161297e04dc05b80d900460e6c4de934306563cb40c0938f1d794d0e12e80c30332015401281c50f16528c924807126863c2c8f28f2ca833197ca0c54a38f161e2492487db06fb0df408c540780c2528c77c534f873e3b4a7c8c0a9012e009c00b845b0a1a0dc274ac4870da5254e0c381811f21075648783ad03aa0ea448741d592a602dc0ea8edb121e3a541cf8f3f29a6061c7424e95816e03e402f81651e9a26f42c5889e83ab243c74a80970b0e0752754c3350b02258e41087c492a702dc09b813929a23b6a2bfc57f016e03e49a7813729a115fea6d857f12a63c9a44cd41f0a1a2262476c50d039515fea6d890f11da02dc02f94db1d52036448794d31cf200fc4b183ed08063c9420e833d280e1da42bf819d29aa3ae2a03c0611dea029c02a80250fba53641c494071e0d15fea6d80b700be3aa4a698e7912c6243c20181871d9e537421b80d9023212a42558f290afe46cc289847729aa14caa6ec0b729b6534c73c8587030e3b3a4b1c0b701f202a404b8027002e116c1b8941f0b0e017ca6d8ea9121e02dc07c81631d9e258c2c18f28a9b70eb448754d3802e4a7a98cc28b0669432e2c493189c470ee41df914e937b15d40ad490fa9a6018c71194b9056626f448782192195536603881dd0e71535e38182eca9a702dc03180a50046534c0318097002e06140438e7ea9ab02940118176a9a705dc75f54d1814a025c0e554cf8d921282a66c6cd0949532e1b39104a9930d9c51384a4a98f225c28d54c388ea1292a5fc0631da63b641cd8ed4a95344e479c83b11e85528e1cd8efea8333a0c1cd8e7ca6bb3c5c1cd8f18a69323b479152db80c6018437f85e4a2730e94a634085849a0212882c5950b71437610e8f5ca0cf029404b816103954096116916ca01f403c79183b72271403e1d5839d1e413e7e37087089d3f419c87c4e9987520ed479c4e9580c60eb48e8494d87720f048a845e78432437205bc0b70bce018c4a692da9403029c052831e937b0a1410e890e911708ac8b645e7816e018c4a68f2307523ca205bc5e70b0602da43dc0a7012e0a5205bc0b7111621ec4de49f19e920fd4741487b874a0e7c79e887b1e4d276e314823a937b222c031894d1e45222e2f380b700c60184445835107660e842c18f9f2206086415b90dc9117179c05b80630b06222c0af83bf12bb0eb489f488b8bce02dc2c18063129a222c954913a911712747ec487b893a057c7ec4661893a04322f3c87b0cc2179c44580b6929b0ad405b488b875a225c44582b511db0e7c790488b94021274476851290f719841d6887b0bce225c5008e990152029404b8063201e15c4a4f846123a121ee33085e7112e28044de84eb10f6222c1cf8f3e9117179c44b8a01137a13ac43d866100c6009c00b837123a20fb4054809708c2100c7a580611e020e1c2e589f490f70eb4330c5e7112e280405b80630cc221ec4de84eb11163d141dc91509117225c031851d02be3a7a43dc88b016e179c084887a911702dc44585e700c63c8c0af889f00c64c6476a81bb12b923b62fc894c9117198405480a5093e11d4a5446618bce02dc031888b086e198424e88ed13e2276a330c437112e280403189bd09d619844ed88ec8cc3018ca5186609117179c44b8a01016e018c74a89bd09d6222ca518e9f9c463c8a445c8971402222c74cc5f913e93a5605b8063093a27c415a914093e3179c44b8a01016e13dc084889e93b73d148a082b70432276a476c06300c24414476910293b7437c1de90dc88730efc1e0915a816f018c05b8e9708720efc81144398bce02dc0318e970152029404b83c1204a160c44b8a0108c217e430289f513e2527c21c8570816f0eb405b487b80ce227a05bc0b710f6225c48ac6f50a0a1c3243dc0b700c23a342f3887b122a28042e5894d8c0a27d421c89f0922b017c4a6850702c921ee1d48e9d10f63a749a48914816f02dc4ed88972986146c74e49db80be3a1c4a68e8b12c621ec74e4963828212ac44c494d8b0a161c74e83a31d3502de02f8e871d22179c05b8e8b02c23a741d184ab1d36161c4e940b780be06dc0b280b710f7160c48a40b78bce02a4052889710f6274c2b8856b0a260dfc23b89f5094a02dc48ac94d1d3502de392805f1d0e06640308e8d0152025c02a846108b61a44336840308123a7c74c8e6b04d602dca0c45e78152029404b857502b6179c44b891512c63a6c74e846108b60fb49a48e950a2615ac23b84a508060d9c4ed4e959d3a018474680631d2e009c00b850309760e7c2e58e9506ea521c9ae53d58faa49448e39255001204629a4c0a9012e116c1f684610a3a146c2218475094a100c4edce9900c23a340318e97070e272e2e58a071441258e2ba85e700c652fc15a8f22922b15d444b85e7015202940318061099e13c427284d92692272c4ed8a2127aa258c2b7870327122454a5f82031df5531e1cf8f3ca97f0ad42f394bf05723b929aed35d1385525e45987090bf21b6c4548605292d52fe2f3889707520e7c10d94bea98b16542dd54bf80c23c0477a94a31df1281e2fc8605140d52f636686c7099952e60538097051d52b62ca85bea93b14bc9134e258fba1e322f3ce25056a) (q (ReplayFast.packedGroup 6 0x117e213845ea2f319248bc535d836a4f6218cc265063145960609164810b033c0e840418082021289cc3ad227125361d6894ca6a709cca01506388ce418a9a7c1a9281d4d0e29a8524944719049b7486b883e21aa434c41d10d1218e133886283d307a4511465d882e19722bfc1af0afd4bae0d7949ca5b70694a3452ad8c724fd290dc1b12559478e1878622938b14f44e251d183524d4a42dc05910b546263249422a1971c74a244179835e05e285bc2772311419e1f383e508ee0d042524fa586e6127a35fc6bf0a4d3e4621a8f1984f602c278bc43125d53b7621f85789da71d148bd45bd8e1e1c342f085df04fa0b2c21884b926b216f4751c1df04193a0e28587109cdf1b9c3934e1b8f36094a6afc271042503f624580fc8eb31d64000800d2699288e16382109443077c1084a1d8da20ba2503c13325fa05aa500c0cd011527f621a81b50e6615ba4fac1dd28cd274e2ff85f31895272e4e589d30c8218fc6ae49d39396380c3228d64939718dc31d86391abd254e4a98fa520d9270e37586e10dce383a4dec7030e020e524b4c90f1a62193469b490f8ca2193c69548b78e0216542ef48b38c1a17dc6974439a3a20eb421c48a98e06132c17448a38c1e1834693489f9b360d6c6b1432389860c8a44cc3bd0aee1122449c1e103f521ee0d793ae8fdf14ec90d46878b4200d2342c33f2331197619d83ef079918560f391e28aff10b4297856e895b168c1ec862c870f1a14057868684d709c410741d58096021a021c3af07f2010c05d841906720754a3d87d124a21f2c3f8835d09d211120eac3af07f2010c05d84d709ba0d743f78444816f135c26e84e31b1d009648783ad004a017c0308ea5095a3a8a012d4db0049015615985be804b015401281d5016e09aca638387112e14721c3c0f9298509ae02a81d5121e160c89c425d8a6e11a4246405580aa00940ea857f121e02dc054809700c209ac12e813b0c2a19741c390671d923b642e58a21140e0d9c32fc58308b50e1e0138017070e056c1b943878276185407c80a9012e0fb432f941f296a3b642018461070e3b5a32fc13b0c2a197428d94d10b063b6230ac027002e0dd430a8595290e4b6c38585188c2b018430a85cb1dfe432c764461581f6270a12ec1d504ba185432ec50b112d18562bf81d504ba1c2c012890f004e005c1ba94872926141444b425d804a009c00b88b304ba0dd430a94870cbd1856013801704ba0dd4363861484bb0094459826b00aa0754267825d113e525c42b882106fb15042c0426b804a075405b80f902720df42ba865d0a361474459887b088609aa43dc37d016e04e40ea84cf004a1974a4b885710420154449853f0af1197e2fc88a88cbb0df42ba88968c2b16ec256c2b30afd0df605b8139004a07542bf890f004e005c44f837d0e16141428594a729250df605b8139004a227c0138017116609741ba837d0db61b7ca4388a886fb00940ea80b7027222cc12e8519099e243c03180610e12213c8be8553116e1c9c32585e30b8e22a212ec25d004a52aa135c6051145097601281d5099e243c05b80f900c60184013801706e20dcc511850b1132524c45984ad0bc6521c32586f9116e0766393917f0e11056e2ca8a1c80ab0e944874025921e02dc2bf81d529b600940ad83a502c204dc0538027002e07641ba83730a1a143c28183ed04d618541be8f491db23a0c02a80c304b9015606c80a700aa097693c8f1880ab066419e841d00e602a4052805504b90df609b816103b2009c00b83750a1a143c281826b0c2a0dcc1f680d90152029402a94d31d0239bc039841d067a197c0cc8e770186097612e837d0fba25a41e6461580c23bfca698e7284d701844fe807d0152025c0c38ed91dae118420e826b0c2a3b34a0589bc8c2b018c03086a10bc6272a135c25d04d63b343508edc83b305840ec8ed303b2058409b84cf00c601847c883ed06ce274c43d86910d4211442f18a01030e386c70c8ed71dba107419e85cb04d6270c4fa865d0a7a185475ad3e30b01280603089fc93a701844e989fd830e3b224e9c07d030e3b3476b940b04ba10744dec9bd033a068475a8ed100464e3a4dec055030e01f403680d9004649141608ed1271e24020ecc161026e036405480a500c201540ec94d31f223a047378e7307da01cc20e833d0332197c73b80c304ba26f41be84a90fba0f344d4c58312d3147c2b5465f9f220184a698e7302c239bc031887b0d4211442e585e313ea07044b441d982c23b640ec94b91e3107660cc8f49083a01cc0308eff026e036402a80c304ba491415e82c114023cca0adc02529b607542bf8161016e02a404b8027002e076432f837107ca1434281815b1da60224741415b921e274c0ad89a893a7018c030843b087a274c4fe837f13ea3bae33285e29da7061c76c465f804a101c0ea94db0afe058405b80a50046527448041d988063e42012d4db03aa15fc0b080b7121e02a404b81d9004a4d3c2c1845b080a0e7c0c38e7c804b243c0ea94db004a52e42bf8161026e02dc06c806100aa197c775841d073e3be47698f171e5a09740cc80c3216d3bae1cf8f3a8cbf197c2bf49bd8332030c3e9465f85de2802012c06d00e2029c012865f047239d20ecd4db121e0764036941883b3243ca6d940729724d7412e81d50afe0584a5f80c30332) (ReplayFast.packedGroup 6 0x57aeaf58cfb09ae2a42b02c09d0ae145fe384917f0e51580e2798cf4a6cf1b849b35601815a116aaffc6492be116f62ca85bcabfb11fc8ca55fb886a15aaafcc6d92be157de37c8734abeb0a3457e55f388fe541aa9fc81d10e254faaf8c1c32bdf551439155ed88fe1b4aaf5c4d309da2abaaf4c4d909e62a8aaf3c70f0e2a1bd428a481190221fe412e553f8dce54fa8f3c46f23cd57961e585248e270bcc38955e38dca33faaf0c3512841577e14394b2abbb077c2f255db904621c439355d98e2e1c6470955d7885a0f928ecc35323b1575623e9588a7031b849c055d383860cd26a3cd470c9218ec5744d47976218f456f4b3d9a8e192431d8b3c9a8f351c31e8b24aba311a441d55cf824a535aae6c3cb23e9572e00e803306e1572626286d2846b165411a55c799a614fc67555838e32560aae1c5fb2b8556feadf95aaab8b139c27584ef1521570e3088ceeab831b8c36f8bbaab7f13a42768d1cab7b36442788cf6ab772f842728ba8ab7314f429b8dceab6756cc64455b7850e0cb2ad9c4f118c956c65db84eb173d56ae5618a9b09ca2aaaad4c42d0ae14a1603a807b012a028c94254d1804a223aa0cd5ab28325344ad451f58a6e47d2ad5d5b32b6256aaadac5351b0556ce6b78d8f09be33aaad8c4d509d633eaad7c3910bc556b622a840eab5734742698db6ab5335dc26c8cf4ab4f1b7437186df17e5569636a937eab4713d426d84f11519568623a9506ab3f567c27184f719f5567e54884df155d567604e856aab371c6c38c8bd0a9fb53f4208559984de08eaacbc0af0ad5565642f91f3230550de29f9436a49b0d041f24b2d965a18ec31e8637165d377e02c924c96972d2c6ef863d16992d2e31b864316952d9e5b3863d0c6e2daaac9d5930c7618f4598559396d219246b3559189b653fc15f558f8d92125c386558da9621ca2ac5c4750a02127aac4c5e50bc2561e2198390ab0b53a418794b0ab071c5c38d8de2aaa31c6caa85581904655fe3df833487fb10fc04183fc9acb0d3c2dc4b679c22190c5b44b2d965a35943248b66965b19043218b2caafb12bcabdc8011021380e70185ff0c16348a701ce030c0a34ca5add57b0c8618fc5ad557b9c06191c5b35579850e42620c6c54103193dbe0898f6eaaef0c3c39555758ce2178c13886a4aae72f54653830f1bd155c6380956f8b421b4aab6c5410a76373a0a6c067029955ae23b849f27120d04ab4c04f06e5559e2a08cb2aacb1bfc36955638a8e15046ac4d578a82151c6ab556188ee014402684a4aabf0c3c8cb5535850e465aa02cd7f0a72351291cc6592a6a48e4a024d7b8a7615046bd555d8c8e208aaadc46908ce36baaacc35b06ae337aa8ad51507cd54fe393953f0af116b62d68842aaaf19141ad9420aaab08342f2554b8846552aaa9c05106e955462349420aa9f139c684554d8a6e14f46e8554b88a20f9aa86d2892a194e762e085bb06d64e72944d2890d555526a5894e8a51b4a3435554c79042200c3fd86e708ce531aaa3c70105d155163e3927eaa870bcc28a870ca9d71f1ca7555418f821dcc0a654218db250823bac7fd0eea0532a9fc4370c961a8aa9ed51507c954ee024808ca8d70d34a355539a98a178c35388b7245954de0f994c49b6713542738db2aa5318e4a945515815e0274a8a55358b2619642da55338d461a94a98c2712a5f034c147552d81060952a95c4370d5535766ae86470c8a2cb26aecb5b0c923572a94c63d0c762ca2a8ac28f2a29549e1b885beaa4b15142a085471a81548e0248088aa43151c6a4551f83824a62a8ec43707f9546e1879298aa330d3c2d3551783824a1aa8ac423085e1aa2a89c42307c9536e31d94daaa234e9424a550f86b6424aa86c42f0d1d2ed65da830f1b09542e012898eaa130a043544dc18e32164431c8dc0aa0f1bec36955058de617a2a81c1c103762aeaa80c6e7230153fe4b585788e8f044c3a354fd87d6108c20954fb837a3ad2a7cc4f109ea2a4aa7bc5ff0c0234d2a7ac1c129e70c2493b499f804a267aa78c025128553be8fb8304a71f1b849c754ed92c60cd2a75c28506694a1e9438708a9d31ba41878728a9cf0d3c1f546bf8d7e1abc358861f1026149a35fc85f277a47cc35f518fa31e4d7aa72c6f90bd1538e1a783410b7153860f781e10b75537e27384eb1a31537627384eb1a3505fe0d5817ea9ab0344230546da8da0faa9d0c59529a9064e9d08192a9b7164c9de54d98dca194439354d58de6177a664ccc90ca23302a69c64f0cb234b2a07c4e9281d534626d84f119cd51562349454a98f1234257839b0af1530e8da86d2a97f120436951f588d24d7c8fa848ca97347cc40d4a07940e05a295ed2bd066121b64368708a96b164c36254ab8616313aa53c72b12d640ea487c90f1a65528e0e09277a4ee45c2a4bc6512809524e0d180b0a77b1c649de548783823ad2a40c63f0e4551ee31b8e06a8d313942738d26a8cf06f453e5459804a260a9f1c6d727c54d8613d86a4831b07042c09361031951260558176a8470704666541989ca139c2688d04a81f13942688a8ca817136c551540783460742a01c311107a4fd693d8728a7c71c6431c859127794f66708863f1c094e3e26d937e901b14ec406536f8a8e51629a0c1b3268103f602280fc9133030444c520b818252027d4d20b1f51))) (q (ReplayFast.packedGroup 6 0x5a2a167c2cf0da55c0609082e8adff1b2436580f6adfb16641b285b8adf717042dd859906e1554629b95509d4f051409c8ea6adf35be427884f511215be645084f71321262627184f71311270e36e89c28bb317643694027802e009c1b856f78b263312526c30b149950f62cb93cd28795bd60da8324ade759ac0b155c7ab8e14f42a18cd8acef1c042f255b1ab6259da0d1c1a3244d5ab6b568cd09fbb166c7ee55ed8e0657b2408c81128a95bc60ef921caddf0a749d4498fa8b20094273898eaddb19acb6a86a8add708b4128567f8bf631bab32c5fb19fd52eeb3284d509d6319a987d67f26264c3a7ebcfd71d9e52ec74856e984860cb262dc71d0e32316a61fc71b0e3a30fab73c36508f21292b61c6650c5d549e35d9202a61f1a8c987967ea97f1bfca5f543dad52549a862c1a72d1a074a860d109287a4302600cc010d4d430e7d4910b1f7209348614fbd80f65b0a7d5cfab221e3f0c12390cc9f573eac121824d1f793eae7d5824521895b96187830b15b15b8e1858300adc359f4a2e56df884e15c2b6ec53d0b015b6e04a80a1051d575636495d4adb3178cb2f91beadaf09bc11e545d88fa5172ad7d65f2b5d5b1605796c4adab09bc13a862eada709bc11c56d1845a0bfab00c0992c0159feb3f96cf98021a920d5c1ab025d5b3602885b8ad97570c27384eb2d9317ec68b56c7ad1a4bfa987c0d3261d4c4e6009312ad8b027414756c3868200d2b49d693182e13ac612569389ce5a4a1f4c3e90b320d042df5527a74e165cb448fdd803a00cca934eb39d66401c74e813f1fb95b061018d88a067036408c4eb3ad7e3acc0a29032ad7f04e409d8edaad7b1a9422796b0ad770d341f1569b85d20b940d8812eab6356c4278969aad735a94afed68b2bf93a7e74f8f28acab1b3429956478132591a4e1c9c32ca95ade172815905d95ad6092921d27865ace13e820eab5356a429956b185021a3ab57c43107255ab6630830917f95aae185832ead53165c9d3863303c25a22b53c53d11e95a9614e945cad470f5c20556a1845a0952b4fc39f1e895a76aeb8532ad372e645cf84e7175159fe355967f0d4959c6380967d0da556feb3895bead335a14369569786162dc2ad1c64904ad4d062fd8d30a18f4d040b14217842e431aacfd5a32b3d5a56143824ead2713c4608562399260c2c615554dac465532b48c2e92d1f03c4369568d81360264192568b8e0652fab44c6330cd608e2b43cb1709ce2c42b42c29f054200d2b3ec2a32cf94a7e025929ead072c845ab84e5167d5a060d981689803026c04e868e842f085c600567f8852116ab3ec2a5006959ee213845aacf309fc1075675acea2a2c27a8ceaaceb13bc2738a90a2ff1b748bf41d98dba0762b01c6b9091956fe6068311172956aeadf95ab2c06363a10bc223042e3bd2b39c70309020a9436955bdacea59ccade54d793fa15bc2b481b329ad4876381921ca7eb1b44172430386164fd41814b7586160c3c5ba5677ab762f02ad9d5b318ea324c2728cb2ab6756cc27584e718d559d669e8da509ca37f2b39c4eb09ce347aaf4cc3d22da2f52893d137224e0cac853549186160bfa538c30914e1503ea0795e898034394a488f128eb301743ac4b8798020c445c35671861e0c2c5c1566f8f5221ca075c0e901d61b4ab25c6dd2c9559b60d48570acd7069c192542fa85e43941108f12acd322cc69685fb1a71476e185911e98bf080c8ed4bfb97f60c2462f565b840637d29c2c43d270950be10f8d7984523bd2559c6d509aa50ba53cca792cb613b42698ab294f335e455684e119ed29de53b966909da134c53c4a77990a31942708a76acd329cc26b8c66acb7341c26b8a9cacb3596cb2c84ed09ae3412b33cda115aa135c6e243d3881e4d541e98792954713ac27b8aa29ae735cc58984f7148535ce26f84e3147d34066b984eb09aa34026b9ccf109be35cab32cc6509be3212b31d17d29d1598623485372849597e37f85e0acbb4df40b2565b9aee2aac2708cf4acb32a6c2698ab0acaf4c74266518398ce2e140898a72904f209c8c156558dca36fab29c33f072959462c885b4a18f3b94859821d218d593e187832cac9b11a42338c96ac8b0d6cb22526f8dce49bc393564b8dce1ba45e55649a95e1ca2b23c09d0ae559161ab8ce2ac870d6c1ab8cd688a7114c22580b09027204c8c14d7189b635c29c7c6d5271d565638c85392b29590637f86d30d0f167c343563faae200d2b1ec361094958ee23a84a52c7301441b99637806607ea937d26f096158d63618522aa7f1fdca9f486d8dba21b2b19c11320614d9e26d9366ac630144971562f878a1482b16c79b0f7d58ae323863916d158a633686a526121a8a557c4ef09aa2aba413c827255955ee237957aac4f0d6cb13557baaf6148ab13c35719b14dce9b983faac4b109c2b55549861e193caa4554daa9a3642b09d6130ad5588e29e85351b09588628093b6932f265c901561f8de65876179870eac371bdc9155619887e3ad25aec35108212d6e5ad86370c7a18e45ae49f78dce193c4fb857aac2f164430e56158a7a14d46745613886a47eaabdd57b09615846216856aac1f10bca3583eaac1b204c2da52b980c64ae2b05c033090d54a628092d29abb54a46ae4827a3e6209ab04d32d0731581e13f87e0abd357a467384dd1515) (q (ReplayFast.packedGroup 6 0x2286a8588a12e3e2b043078a908b7b16f48fd577f86ce127ab81d70300695c4e21a9712aabb1be433b85e09813080caae4b07960e33041168c08aefb11dc599577b8e0604942665779a61247eabbbd41f09fe5dd6027849ea3db424c23391ecaedf0c4414d82fea3ff11bc8ff57698c9e1872b61c59d2d853e1ebb797691f0d5dce228840aaee319949a8576f830e3e1a7c1c18703023e0abb6d1330b9643ba9fac6c927e9331e6638c0906222e3abb5c4350d1149b613d823aa2b31bb41019440872f10941cb5107a2da0c249365101a95e5142832c6d90a8a208a7cecf9d2202171c8834f9d8b9617248ac4f8b9f1606140c08f9c9f173e2c0c390649fdb3fb47b24fe39fc63d6297ac68b25ea1a327f8cf6b1fe2060c8034feda002060c7f64fe39fc6060c7fa4f879f3206047c35769830a4182bb3d7670bf6181c3068dfeaecf5d9c70385f71c015d9e2f886031c195d963048e06aec726744cc85f3134140260c39008a87350e40585761807601a2443c887029604fc8274f119e220ea4786575f8426083c1699222aebb038408c575ba82a08e2bacc42d0a5e51c2babc42d28e15d56a0a91e4aea755ac2995751895613e2ba7c33d083a0e12ba6c03700d15d2e321863f16315d2637186e117355d1e0788134a49b108c92657458106292aba0c01b2e815d0e14d83009fab06bc0bb4ea7836604ca747cfd51d4e3a3aba0c03106e5079e0f38277041906ae07681aa9bd737ac6c984e71c0152c621583470731525ea4b828d29612b165628cb5037a2a1a562c1c103762b12982c3a326094f9e1a095d696670f6c2994b2f81ca04c2594c27f04252bfe092816895bf1d147cf4a418cda177a3ecc417088d0f0e2a0943482b7056cba0437ba95e53a20adc15b28765d120adc15b165e183c587415bae8a0dec379815a86f75d141bd815b9662181c0ad8b2886f75d14ba1837b16521824587437ba5a6133c17a8a4115fe2b7c2ca94c5220a07e41a88b0f00ce4f9c35286ab0c9619b4338843716663a8c374830f0e521794439837b0fb20f0a9f3d6c5245a179419f93e707215d1659585fd161d5d0eba1961b16615d0e2fd8b2b0e0248acba0cb310c222c3ab9fc5952d725312b9ec59f071a1792b78c2ef053a5bc4b5a573b8dba1c5cad257398d9a14cc1a795d68eeb1dd424a57378aba5cd621683e2ae6716742f057318a76208a9b4c29b0a824da4184877d231a0c02b97c0511f795ad617796b4a3ef207443885790d2a1c9a291d1f70a4553eea6084cf2869503638e94faa4af1354a0693988e871ba43a1862284670cf420e805d00e606743b1875b0fc6495c1e6817104655cb69118210ae57107419e838283df08f411c81ef0c595ca619c839d09160d727eac145027e3f52b93c5970c5d5c9633386a4ae47199c3175721a1f20b0489b5617ac2e0bb2b8dd4af2d5511ce06c8473096159461e2862cac2f0c1c4364edd8a7e3b72941c1712505557614d82c2aa97119c257551180c2017c36786c705d1510614d83090585503642893f78fee424a9eac6cf05d94dfea6685bea69b552c9aa52dba82a08ea922c5db2cf1482e20c920a8633067c18c4bed82722fb28fcc6392ca145de31c96169af715146bd404181720102511c53f144530fe38b8c3e98b71c5c62d517581ca4b6a82bc6f722ed3d3e01993f69e971c64a204d4780b2491218ac19b06292fd602c93d48b7b1bcc2de4bed833240ca5e8c3b3007a01a25e4c13f24160e9c8e3884d0022000c9a64bbd80de50325d8c6d72ab925ae2bc896b24052ba636c9510878f0f1c9bf8bf6878f2e448ba81bb078e142c5de854d17a2133c6a391749217013c8eb810c878f0f1c574858a9213178c2f089078b3e0e423ddc1bb2e290f1e1e38bb108a21eea1e3c7bb174a0f1c33685fd17d91eee5fa860f17490f1e1e38ba515d245d42a98bc909c21eecb908bf68f77154c09b86f10ab2160c099871107cf0ad475943c7ae3645d409b85530ab204cc2c18bc90aae2ba45d284e1078e170c5e48ba5072e0dfc8578f45027e415a1e3c58322ea04dc2a9855902660fb42ab854d07ce2f44486890923f64c245e487251216241c5d2845d0166019c8fc8f4f1e363d2c0888261078e1d8c3dd8662ae2f1be43418734a6ff5c8cb8b5175a6fe2fd48ba8bf70c162e929bfd1752e462fda8bad37f22e95c761469196a2eb296c8ba8bf72e3a5c8e5d29721921a24242fc8bed2e3f58a43d5571d94b645d4b8dcbf72e2f18345fa51d98a8647628bac6f122e9566e0278370aa8b1bc4288890296ff03449344ae99722154c5e4854d17a211bc5748bf5036e14ec14683350f7e203c291817116fd4dfe17a8a5a9a8f5c545bf4ae995d216146a3870d17ed351e2c3855715d224344848d470e6a4d4c3544d478aa62f2437086d50a9a2f44acd85870aae156448689090cea4e349ad81c914b614ec271937f07a6351a574cb910db61bec3788bf715d22f240db97172a8a2162b8bd7170e115c6628684a0ae2f137c5d2538d8ce64e32b8ac53b08d203ec24791fd0fdd5c4e13a93feae2307042a0857aa51b4a3435154df9a021524a6f8cf109e2362ab87d70f1c2219046b3570f8c6e18ec6b4570d815602b4345570b8c5e42dc2f4570980ea01ec208570780ee01ec299569f929a5a7c79f570582525abc2665703acfa) (ReplayFast.packedGroup 6 0x1aebf1806a81035f5c0408e71048639da040c245048e3b8a035c2952f7e01ec03a806b00f201dc0af887d122e28b44bd8151127a39d41848ebb1e1239ec7988f151d5608bc11682310172107419e819d01c208cc040923c82bf0a54050802b02be103410a896d123e39d42e588eb1ded057e14a80a10056057c3bc86f10c321654aaa461982a253048fd97bf0146028401582150d121aacbdf890d0b0610dc26791d1143624d430c81c11255186603d80791dae1864765490d8e32385c70e8e210582243250dc92b1202070470c49018a82521a3bcc2952f7e028c050840d0d1e1de435289008ef3028414a97bf01461a3c01582150ef25f3a480c0a101461a3c50f8a29120a286c327830f1e6d1036050890082bf0a54050815f1cea240414a97bf081a1de450d4e7580f201dc78697e11d7d1de62e587789203165437985e51d4653120afd7bf0146028404f8021012a01d403b86f12982523c8fd9439290a1a2435585831cea1b3425985b9092e14540b0815f120139d6a6091fb01460284bdf86f10042027c04a9439290a1a24355858300f601dc74485091ce93a26a6091fb01460284bdf86f10042027c04a9439290a1a24355858300f601d4014801900ee4c7c299856b0a020434480cfe5058a240417d8e889ceb14ccb094a0b80ea01e486149d7845a238a41bc2f50e29198e03d80770d9214ca194d7d313990a563318329052a20dc3bd97d491d701e403b8ef105f63ada41bca250ef70bc4a47466386520a54331961b1449198e14a97d10b9617c4050809f0056285c497832512ce0c2c1078ef686530a54be886630ef2172c3bd88371436028404f8329081920de03d80790c611dee51489050dd2028404f807500ee192c194896d12660c3cb248e7b03063aea3bcc0a10056085404f807900ee3bc475b83291dee0bec48f88eb061e2502331c0a10056085403d80790e4a1de43bd8ef11dfa39d4781841d067a171c13386631416286c41b931524a2287c30083848ef31de43bdc5cb2f991de6be680a1005608543bc81511d491de6050802b042a01ec77e833d083a01d473980771d6e01e4778805d0146027c03580e1033a1ccc77b826505f6275c25484ab1e023abc2b5851f02e61dec3bc87e301260f4405c80bb0c263bcc9a58efe9d5f16140c18ec893af01e477880771d6e3bdc17d802d0032248c2f783a9073e284c4eb8f011df214041ba48ff80f601e4319440d82a202840158215014601e4309868f081a23fc73a85cb120a28a418889329ceb3bc430d8f0291ff3c2430d8f36881b0284015821500f63cc47578efd1f3a0b0448242959cea0a54206807b00ee14cc36486cd0bca5f7c38788fe9ceb39d414a97d10146027c01680190ade15ccbf486ff1e163af42c183752272268275eca131d823af2785c47509fe133273ac40d052a028c04f802d003239d426284bd20e615bcbf48a131d823e9475e4ec19fee5f6275ec9cd14265f44016801906ee26d41ad89a107523cfa73ac0a3013e01ec0148077026a15cc16e96552ced39b624e8374881b0a54be888ff2fce028c04f807b00ee5fa40b797eb1cda4b0403c807b1e1e01d473a86f3005a006438683750b0610347854e6dafd205bc379807b00ea00b400c807705f639b47608f2b0e1a0dd42c18ebd081b103489c9240afd75fa4051809f00f601dc960816f0de600b400c870d06ea160c89c8922afd3028c04f856f122a15cabf3c07b1e6201d473d86f3005a006479591df0e1a0dd42c191391e5a1034920c3f513013cae03d80a3013e01dc9604f258de648aa47fca130c12268214acf250f56028404a8f2b291e0bc414a9241141e259c47f892f051a0c2478a52418c0618244ce4f2bafb2284a792d7832482523c516807b00f23c1c79287330c363caa920d24105e25f8abf2c8df145608b449c57e38142027c18f524194264904bedc66d2fb3180c5195241814200ac92085e2afaf39d4770824d1e095e0e37c859d2f055f46be897d700ee3afc03c8f0d2fc61be4bec87332fb55f8e03b8ebf00f23c3449e97dd2fc30bec79757dbafb63cbabefc0a1013e0b2c19457dd8142027c19257db85f624f2becc0791e1a01ec7a08f470bbe186c2ce8a2cafaf1bcc38782f1014200ac1068efb0032086c0fd8ee8afa35f34bea85f12fa20284015820f1df6080c17888feafab17c450957d382de27aabe8d48f0e1e028c050802b288a1bdc34782152f9f3d1c2e48efaaf9b282c3048998af9714a4994840eaf930d9ca6693b2aadf1be4ab757c78a82151461257c58062120cbe1cfd50a655f062a08c88af7f01e403d92f6ac930c2cb2496aaaf7b150441152e1885e4b82bddc52f23615ee695585e0a56b4ad4b9557b788124d5abdac1a120655ece0608bd0a3df163c8f757b186162182bd5c4572f555ebe68a946919d95eb6b8986a2af5707242c55729808a5ca2bd4c70105d95e9e374871706223fa2bd2c59d0c5d5e8e333979eaf4316e42dd82a900a207dc3699293090a00d2bcfc6a32ef21a92bcecb291abe1a92bcdc59d2f3319dc317579781ce4baabcac1b50ad55e4e18497918e3a465abc7c4b9237d5e3618e812eaf170d3429583eaaf1311dc250978790f614cabc2c6d30bd20b5e91182d6af0719dc2ef52e5803a4b9216bc27d05ae0832bc0c04701192b0613e82cb0fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x237c2a1892785360c2447a48ddaf7e056c03a807905de24d44d997e511be020c7db48bd845a4422305c8dd135a150c70b871d1d5e22f401086d51c3a208c40e860b124e139c2a1807b00ee14cc2328579284210fc1ad8a0e8c173abc45e80210daa153451a86dd061646022f9c5f31d82182c94245f38be60082305c07700f601e429986cd0c66182a2f9c5f31dad249e49380208c1701dc03d85330d9a1b2495f80210e0a028c050802d0a9a0e4434585df2ec617e43058a1e937714fcb0c49b19362135427389d4936326ec26d89be925f1c6475a492793fe17fc4f945f380ee01ec299847d08ca05bc010870500ea00b47fb8f2b081e4664a0c891f0be617e44c28e191321247e36686c9148117ce4e38e1913f10ca623384d5091d056e493832902b6008448f8e7b125e279c2f994c513c5247e19497bf02b639c448f49279ce2249c19497bf02b6247e010860d123d25b611689418516441a49ac60d004124be194815b056e28ca493c3292f7e056c010802900320434765860d11be5f9477e89b286530ca40ad89410041247ebf28fe491bb00844e485ff1381229e010807b00f24c54b618631142e192c36e88dd0e51056e738815b1cf6008448f892f124e24d430388a72f7e22b41168880926b249c0108e7102de06ec49a8611130924d673d816f0e0a028404f807500ee13bc07d89531fbe0bec16283250a9a157428b49279ce239ec0b780a1012a249c44480fb03763a2c114828f1ff124be738815b1cf63f9248fcfe511af247c46b97bf12e208b446248d7923e01e449a88d72d8608b44b8415b9d6e056c49988d71d760ca44ef892f12ce283246bc0210c0e235a4b3c22d1df924d601089670bda25b2499c0792d863aba46ec02111ba17b4497830b12cd2376499830b12d9056ebdf8eb71ce23be4738807b00ee24d40ad88dd110223041e5817120d206ec46249359ce201ec03a8f051362020c7838889126a0f2c7d081bb123d3c1e738807500ee05c41168f7f115a06ec4b849b1924a08b44d84f0580f201dc77e8925112a05c482f81bb12953bf603d807500f201dc0418fbb1f0a0f2c0b889349df301d403c889d134e234404182331f2e06ec4ad4eb780423adc76bc61113193ade0108ff71dae5be4738870500ee3be44488923037a05c4836851d1d963ada77cc6110041254e4a98ff09daf00843088990934b15142a38541134a3fdc4df4a298a7214d44c08ff7132127ee010807913f65efcb6189f30bda27e250bc021145217b450b48bda60e22f2765c3672e112676308899c935b00844d985ff13593b060108ebd8c1a279a46dc0210c0e17ec46b94c511b53aee010860713593ade010860713253abe96780209d133e6c8c4815a9ce3027c04a81ca9c3b00844b385ff12e9385e010892f0bfe24e251ac021146a17fc50b4a33af7e02540508293004201e430697e51e0e08a488449418c1a283a194c607004300841948e17128228cc4f58e1d1ce139ee0b7802900320432738c8b5140a05bc4e684e9013e0254014801912f6074c0e1810d1c4303ec8034e1d82de12e428b4a338a3e385c19480a3013e28cc5168e710add28ce70b8941116a0ca450281bd013e02540e6807900ee387482f89d793ae24f24a0c9410042028c016839113cb140c08493b6928327944a04a13879618ecb06852093cb385c7108e71145a27341948021142628cc33689e4946739d45198a050146025403d802d00f226841c8846109ca110425c911d22be186c8ae4e758df216542f0809f012a1eac88294c51e2e490c99e81d102d1284e70b8e211ce228b41948a050042284c73a8e7b1426273403d802d003201e425c89a106ea13941ab91572232186c8a94e7b814600b41c84e759c42385cbed4e719c2e5efc7c48a13146617ac5128677121938861948f2a9c3b05c449e4e198a7a01ec03a840f2e1210dc1a892069c2f00840168029003200aca3c86f30e1a028c01692e900413706110822920150ca601080a3005a0ca448a8390865300844a089e511c625ec7fb89b5065201e4b618a2d0c7624f41168dc113d60f2c517893d12f6028404f807b00f228e4192830b222937060b7854d0a92273451c89dd0db20c2ca8043298a8614e41944a2f814600b42a9839094371b5c6e049e59466183c4d04941804200b400c802b005251e2486c07b00f251d2482c6cb0d9e177a47fc64327dd23ae04184008d1346348b6440da13e04fc826406b875a388a010c06b081a586c0104663a6ee3f82117cf9320b606147f940218d12008404f80a3012a0284a1c82210cc6530417a887d00520064086822e90fb028c04f816f0a1614042b5422f813e02540e5807500ee08ba331c229004201ec01580772fd2198c43e91730a6521f64828a29296625b2331d7e900f601dc2e185fd0bee14ccbf486630146028404f86cd08fa23fc2b8868f0e1a26743bcc5830d451a2604f80a3291e1c3c37a86630ae518661108229044e42c2206c93d081a28b403582270452028404a807900ee0a3c471822d217e442483882b7202111c62a0871d03825602206c0792f7e284c2f88603144a5b0c5194295928208b45174233925208b44f242318b963d1a117d07d1fc606040afc1851f2901ae14a806b2db65efc03c961b145a24f4471822d1e0a0a1c4bd406badb601aa05cc4711fd9) (q (ReplayFast.packedGroup 6 0x15ea2f9c5f30e4e1b94374922b174521f66778ceb15161b9439385f390ea20849104491ac4e3452010c705004202a4280813923ba157c35586f50e1e12f425985090d46199433482852512009c11980b12ebe12442f94867838653b42bd45f38dea0a9c6d692be8923571c325857f2d1a12442f9886718ee319457e8c63170a2ffc36c86492f4d219e4338d1f19ee2c8c6728c210db219242384867ab8e1c5ca598b9f17322b745cb86d92bfd17ce54e8a7329662942248d3d50da60a8cb4441398d4619a494486ab004e08cc43e8139035e237c05880cb092215fc2b8856f081e23da248c139035e21f4351866904662454465857282731a8c355887d06a2133c05486650c9608cc46b8867122a142c4658139152a2a2c54e8a8d151e1bac46a4139899e08cc09c8cf71a2634c4683846904ba1bac3fa87ff0962044cb0d8baa82730a1426789130be61c9c43888770fee1f1c12e8cf918d2119c19a926f02721242489ccef19ce1bac39388770f8e319493e8c1090cf235c35186ab06a2133c05486650c960a1411988670ad21404489893112521c9c43a8925104233acb0a857b03863192498c5f31253347c67b8d132a9a09743fb881d0af61ff60e18c768be71b946778d0d04ba1ff463785f31835249643a882110e21fdc12e8d092c2a15ec0e18c6892272a545458a9d151e1b9446ac72712620972433c6a30cd24a24355823310ce235491d88de91ef0dbc37a85972f421c3a46bc6a30466179c28788d50a2219a494488670d55085668b8cff1a6233bc29e84672a7e1232054c0270d4619a494486ab0cca239c10a843911ee21f49ff83ad074a3b6446b81af1d8602a424e81811d3502a6351866511ce08541d283ad087202a43858f2681531a8c33288e7042a08cc46b81b512260eb41d28f330d564a2447b80a91dfe172c160922b17e62e3c47ec30b16f9235e351866511ce08541d283ad0d5610e447b887d0cd24a2401382330c26237c05880a901963bfc2e588fd09521bd448a870f11ae15bc028851f26f250441b783db1e9123f694486a30cd21994473843911ee21f401380b1046623f2489c9130d4619944738215075a0e9475849138d461994473843911ee21f43349289004e08cc0d984bd016223f6b2388cb0ae123de351866511ce44e410a48e7a6ea4dc4264870c91bf142c280857091af235c46ec2b326f1235e1b783750682103a43ec019005a5efc43e8374912f4c8435545e78a2214242b44215804e1a8c33492890d56056c9ff8665046610e410a8f431daa0ec479c88970bce245499085728bcf03142b78569035e140475f80a91df6179c20b8f4128e6060c73f4897912e232e35186ab004e142c2a791b90196232c46ac3db1b02223a465c40f06de26bc9bc489784661aac35192890cd2009c9ff8ed5112e14bc0d791b90ae2032c37a8501081e1c3c1b785972f41225e75f886707b63604447849d03023a5a447d3cd06dd219e91d92c08bcf15bc2b489fd036606bc2548f2f1d5a219c75f4215804e1a8c33492890d56056c9ff83bf215a388c11982150bce140424e8571204606bc0c090808bcf1a8c94486ab0cca02a4881888f0bce01441ba8033068a0d04b44488f84661aac9bc86a326425aa4a1e83db24cd085635192890d560efc71186650a16088488180a9a8364de40548215003a00cc1ba40a98dee1c3c10781e9003a4be2013c0250466268c01386ab050a223c87480a8911f009c35582331346223c142870b128652cc91588f2911f0a1438686f7015323cca598942804f225c48a80a9014a08cc2b985870b061c540128987004e282417a898300be223c7ec84d71d65009e44b85830e1a1c543648451004e0a5615a84a0846753047c486672f461a8c2c1889682b7056c01086111245056e010815b0c22251a0adc8d5004208cc14a88cb2f7e056c36a8611050e28a446b899a91b70c2cbc848d78e3618f439187a32dd654dc4cc48d58042184446348c1918a2302468c63b2b29232e2fd8020918b165433686f9145e177a460c5950cda1be473a85de8c1711d4ab242958042181c14a45f38f8e49f214ac0210c22264a119c935133a00820adc15b02de3b5c010415b812a028414785f31d12182c8658021134a2314119815b11a223042a697b111cd08ce4ad8951129615342a4897f12ae1b74559415b8c1623144d285f31d12432c01086d50142027c411884b10e21f9c119815b0a9a0c9446a808311960a5443082bf0616192ca23951d0d4d232e03a80791f723ed419588ca91ab2494bd889b6919701d403c8f9723a21aaa0adc5f3134e020c0ad48a785de4eb2119d7bf114d056e494860b2196269401086d510961e7c42f918d02b601d403c8913046645b412a88f703e62352462c8c503e6182c4d285f31d12432c01086d510be46340ad807500f2236c465896113f624ac116916d11fa235617790c0919717cc30589a51d12008446281f311b601d403c88cb0382252c46b8083044a3ed2465d0cb126523162f9860b134a432c74480210daa208c40e88dd1196231446a84e7038254ac2c048dd8be6182c4d290cb1d12008436a884b0f3e237c46e8933aa561b549024913af7e24ca46fc9ab13f624ac04196a091bb07044a588d72a59182e2f980211d7a008436a860b2f7e237430689c9136625d449c89131456) (ReplayFast.packedGroup 6 0x1dc48e38f630fae1d445148069090a001c42383851ed210749ef4c9d9cd632561148f5c84cf39ac05e8267035e3d4a62bc0ab0bb6504a133c2671cd632547b28421193a315a64ace6b192a32760ef8c04992b03841338e6b18ae106c20f8f691ece30141a38195015a02ac052815b1cd63a8c15e92351ec601448ce8fbd2cfa1754b45839098af0384037819501561d72133ce6b04ce09847ad8f5d27f23012628c2bd041930e67b480d304463d7261ac1b1026930161138f5697e7097c1368f5d1eda034c21492aa97d704dc25581171ed606640b08f549787018416d86d3252603c48b78486975b105c19d83888017068402c82c100164954930878f001e016a005c009001652da0eec25904e209cc7ac8f6103ba0b0402d876d28dd196e7b68421083e3d947b384b91ed65e9425c91d3276e15242ae92d32b7a196ca6f8d351bf213946cf4b7b81ae05da5bcc2271cd52c36077968e95f7034c7b484170832106c7b38f651eda0d1c265958695e306d439986290a6615ca577cf5f24863d5a56dc19b04be1f6a559c1771ea529c6038826524a929560aa8f5e949b05647af4a4184423d6251ac2d1146708747ac4a2fa65a4662515cf5f05a23d62514d29327a1287e7af82d11ea1285e0d9812e818f031c34e8448941f18a430a4a0d85a23d7a4ffc42d2f1527f609182e693f70b2c7af49f9843a39aa4f9c4032499279e9478f5a93c7088c7ab49df81624e3421386a893ab275479f83a722a927561cd83a11e99255e38c8956938f56acb3a95c509ee13c455249c19f0e3f9a4dbc32b212d26cea558cbc935b331c62b830917e526ae5f58cbf061231424d3c9a7171a0c4460349a7861e0c2c5bd48fd998e0c3c47e44bf897e12d4369499d933a2b6c578831116192676b728aef06122bea4ccc8f714e22a1a47bc8f714bd264e853897f9d9e050c8184975ab7e5ab24b0cb8b062230124adc1430292052c7e9424392b6091c1218f7692b73dc4122903892af1c6c38e8c3892974fc481049439286409c1fa8f6892870fe41f78f66823b04fc08e4399886649142ed80330731227e44f8e0081b303646a3437780a20dda420c0b510811f661f787d892734a5403449358a823aa2499c6652e6524c63e98bf500220e0a494c9290442086c7724929a166089c77a4925924a39dc10f8e72924b08841148fae91ef293452748e7a11a529241bc21b04423bba334c669210a08847634669844e086c764461986160c3c5bc42958dca592209ccf2b0161009e01081390e1a160c3878295004e54c4352866b0cca5d7cbce84b305e614522f9c271051d009e01081390e1a160c2138027046617cc35080d32cf64c842b792af07b618c229fc53f293117ce09c870f0b630acc1d4453f9b82087c74643a98be6186429f85f30c323b8a10ac20f05d904e614a8021084e009c11986c70de61bdc37a9445042a124447384510b0e160c9b28715036606d40d7854f0b6218cc1f1801f279e0ad40b280b912a629e41d481388b63008411982150d8e124422b828f00421b1c2488233042a114449286f70de645aca22802726ca06bc0da81b30b06161c47386f5052a1a943148669106e23dc0f9937906de254c05c82c50b6224a47e88fe309560b0452a49299f16122c1ce8a8a8b630dbc49480fb1f160e742d88cec92533f447f1814109560b048018f551ffe0fd45d648f7a88a00840138233042a1b1c2489365035e19a42c38451124a1bdc379916b0b061c5415988f6924b4f3c00e823891ef08bc47b821f04523b7a47bd0091f4d20de0108233042a160c41b48df861e5a5a422cbc3185a0c2464a47fd986a2f341848c9c8cd3008411982150b060ad438a4295804208cc14a84270e1a477c28088df0ad258040d7977c852b008411982150a161b2414a87148be70894113821b1de514fe10f8ede89235b5433586a4842b1bd43648427237615c4b0081af1665008601382330d561a8c944866900421c3437a944527fe162c91d85708273254c162813906222e6c5cc84d714a104e65318c1309ae3042054c7170e3a3082010c0a90d46199432584cf02724c5c01089150a16144410a87170be61c9c438853f2c361c9c438871709222a545458a9314a21b64233858f108a0a6c531453f99ce33f429f8bb1162514fe2a1853719aa477467c44918e4e21c42488cef0be233b2248c71708ce49bc0898ba109222ec456e44918a8614dc5cb91dd173908561198cf71a0e2a74b0d90631755008609c9317099e02a435186650c9608cc010856923ba085428782330922347c54e8ce51a5214fc32286d718421c743fe9434892317cc393887110ea208424888d78a82151c66c45f38dce578a248c717092217cc9108a928be71c5c492449199b2345432286d71045085626782332b8e17cc10a86e50e4e21c43fb88d719d633ec248909291af1b9439388710fee235c47b49258dae2ec441189138c8a2c3a47bcc6718c631b4a878c6491af1b9439388d590ea232e4109710842b33bc10a8cdd06b6348243ec6f72c3917ce69885f11a51008626780a90dea142428080210d5608cc2f98d1f2a9a2a74142886718ed17ce35186650c9621f42f98a911a2e342437284690a6e1c9c43887f701f6123a2f9c6a30cca192cb0a85f3152a2a3c37284690e4e21c443a87f7101e2084247883b0302))) (q (ReplayFast.packedGroup 6 0x3d540b984a9095615ac2c28f6a82e739ac0b985c315de3d4402c811104e23d7465f826304ee3d6c038827d1ec2068492a9251000a3d941d68206862f044413b8f5b04fe3db4038826304e23d7465f8aef1ea2016413e8f6103421d8c3f182670fb61e243b087b924aa492405780d7032a0cac18b884d1cd505ce08882771eb609fc7b6807104c609c47ae8cbf15de3d4402c827d1ec206843b187e304ce1f6c3c487610f7202bc06b802f032a05cc7aa832b1d2e0c5e0d084a90ad615cc2ba8725038a044c18b426781263d4c0028f650a3e14bc4348f6682e7044413b8f5b00e2098c1388f5d197e2bbc7a8805904fa3d840d087630fc609fc7b680af01263d4c0028f6502e612a42558f6b0b0a1d648d88f670a3e21a20b9c11104e23d7465f8aef1ea209f47b081a104ee3d6c038826301ae00bc74b41118222196c0028f6515de3d4406b802f1cd60e9c73d85c3040e1f548e3820d057a405c13341118cb6024c7a980051eca2bbc7a88263005e12a42558f6b06320444735813f1eaa16143ac8f6702e6459218cce6b15de3d44254865b04d6098c06b802f0e7e1d740d08f61005e0c623b6c4350e664d3a3acc42d2f751cfe0028f65074e024c7a98031032a01cc0008f6700d210b429783e30ea615ac1f687f30aea111232dc26b01263d4c0028f6515de3d4413180d7004600a401781951ed21dac2138f55033239ac09f865b095212ac7b585830ad614bc7b380730eb9196e0498f53000a3d945778f5104c6035c3e9875900e60e847b38f630a5e466a0b9c5c3041d046e017807100e6276c7ad40938cb605cc7b680931eb22bbc7a8819d00de00147b2826301ae008c014819504ea2de439f80b1019e034c7358f551ed204fc20c8d47057a046a39fc173086a3db232dcf5d012607764fc8f5882e7024c7ac8aef1ea2196c0b98f5d197e1cfc73582c10eda3d820b9c65b015e00147b280931eb2173c5778f51033a035c0ca826f04e63d6c7b081dd05f60b0425484ab10c61cfc7b5878d1b5a1ddc7b489a902e5196e1358aef1ea2024c7ac873f05823d8432d88548e7f00147b2842115de3d440ce826300de01643b187d70ec21cfc0498f590b9e035c6a389fb80b6004c1c280671cd5196e0028f650842024c7ac85cf15de3d440ce806f00b2098c0118029032a0af413587610ec61cfc3eb89f900b63d740099297062b0e141d28f6884d7008c0148195016636b405884271ed1024e0178093062a32fc1358f5c862b024c32d802f13f609dc13e82711eb63d847ae8e8d062927ee0498e7a8cb700147b280230052065421084191eda3da413f92971939024e017809304fa0c664fd820c862b00147b28aef1ea201bc0ce80d704c649842558f6b1a8e04dc02c82fb062a4b0c7aa40939ec205b40028f6515de008c01481950cb609fc0498415083239d4058409395de00140b6865b04fe2de42e985c31ea206740378f6500b2098c018801b004600a401781950ec21d8c04987b90fae471c628946f095210d40588e75074a0e1419e8f6706321c942b984852ce2083218cc319141e3d6a32dd6ff120a177c36680f6800b2bbc7a880050cb63d641608f611cd60af40ca876d063d21560ca831e8edb09cc86e465b9cd6001415e802f24ea325208dc2c125be3d8208bcaef1ea2008c01481952612034c7b092ab05823d62002c4311cd632540028f6900620e4c1c880230052065408b80d31ce24abc32d400580620e4c2e1839115de098c6d684b91ed639ac114811b27da0ef47ae876f238e1db439f87511eb201a4002805a8edb00bc0ca811704e23a6a08dcaef1ea2035c25484b927da046a08bcaef1ea2035c018811704e209cc1378f591ec23d6c1c883930952170c80b876d13e9045e5778f5104c6035c0118029032a02c442a80b3019e3da47358f55027e066408b8d47238e00043a88e769d3700247b685db041d31460178c509d2f4984746c2bd04212bbe5778e891eba09c473f4e89845239aa577caef1cff37047ac4b79804600a40ca80b31b5a02c42148f6895df28345bc45dd8baa1774369426384b200bc1318aef041939d67b480d319392bbe73a8f6d15de098c0ca82a51cfe174c33b86790bb25a2c24285729cff098c12c8e7b805e083a73ac26304b200bc106826d1ec227ec1314b79805e0832577c26304b200bc11d8f5b04ca3d84397cb7915dd17662e985d884c73d641348f6104c63d6c01791e48c4f1cbc31386d293cf1c0410485e08013106c210841f1ed23d947b3807b10a9000e0d080591b5a04fc0018e7b0e961d3c3e78767023a045c2548009002239d47b683991eca10644238a710b86279a73dcdad1cef0efc0344003834201646d68001000e000c01d81171eae1dc4924941b0fae170c4238f650bb63db473ac41b04da4952738c27524d1388e4fc8f5c9c3b02f40a5806897eb2fd41c14e198e7e27d270bc7f3088937061108e6a9b5b03047354cc787364c0a0cace6b032a29024edc9db1ecd32fe05f8e6a84cf27ec7b041959cd606547a880ab1ebe30141688ea2832b39ac1338e6b0156089c1148f571ebe3d7475182d11ea206548f88f5498af0d242524267827e06a47aa41959cd602f40ca80ab014a027c1338f6d193a089c7ab8f5f03be3a8ca0d8c5705a60b1c15e85c30ba63d9436983ad035e3d4c9eb925d246a) (q (ReplayFast.packedGroup 6 0x21543c686e10dbe1aec36d85530e6a273c6d489d1060e30bc64b86071b4e5c7c3bb828d065a1efc3d782ff04565c9c3dc8daa91ef167c1c685de910f01340b34869853a0bbc90e478d8f1a2152431c2c704125a2c51448558dba27bc36f8ddd0dc62f5c3708db113da181c6ec8847853a5cfa3e9c413081e0d041f5478f8a8a1e3a3dcc22d16811e3637086df0c1a1ddc336878c8f1f03ec9cd478d9b96154c6d44777968a37323b6cb6b16ae10fc59840b7816e1db427784f51add1dbe03d842d27f91db605b8db7016e13a46bb47618ec22b0c55584d115611dae0d796108ec31d845578aa48ec3139ca05475da39a15c23adc6c90da20b9a3acc9d507663d120c9ce271c52064a39fc5390c760f2c9b991fe8e73155cbd580b08077018401d472f910e264a32dc4752efd18ae28193b68b9f192cb9345c3845a5dba2bfc30f2b6d0c6626a8314862f146c250431588ce0d6c2a1848c85a706d42b8427787b618ca135c087013603348ee823a840f15142a08d8e83bb56e4ada8d8e832b102c175841082e71c6c096c6d92cc1046e36786c705c9045614094008223039c91340d5818605ca032c8f713320c3c1888a608027012c7de400b87aa4d42004c40726ad000e73f80091eaa000c03280951cd606543978f6104be2fcc7ae8f6902220352004c065019e3272001c0031cfe019473580091eae30e40058f651cd6106c7b685db0235002e20c84211ed2004c7b6400983be019404d8e6b041e3254032809b032a034c0048f691eda10642ed8f64800737047ac872f1cd629040058f5d00060356735922d1809002e0018e6b044608740058f5703be3d62005c065013639ac10e820d1eb1000e7b08dc100063d62002c5850eb1000e001806f1ea600140ca817680070af40018f51034201940598e6b00ae495492480d50016325206ac0031ea201947358005032a4fac7aa925d156500ee0ef8a288017019473580cf03b9000e001803b1eb1000e506800b00060194735803b1eb2045437f80d48077000c01d84cb1ec900ee01d87cf00ca002c0698f69000612a473583a70832172c10340d580761f3c032800b01a63da400184a9013639ac08a85c30fc2131c7b28afb27d100ee032800b000639ac6e08f59022a1bfc01d8f6b096e488c93a8dc1145500ee00180651cd6002c6e08f59022a1bfc3a580cf1eaa034c7b480b3012e025400283bd029600ec5e88f571ec648b40ef82db1451002e7358f5d146600140ca800b141a04b2005c003024a3d74032809b001639aa001c005032a04bc5268005032a04d409780651cd6000c7b493eb01a605ac51a8f5c800700140ca8135025e019473580d51eba033c7aa816b0006290206ac437000a06540978065050a295406a426782ae04ba131c2a91451019674480651eb907760888f5480cb01942e181dc822f09d495c40659cd601940308a4080cb056c7358005032a08841138f591eae3d7c955922d03be0b4c20a82c700ca28a47b184311eca40b409b811726663d52100d223041d07767358221044e3d64a0d8f5682e7098492a411f88320e6c96c411b832a10c464a8271022a518a08bc13f143d04566af80cf1eaa034c7b481119ebe000e15e82d105963d440018f60807700ec70e8f550446033c7ae40938b2e16fa032c15b197e3d746d68f69032a019494b80611cfd01967358cbf1eba09c452040139cd60194009932f1eb901960ad8195193a016e13a929680270184519400b9d46278a002c1950052008c01880051eca024c7a980f301ea002c20a8421083a10647b68f671ed214bc1f583e30c4a1b4c396857f08a609fc13a8e231eb1002e005826b0026024c7a980051eca2bbc7a8802303ba3d7495d8f6900b63d545e48e6a80b7002c01181dd1eba00a4b6293fe8017004c0888f59000a3d945778f5104c6045402d8f6d0b9e002c0328f60822b02bc00981111eb200147b28aef1ea2035c0478dad197e3da47ae811704ea09bc08f8f6d1eb61dbc2e78e1880b7004c0888f5915de3d4413180d7050209ec7b08f5b03420b0495b401382223d640028f6515de3d440ca84a909563dac0098dad197e09ac7b48f5d015e160c08b827504de15ac7b68f5b0b9e27d47128266802700147b28aef1ea212ac7b584a902223d640498f5301ae008c01480130332068408a8f551ec216143b68e6b0eb23db47b385cf067a016c3b58f69043a211c7ae87d527fe471c8e68beb1ebd016e2c2809b280d004e0888f5900b63d84009806584e6388a009c013057a016c42a8f60802700147b28aef1ea212a402c826301ae004a02dc0051eca2bbc7a884a902223d6402c826301ae0b04009c17300263db408d875b1a8e016c1c081111eb22bbc7a8805901ae080439c80651cd5016e5778f5104c6035c6a3805924aa1e3c92881111eb200144fd8f64802705cc0888f5901263d4c0028f6515de3d4402c82630046173c13b925524a21e3c4fc805b1eba004c95d831484ef00147b281111eb2173c32580931ea600c40118029032a01c403983ff1eb63d9c216852f07d602c4b23862b29c905ce0b98f5d03bb04440ee417382223d640028f6515de3d4402c826304ea09bc7b68f5b0b9e01c491b89f4822300147b28aef1ea201641318195022202bc13b827d04e209fc7ad8f611eba3db403881a1197e1d8c3f18267062e) (ReplayFast.packedGroup 6 0x44b2167d67d059d3dc69a28f71014a3da4b42425b80e2096c92a50bf81a6118285ec4a92b3e347426e8a9aa163331c958972aa15b1144355840f01960752852c1bb2c91425eacf8ab11a0a13cc6db508d82f221ec25050858d961b3c2f041d5881e0754205507fa0fe35843248b5ea0ff191c3228b30a0fb58ac5af863d1c0941ce320885ea0db0f6c9a8506997d617a2831d77f0d9a4eca82fc4d908de485a6e0cdc1065d41463d49158a07706f481d504d838241260b887aca07713a4b8a503782e23eb2813c30926364562811c309204351f48ac48f19f5a20ee478915882ab05540e743018f5e203c18086c3107505ce0b881728f5b0c243d68fac829b13cc0a650178dae3f4a808c33f0aca0e4a805c33f093d402646f8c20a00f5744a5c9710a0072064b3c95ce95a306bc0bd4ac995922b447f9c44112013eee40b88150f6e21d47dd4ff18612148a743c02511e63ac44d1414182823a1a7f6c32504e654227f3c6cf0d9a04a407b4fe584565b0a7f0c6070c2231b27efd6af29793f66a62859506ca03ac50e467b8cf64d42291c54502e211a42919742985f05c429d8c2e8eb31d6c13e87589fa71504a8f4fd189ea50d27dec6bb2dc53eeea9396e29c8f391c94c4fb98a82311a7dac1c128a13eb618497429f4f15046c84ae9a0ca207436c8353087613945748581030e515a7d0c1c12d553e763678e329f374d148f481769f2f07041e14f958a8a5f0255fcabb0c722afa7c9c1c12c913e1e2ee82ec9f0b114435548d591aa478a785c5dd05d12b467858ac90c722b42785c63f0c6e2b1a134d7412f850996134826521c532be7858caf03762afa7bfcf1f21a2088c10c911f1abe43ba4d5d4231bf506b60d69344934f269c4d54f778d961b4496d4f7581de30d27b8c0f302f93db61888622979b1b8c36e8bcc9ed7592c3778bfc9ec711bcabe8f62820f10ec39f41018202041c01a4ed589a63b5208ec19902393da61eb97c49ecf18dcbb44f658c7a5baa7b1c53923fd3d163668f449e833d043d54cc7883a52325d6c3ef17592abe20c8cc68eef15d43bb42dd85ba2aba47bc6ff11ed3d86069933684cf06941334f5f8b3a55727aec0b52e993d6e37f973c93871c944e14f5988ea5dda7a7c02d1e9d3d5e14e95fc9eab1c5ca8d4f538db24e0239ec6d90e793d4629c95e48d7f1c6c35f4f49854a5a427a3c43529ad0ff62a083fc9e8b120caea4f41a93e58a279dc13d2d7d2a3654696589e7314dc83f42a3854655c262bc33f18ad3c668df8685081d10ce316863308663c62798c0c926ad1dae297876a943b013490849d5833a5d72314c52f0f25090613d862904811d663648a1c875f0ebc4ea83ab07460e7479e43af8eb23cc41db83af1e853cc68a783bd1e711d663ac915091f323e489f4f0f84fa084a786cbd10f553c2e0de81c115013c2638e92bc87e71b5427383f29e0f17b469543f388d22194aa8881507e61482782c6c306011e5e3cb8304926b070449a4efd8dea14043864ef986123b0a604c6ed18113bce18891809dc71b7cad24ed988c63e7a76bc6f327425214a62827f1d451d760d4875c9dab14f4a634ed383823ac2764c1c309d240ea763c20903e13b0e14d90a49d831b649cd4ebf8dce0c2c93e94af24053af6ba392fd09413aee29d817128493ade0dd96aa8f1f1b643c74dbd9b7a5aaa75ac54501f63b4c1944eb1a202478a3acc75922b53abe23b956125c50086010928c9d5b0dbc754c3750096103a206c40d1e3d3a6e37f84cc9d2f15840584e8d8106151c8c282569d1319dc9a84e7f8dfa0b94bc682e89cf71b5c36c8cec9cef0f6cbc38485021a013c023945a954718cc316827b0d192a3654684df15452a3654684e309de339a546ca8b09aa2a3273ad7ad0d5535bea0795eb19d62a942708d6e8f2f01c43cb4e6d8b124992126c04f1cd9090e12682431ee939c62ca95649cd7133407296569c670b9c174827d040138a68479041027e3bd23f7c17103760c243f7937b2e851fae36484990fd538960898e328b6b0f2c40985b49c4705c4ba14e19853a5ae26ecc53d0db2372e38e94349b8348241614db1a44659e26d6c419088d36ae26894a68d6f163435b94290c5d36a627a9398997f0bcc43c4c9daa5e1a8a18ac4d106293256185872a98a334f468f84db1a0d2f2620c8bc8987312f4753426b8b2e09dc049945b03c201241354c2fa43221c43d7880f2c6a0c02602cf3d07e23cea5f9cf7920a1093603e8243206e09348244beba65a0e425ebc01d005e04325e8c27d26152e2604d933096f300bc01995cb273a0dd25a2c04f25f12bee064808a95df012c97c4ab38e3a208a3e8d6030e1102463e8874d070602440344aaf83624f9252acc1703862ffa526c309062231da520c42307c50fce1f783f324d528d60d393d303a128ce04a809f03a128ae2dd97668f6718743d982fe943f0a74b77963e8347039c0d14a0f808e0222506c083045a080c7d649fba65a0e524fcc6071a5127d6978870e93df1214241919493db2b140e790a693c7199c37d873493b72dd45c44331861245b43a4833093a300cc11c823f04f612b24e7c3db262926a6017801b03f5266638e95a4906f20dc78182272179264e33387348cd719ac98048558d9a07e41b685be86d30da425247b9853a0bbc08282ba8f1b0a7417793a28eef)))) (q (q (ReplayFast.packedGroup 6 0x118c322853905ae097473d80a91c8a33d439187b70bda33bcbb887ab2d860f14183822b12fe1b0c17f4e4fa33e4594bc24e4588c60d6c12e86670c8a14e473d80a90d4610dc4e583c524bd272e00b86670d465c947c4862d26121b1c4c944639cf633b423484630bd7464c69144639a4e17ec2318d2087f7005c984881885af306460f8c1518220d6c32286352aa1097612e8cdb0c06338212ec5eb04ba180c687425d8bd60b5c4e583fb1cf6391412e8cf304ba0f2c29c80a920e621948f9882122ce339c2a98e6b19d509761e5853906b611a4a6084cf04ba4a8c3fa4e458a7217ac16b89cb07f638d473d8cf11a6655642348c710152508426791a7051a465c1788309174917ae16b8e351cf617ac6764e3598321f9e3018c1c87f739141fd8cf319da17fc67a43fb85ae272c73d80a9069e17ac1fd8d0f1a6634e4383c591079611a41ad8543284223449f1870725b90fee73d82d7069e17ac1fd85ff1a210fee73d82d7069e17ac4e5835b0a8639ec0549073109620bc3f38e03079647e434a83fa8bd7348c685846902e223421a7cc19183a17fc60f42d785ae45947448ea90bd63a1c73d834f1c9e3e7c71a4e4f869e3a1c73d8f9f1a1d0d3e7438e4f1cf60d3c6365031805e582a1a7c543069d3a1e23197668c6b3044b49862789aa154c6094463af06467c744434f9a42349405490730f4a523c8ac82f117410b5e313919f0c6a10b41f1834f08c61bc436986772a0a0b5c8fd45eb99e633b42f58cee88c73a1c23185f11a59393e60c8c1d0bd6306a722cce319c217fc66d46358c4e467cbc197668c4f189c31a8e4f1c8a3aa666e85f119b5391631a8e450c6a39ec7548f9f1faf17c46774f9f8a7236ac1ad8f9e961b2c34aa84f9f8152530426793a504b93aa631a8e8788c63492727c6272ece18d62ce86770c69189e3138e4f0de247eca0a8e7d8cfe08e2727ce892ecd39166858d0f1c6b17ac686462784f208e40f781ed0c4d36ae32086451a49011e046944d008e1292602c08d289a01240494b0d899e530256fccf52c8a349a4dcc1c11521268e00b92cc933f133c9c494ba8e3f168cb9a46b5a17a425a231c5f70c063482054c71d17fe1c7438d8c150152118c2a68c1688c71c740e08575133e307c38d8c151346118c267969302124e22231c71d133e307c38f86b508c61c224d1c71d038215d44cf8c1f0e3630540548a63039e13d4727855d0a35267e05486f1291202a438e871b182a298c4cf8c1714aa073c72282f116e2157460984dd0226393c61c8e34933f1c7438d8c150a9a02a24cacea923b9263e3f183d08b03484c2c048af807a02f445749878a7650924c1cc6b0a9a31da4bfc71b2321258e1b0849e9243034c95548f381ca04ba473cb0d025d029e6028e7c812f0ce41ae406188ce3b0200bc017014e025c030828f0b611d168ef850b299d16b647381871249103620c8382866706ec93b413d9d4204f4745432786125ba48b642c1861e36aa052c9630665023e047806880c7135456f854523fd017e2d69420804b5c8482740238612103200bc32729e2018402f8025133e02944d18017021253440dd8e29206225fc03188f3058249da00bc9a301f2267ca2c80172a16263c29e93952e21005ea2c89a3133e008c00b810d134603e4012805f02d2133c28389870a8a3e7c3a28328814b029404b89210395018e030805f05c65444183802500c6018419787c110a659dc38486df13292486052809703a2017c030892105c60c1c74381b729e20c9c4cf80252172261c4c1938a92433a1c0db8327133e0094a7888f3235226e44904e878212474c28691a89373260c2a98e869347017c0b18fd729a1248601294f31241260e4c184eb09be26e24c1c98709aa260a193d08b014e0294a47832729e2523c0318061004a23cc4d1830f0e1e1bccbb68994a173154c85c52078a762aca8ffc4d521253c061118f00a3d30424a274905920a38043048d2e920b17f42f88d268bcb1b3c36586d10bca581c48251d380be059a7bbc2791eed47368df93a6a377198c10850058d461a94802952ea31303ac24d8a1ca00b026c057845b2511198e2cd81df0b7508be11786629f473e8c0c2818320093e8e00181811f4544be34a869d225d380e7018e0529ee38427c0c077292508be117818703023e02451d1890c0e228c3088d24a3134624bb28d38a313180c4515185a1965a0a5fad4c506e924c616d8125090a2f0a006c931001a2fd28b5c0e72939377e0378ddea2cb14ac21696ba8ed31da43e5835ea2bf0a1c1468b6aa2bb1b5c36c8d94979b1b845e6515ba2de12928abc33908411d86af69702816f02dc3b0442180ba108492951538e023dea8a8d6b32cf220628a7c17b01ed3dee14e9290990f11bc64344858da6121424180349ef32fe4666830918b90d361a696ee97e73de45f98f7b07f2416289fc7350ae542fe99c80af217d3b7617a91a69cd753042678edc8adb3f1437a92d32b164edc23a89e505e215b473551398352162a33dc5970cf62a8a88ec49b2369446629c85930c9a284a88ac2f30dee143c38851098e2e1c7463051039b6a37ec6e284d11b41440628d956aa1d331cc0e08d1aa1bb42dc8de82e49f23121407b4d5b80f23e426a2ccdd1a8a0d5c6ad50cb89d6139c58b4b3589be13ac59a50c38a8a5482860d15f0d2e) (q (ReplayFast.packedGroup 6 0x18e44809421086e0d4420583c527c608b459049cf821e339c18a854d2832151473d80a91a4e31b468a8cfd1d6a119c54988531632348c31e890128424e6c939843706a203e45d084130d56496445348538cce0f6c4e7820503de1b1c3d9c27913250c560878e7b062a33b4669864518ca151c2a68ceb04bb0704586825c863346fc2f443158d8a043c73d87b31cd6214c2ae8e350a8a02a4411881d10921fe4a0c831506323a5cb88962686330c6463148539cf6043c3628ce70f6639ac2a28f890aba506474388529d2f02a442494210ff21ae4ad2831490a7157433380a91226214c4244e87802e02bc04e80ad1d2d244e323891290a71fe4429831599c6341418a8d1c90a71fe442991710bda3a1c37e84690c6a337468b831519fd3a1e5cb8b9f062a2e6a735c5451a4e336c7358e871d53157467e4e878dc22c6432489989c6b191431c8cde86330c646334d0d8a820704a7d4ce799ce228c3628e7b0f6638d46928c731a3643a458f86471a1a469c2678dd89c6b38d43018c6c9c6b180c3d986c51cf63454ba58b19051611c2686c6471a1a0bd454c4d0d8a7a02a4af847b38a9a043a39ec22d0f6516be2a2854719a516ae0e18a9280bf1b84233829b00be16ac2d7873c973b31cc18490e924ed2c362ae94188d8b005c7438e3488d30a745f5410f961a043c6768017130a5c7c7eb412d8b1e1b12087c10f025a2c3473d8ea92c363b242348c691a1234345ce81c1204523461018dc088d323442348f078be231ba234c46910713b2600b971f2fc61eaa41ccd17209a2e8a234c4690152163c0b886c5173e40ec41c8a508d8b0a6c37686c51f593aa600b8e8792463a1c60c410f802e3aa4087812d161a3fdcb8f8e7b1d923c1c2f88d0c9e0f586c00b84691fee5c7c7838c6f23de2e12783c5f11fe22e8a782c17111e13b266858c6d1a4205c44788ba1242a415c26787bb15253aa60878b0d1832005c7fb8e87ae3e17c460d4b15adb61a924c3c1e12e450d362c9942c825b2c3473d80a9025a33a46088ced19ea2c4432382d70bda33ba16bc53b10be46340b887ab060e3c144c3425d815250d2096ce7b05ae097409691851cd6191c1a6954f1a2104b66bd8e7b015204b46858c69162a342432381c1286904b673d80a908d23aa40968afd0c8e3aea096c12d0c8e3a1c58b4ea998da3454743c171200d39aea348d149c9f08ec93682790e6904b6054817102590d3623480a91d75097616b8b0d021e39ec3138ff704ba25fc72284cf069a34442f68f411a193916228858b07a6032496281d5003e1e4a4bfc6470c722c72313c4510c4d18d62ce970a869b14dc23480a928420d44bb983c512fd09766858d27163205c41a684d504b90d3622880a9069a18f469186278cce1a8a1a6c53708d2217ca1091f306a2149c1e2977285af39ec60c8c1f17fe2bcc32382d72d26305c0e08e4485af30640878b0d15e6305429b846908a20b5c3138c150a6e02a4323846924e650842f68b7106a2306c205834d0f250b5e60c8647182a2c340878e7b0152199c31a82d724e62dc2722c0a90785343e115862e961b2c34673ccf30c0633b2586c8a31cf638d4a4780a905e20bd45868d0f1a4a31cc58f8ba7153214dc32389270be257c46998d2d1a363a24bc18915237d2c3630180a91a1631b458c8ba10a6e0c2447f4ac186123f4a50dc3092e3923466368d1502e240ec549883985ea469c26790068fa3012c962471f8c7e191c58f45eb974e17fc5d445c598e617fc63a42d7802e12b4a13881906360c74229897f078a3ab4205425d8aa633f2087c2d704ba39ec0878cd719a6336c23485370b8a337c31c961b181e1bc45cb85eb19ba4b4c3368f0d210a178c21884b917d517ae14d8f4a8b8b1bc41f9c6670533264c38f827903de4594baa410f85ae1bc412e8e7b07e633a467685390c8a043c678919308ca11bc673829919de4b4c33687ab0972523c56085e285333044632919308de339c1e586450a7202a414c8cbf1516154c67581c310be536c94c91f305f63d4214ccc1118ca02a45cc90511091043e6088ce90de21c1c4c981b50e3e08ac13c928f063e1bc44c983070b8a0a6435d921505e2133c174810f097a1f4467345c58152505a1f9c01705ae097473d83f30b8a26342f8971f1a1917161ad864516190fce685846907e61c1c2f543f39a1611a42a185eb1a4230646368d0b0de2264c18381b50e3e08ac94783f304f21aec375831f05fe33f43da8cbf0aa620845498ec91a290fce33386f1132606d41838c1908d202a42e2883907e60bfc2c687b50c5a2054b1748398532485417884cf05d2043c25e8cfd0fa305c4abd471fa62a1c7cb9145c5860e30640548ba1063e0a6c13c83f30b1a5c8a16bc25d1cf60b5c6698cd708d2336c60780a90b8a1c1c66f86391d751c1e3d5866d0df2167472797708b8b338c66d85ed19b9118eb9283fb0d450fce41c93270f620f1417f822b26290b5e73d80a905ae342c6748d112c8619142a1884910a61fe418c8cf90aa6342427387d085af0b5c12e8e7b0a72118c3228e4507e633c41e58591277a08b458843f39cf617141ad864501520fcc38389a11e810fce29c80a91a6a0fccaa88d190aa634022e2ce7b08d202a47358d351a5e16441e586450a724ef450d88d105fa17144214e6b8c8a02a43838f069c8b) (ReplayFast.packedGroup 6 0xf2c237817129de149a096c12d05ae349c40988278c8e2c82409cb210dae307c68e854115661efc63a84e3838249fa096c2d7021e154c68284e3153614342a68d1108de307c12e81711a4e04242538b21025a0d440fa8d351c8a209c671478d88622faa313c2871d190b5e3c68c6d05ae191c57e42d7821e0b5c3c68c6b0a8202a431389e5271e319a3c6c6070c4e0b5c58c8c191a2a0974087878d0c9218f466d8d2310a62794685817121151e362a086d501524e3c7e98cfd060e0c243c68ba08c4f0b5c12e84e314e62a4c5488a3f0c8e1b540548fd30bda0c1c3d58a9485af181c12e810f0c4e0424a2786d5015230647408d0b05ae20362fd8d208c4f138c549915b04ba298c36a80a90bda153454a82d7151d138e27186271a3a150463a8d270dae02a459087078c8e57c2313c13709c6073c08786270a8214ec6358d090376157435a851b23d6429a313c6d509c6097405486270e0e2bf46358647037a3f42383c1bb0e0e20348b7897e901b1b540549299060e17b43d58fd11a2d1c1e0dd81370d6a1c1c3238b171db22c4a313c13709c631b468a8a5516320a1c43344e38c4e14ec67d86270a7615d439289830c4e14ec2a9825d19f206ec27186e1250e0a147c2854d0e8d1c1e36b80a90376208c94c8851060e45ec2f687ab19fd189e8c488130a9a307c7018c750376154c6828b2104ba3444237812d1a6a0fdc67184510aae1f4c03e880c825b154c6828d1108de307c63a86d704ba02a431390e90e0e1bf4697812d1751204e2a9918922b6464c12e43f790260fda8c9c6d70152208c428917b0bda304c67f82d719f3153467c515ba2b609728c4c553026e02a4693918919fa1b84ad28e8184ba2c64324863d1d0145be0ad866713c65c944e786a29307260c634515b9226189c4bf50e98cce153485ec62705313a0666d86271a45090e12181430101380e0b88cfb8a9a344266bd76b0e692e7623a904e84bb0974a6088a294ab349ca7c8d148e8f14ec2a38cd68bd71be434386d284bb0974a4788a28b8b2a4467d8b9f037658ca1a7c109114d097612e82f111450976087825d0a02143c285915b22de17ac36b80a9069e17143f383091fa6180c68d45eb8c7e30746818d1b15323b0c5d345c5a1d202a45288b9f037653ea1a7c0a914c6305c3a38a5529f50976267825d069e17146938c6d1a2a53d45d045c58dae2e742f585c51d020c248ca47e78a822e7a3a3c541182d0976087825d099e154c2869767069e155c3f390bd1c0617ac2e2829b06121d1c2ff8a9b164206ec11689bb85160cc23f3c67723251d1e69c8d030e8e2a6212ec4cf021e097445185010a1e142c8ad88d70dae1f9c8b789bb21d30c2405488230f7e0cbc8cb828d21d126ee4dd8ba6a353419cbe151a3836a565c18f4e81815231d468e8e811fa5465693b85ff21d1464e25683912f053a0660f8c7506122ea26d5c09b234527c604e80ad039509766d5825d19b523b647681d0814f029c4f883ef07f23a028c8c559244d26ee4dd8a50a313349c54984e319f946168c28b16937702a45cf89bb172d461656e8b131d8628fa8b9c31b2e2d45be3018c72a2b730646368d15174233f45498ec38612070ca3e8ec2a17b306485e8d229377070c4dd50bd9a4a31b45d0896d16312e7631f8c1d1a722e745d350b99a2e136c67f509791ce0bb2834c6cd0da241a2845cd1519fa4d9c68549318196022a00bc017126141ce00b9188a0a3005c8ad4d5b802e356a7c0c0171f01121600b84848ec3005c3b04a1d802e2872080c01702013f6600b8fd8859f005c1674433802e10ca73ac0171ce9211e00b884693df005c4f7476f802e1dba5bcc01716f1218e00b88628d0f005c343504f802e5902826c0172d31287e00b8a1e8e73005c39c466b802e19aa811c0172495004e00b80129453005c5144263802e098a803c0172e5d016e00b805a822b005c08a49df802e277a7f8c0172ce13f5e00b936c8273005c09c4f9f802e5de27abc0172f3d2dfe00b8b7e9ea3005c9c64f4f802e5c4a7a5c0171ead3c1e00b96e09c33005c70c4eb5802e5a12229c01708a53aa600b967c9d2f005c9ce4e87802e4aba735c0171e9d38d600b93fe9bb3005c9f04d45802e4d4a686c01726b533c600b936499cf005c8db49cf802e4c224c8c017252d240600b91b88d8b005c8ca40b1802e02c201ac01700690f0e00b916e86b7005c8b9425d8c8a18fc670410f86b63194676825d19ce043c73d80a9078633c42a686391a1a33aa1e1cc650de202a42a68853132633ac669830712010d6e087855d07861b14673810f04ba15844e7854d13220d6c7b483911bb2351471a4dd98cda1eac76485e30596523a6a2c97f1e0e13440e08dd886b7043c673825d0786273c2a68545132235141ad8e358be233fa6a2d2d30cda1eac28a85632c3e0c7c786809b04e6178c97786a686b738d42688467015250841ad85f11a89264600b89912e3e2c362f88d16939f339c119825c920319147e943c3821e3aa4636810f0d8a153468a81c109a20f0c6918b190c7a37621e1ce7b021e339c2a68d1509a231b40e080a910a6336c1e183158c922c6212ec90119da043c673831510a633c431c8e7b18ca1534675854104b92406087855d021e339c18a88530a9a15143628e7b015250644e7860718ea341468e8d3508ce))) (q (ReplayFast.packedGroup 6 0x521445b82350c960b1c0ec89ec802f01442ca870102b6005c786d6fd1a4b3494ac4401780a21654380815b2b960dc49dd8513067e521411a91af002e0b1c0b34edd9d5a0afc88294c500a21654380815b06c656247548209090a15a276cc09d015a0742756c2bf108f056c4234e9b8b2a38626d4d39108a25434856446382b6199c23148cb9b52232c42b4e8d85de38ca15fc2bf101937ae2fd8dea9d0300cc00f81fa9cd710b46b8480d8c0e18444064d7188ee5e1a2efc66f071e177a6abc0992c09349610489989a170ad41744d09892e1b4a67ec6650d452dc623b86d293f32c34252499987863fc2499d3f710e11ec66b88d868ef35b0c85b89328c0b26a424341b1853a056c08d82e903624b4494086a4864b007c73542bf8e022dc436a815b0f620a743bc8cfd1332042445389a91d5e3d0474089f9187e192c3388665057e21c419285d9199e00ec23c804929fa35744118d570c0a235a4ccccfd0ef21ec45b887050a36567c684870102b634941048d0b086226642ef4d0b84121c040ad899908d2177a4ccc6cd0b3e2c34250432585de0a7438082e505d206c4192477999fa1de43258b710cda27e415f88710e2e199436a81d9099e33a484689991aba208c675c6110e8d1de667e8b710f621de46754cfd8f622dc467e8d091d192c360858b0c99d74e446758d0a9d1b1ec45b88e818e0254cc6924e03835e14ca685c7010bbe342c23c900a99d71b342cf8ceb1f49241e2f185e10862241a577c40b15de103a67ec6110c0e33f426a8cec9a4b178c2f0859f1a1746643514c2f8baa12fa3d8c7b116e234245b8815b185e3d044fc4c2f8f622dc4a99829d0e0230bc2f14d098c9619b40ec89f88b573f8430386110b56345267cc45113cf3ab4bb948f79f0a032c1e947b196e2056c2678d090f6223dc3368475053a33e47a3938928ba33ac081868691ef34243d884cf11ee056c68593b702061a1c4f380349a1711d46754d0996e2342433884cf02b61554678815b1cea162a684cb710aaa056c685820b1a11342e5b8829d0aaa1c040ad85e309960bb467d8d0999e21a8a67dc2730d4933e62ed85d31d3604ac16d945d24cd33aebba84a08f631c1430887b093f318444fc4ce982b6114473a93aa985f132cb0b4c21943a129260ac1b501613046667869a981f039c0be4bab8e3a2ec208ac1c902292dc638288a2962f19247464b0d820600d2579c28724f91e3e233878e854b0a94b804421867a1082547c2092ced1a4e36a91f70d26208a526c7171fd1267e07289528d373d24b4d46938d361a4cac849099d521d82436cf5f104f42dcbcd481388fe413a38fc3110c4605c418088708a0f017c6938827021e34f460f86d7175202a440985071a22242467a45078a8a1b5c18886e9230107f62a2854119d5017e451810f0a6a017c0fe85070e3e21b44cf8c6b193213d44f28a72933f181c7698d148e3f07f4371810f0a6a1b5443684cf0e3e0a6c5268c2f0e8631a42a4899f0212460a526c4cf0c0e3ac40db93ab211a30bc685899988ee5d4a38fc0a918322ffc75881b72756303c90186450a8e496a283c10f13f107f608785350daa02a45d58ba116e22e140fe8b9f1fa6191c56e41fd90da133c36e86d503fa5aac0db93ab172e19142a3918083fb1ef48be949a80bf228c02f850703fa1c7c3d8c6072f5d1c7e267810f0a6a2664303829b19da31b426a8cfd0e3e20f43d887af0f521efc90f471f8a921c7a4cccc1918222ffc2a28eb1036e218432293ab181d07f628386e300be1b54451810f015230846948cf718ee56f426a85451a0e26647d687b10f6e1ea439185ed288218e469881fd1a6e1bfc499499982e2152468945078c0e2e8202fc10f0a6a228c526805f10da31dca518d1e80bf29340878535151e21b437186d5021e02a46108d2919ee31dc2a292771332017c0db86451a0e339428393aa951f14d4436833398ee0ccc54e4a4d821e14d44368baa93070f8431649099212217c5d48c750a82347475881bb23d22a6a484c31122fa188a409c1710a76204a46fc1e72db1204e42f918d10791c7e0b88d0a8b8b1c7cba58d248adb151429d8ce88a6b14d45c28535149a2ffa29ad0090612237c5d5431986324d42293c22d05ad0976a0a823e83270704096c0830325043e096961b130604b4378825d021e2c5c29384770ac2158c2ae8eaf02661714b96853518de2e148c18afd040607d481a4535821e097409686f10a4e15842ae85c513062a3c58b85631d5e14d436b856d10a62c322e2c6f10cda3c34484456d84ba04b43788a8f021e149c2b1856d1306244c58b855d0266158423b86d70152073c7cd85332e7255ac83386d3099e0aac7cb85c48adb199c4c9831f013609ccb3d86a88a6b04cc5ff8c1716e22bcc5318c1303ea0a1c0e181132056491c81c4527821e04b4547898304ba14d42b68813182a149c634456d825a043c2b285010ad9305629a8b170dae204c60a8b0d92fe2c3423882872309305637891a313252c5e2878edc8a6b1b5c0548bff182e2bcc60a8647050e14d48cb83070be21eac60d4a8f825a043c37891de930709740968c6d18322c644c18a55ac362e824c1c28706120cb488387c1045608b43d48d2322b25b0c69048398136116a39ec3090e79204e8d187aa8a4f17c441c8c6e87ef05c423783f685af) (q (ReplayFast.packedGroup 6 0x1c148018c810ace16e4367859b1e9236d42a981548237046c00b8ead11960afc382815b0b8216ec42b8129059a3f5c02793ac90af16ec2cd900b0b321b3c2e09011297a154c42b81559dba147208dcead057e056c08d8155200716dc70c4155802e232c37e82bf02b616e42cc83e702521b1208dc0171d5a232c37e855d0aa65b2c40c8c81057e1c142e085bb0d9e16642cd811b200659e428e82ed10ae5becacd804b15a205544a94fad84fe0bb27afc60d1eb717ec661485782b632042b38f470d461bf42dd8fa50d9a215c28e87332d6d3b7680595cf1d1b1ccc8024db582b63d1c35592590825320618d8675103107661b281d898430d9c2dc4b2b8c2211fa349c5410d2513fe32186411655049e64086491611005e09388cb024e005c61084ff057e36662ca87011a57056cb7e85b92b1208240ec44ff857e056c23a84ff1eb2232c24f859506ca3fc2610cc21024e232a692c60d0c2234cc60e822d163d308630682bf024e211c2ca85b906a21c042dd81f7053a056c0fc84850c2215b46798d3b24ae340a00bc127002e232a50fc60d0bf637cc2738d9893db16647af429381560264149499f82523f42465c6110e0a22cc2fd8d2c90c718346da44f785de0a94362447f8c1a31ca0ecc59506da26620d8c1012e31049e09382bf08fe1a8c32592890d56056c0d896fd09ee3aa414791f10b16133c27f964708ee076411a8edc89ef006c1b684ef059111fe0938451057e10dc0d896fd02b611fc76e871709ee0d444cf85b889ef1b5427b45f98bf633722efcd2b0c7a2c6a277d6fd02b616e436686c7184111fe22784572dfa056c3809105298a165402889ed0162155469242dbab86184426a966483630afc277943d057e06c4019801f09de023409382db08fe402c2ef86110bf6249458d808319b9177e15f81b10b3216e41a884ef024e0b6c23f8edd0e2e1b54b62928d086e13de30885fb16364dbc66e44f585665bea0d8c705057e049c16d847f09de056c27a86cf0d8e166c2cb900b09ee06c435586a508ae113c50092d10d1e0b9405582ef03962a3428c82d5025d06c615f812705b611fc27784f509ee06c48eb959b0b6e229c990812e83630afc09382db08fe13bc27a859b0b8207e415981b089ef166c80585970d8e1b3c17684f72d7a1aaa27bc273051e5b1422b928c89df0afc09382db08fe3b749c88ce90c96133c0ec447f82b64414a62805108fe00c41a18a1e88ff4414a6280510b2a1c040ad958909ea3aa410493911f0a42b424286650cde49649a642db857e049c0ad8863024a04a427b84ef057e049c431812502520b6c27b847f0d461aac27a8597262513de9458ce888ff0afc093815b08a211fc277c01f0b323864b7d447f857e049c43182db08a23b742ef8351024a3f8427a85970a9211fc2fc84f709de3a322fcc7170daa4e64b9d8851167a03ec7d645df82b60afc09485b90b821664362447f8b5e15142fc940485b71c0c2ca85df1eb611fc16d86d290c70afc093815b10c6232c9bc9009a0123f42465c8cb1e0f154494648cb8e0611442c188ca90c71c0c0ad9105298a16544f685df1eb6218c14e96f52785177ea6290670d56496467e910500a21c0c2ca85df02b613d478393552159419e2ca89ed0e06177c0ad84570aaa02c2804c5972ce5352e27384d51a95267e366859b13f10b560d5899e836306c416a4f9b85de16ec3dc8f9a9fbf3f5c2dc4fad8fee208c24a8b3c8237166c107811a985b1c746164f9b82b60b540908fd693db1c04338820b0bc1232e9dd8f49099a16e419f84f490af1c0cb82465b8376070455e44f58b724bec2dd4127802e0afc76e81272dfa196c7f084f50c2259fc2fd88cb1a2d196e4f68f9b0cb61b7442b4f9b88ea5abcbbd49ed8dba133c42bc7090c22215cb3f88210bf65c4468b44f589ea13dcb64465b8c2217ec85c4127857e005c093943d261d0f9e3678fde85ab1b3c4f642c982b617042dd836d1fad049e32d8fad2b3e3e6c00b82bf039e3f841f381ab20120b2416a8127056e07dc0fc903901e21b4c2cb8953010e496422a8c00a073056c7eb8a290b71049e7d6865b07ce0afc00b8f9b2b3e3f8480482d11f4a049c1d4902bad8a15c2804c1cf057e40ac15c9008a0573ca480e8145214d06c60ad86c71fae049c805811b2d1a06c47f6500bacf254ca804cfa501ca4eb21f3c65b002e3f840e78f9b1f5a567c1f3872e9fc317ec3088a94944f0d9c513977e9fbf166c176967928361a924f6c6c713d93eb67cd8017057e056c7d681291f4a3f4636285991c313eb60ad8f491c3216ea7d2c15b1d2f17041b18e969f37196c38282bf02b61474b7e8367299216e47afc59b1619196e177865a9d1b17ec677465b82b60afc746836306d63aa400b865b0e0a3c342898f5f1f3604843624f9b82b63aa47af816701fe1b127afc15b0b763a5c36686c7024238ca4f6c2e913da0b9a746c017057e16e436386cf0d9a056c7af8fd702423a327afc2bf03f21702786c15b2dfa0d9ca6485b90b36040232dc2bf1e1a140c32d4f498b323f7a786c0172de2005c0ad82bf1e1a0d8c1b58ea916f25ad27a3c455089a02c2786c2bf0b82005cb784edd8c224d024f6c6632d65005e15f815b0e024414a62859500a23ab47868ead0e0a0afc88294c51dba005cacf851b00a21c041b893bb067e) (ReplayFast.packedGroup 6 0x39ae22897732272493a6dad3ab08a236d489c920c9bd715647fb8c810e712c9e2a3853b164d31e62a3853b18f136ee2a2853b1af936d622883d29b6711dc54f83410a651a1e9d486871fe135b628d93889a9f144c87c4b358b2a2cd25e1d64d178534fe28684a102d6059c23d81c7026934ae2ac88f791ee2402694c4690d8a3a5a54fc4772d392a2654f84df15112c0e0de8b029a4b0d9c5044d0786ca3ad2680c203211d33de10e911e99d72e2468649eda7663b2c4f697c89957540ca338caa920b16547a4480d901a2412370c6e11ed52b6e0158ada990f03146434bc9817a2f22674c4510825337e1a1911c918323047a048c5918a3d0266bc10f1a5111a62cc846899ab1b548ae4cd385b23dd264cc7191ff92de62a0940c95e310d4578463b8d9a3d2a2dac63b0b692b6e00e8b788187030c56d4c8788324c12642c29d2d693146628968287fb19241fe4c51ad0e432c2788b38853f1b44155829e989b35c473583e49897117421c4c3588ea507c7ac8103209d167e2cf95f2979b14ec6b64bc78da20a7eb1e829f161a0da475a4bc3990e32125d7d12f218117b662985ed18992cf63278e6e966b1be42424b2b88f21b1250fca1f0e112c76019834906b52bd62378eba91af05a446b8c3494a709fc331820c89cf2f7c2738bbe93fb1c6403049ad8a8a15046c448fd8a8a15046c648d782d603940b4483991fa26b20afcfe31f06057c82e4671ab4a1ae437186df2b8219c45d747b19b661ec2338d55717c9135636f84d48c4f181c2fd8c4a8bf3181c3828dea8bbf15142a08bb689ef05c4ae644efa8c2294a23fc6710bc50b56aee835a836315042a28d8680c7018c46585fb0c220b540318b0f036217e458d854701521b5441187bf2cfe56dc1848c1a85ab018c16a8da9272219d47c28451051e153447b42d5802e018c30882d508fe17ec0fe80a91746177c68b8cef0dc6139cad244d58dc21b8c5e3447f86ce53242e0810309dd0cce04184f685ab018c40641b1802e17ec5d1406380c6184400b87050362141ca6582d50c2206c427580a90daa135442f918d08fe34948b6860d18390b5e14d82d685ab183415fc54719c106c63088063002e1b540ad82d51e824414a6294cb2dfa0db40f98b0f03ee2c341e182bf15ea189c41c81b1094227f4267864b0a6a45fc199483987225d2438280a90daa235c41c95a510be192c64c966318a1189e0548add170a189c5cb4b0f96562c3c31d8b1c965718f43248cde92ff25fc58c863d1a4525762a3853b1aa501ae03594a88e771cec4ae8f268c5745041d68f288203040431548398b2a56bca9c883904192bd6057866f2d8a083435384250bc5018e0318af50c2218346794af580c61844275801708fe2bd430680a9174e2c7c2a29065050e3d4c3df964f1a06154c69d4af58152005c36a81fd104621443068ba729ba45c227bc0fb000513ae2758d330c7a2c7a26ac01709a913ae31b8643163913563068ba680c70b54a6281f3220a0d4438280170daa018c26a84cf057e3404a5d94190e3233a459e84eb1622189c66944eb8daa137c59a83bb26de34fa26ac2d500c6056c7a08017057e2f3438488590f8e005c3088c6519ee2e642bf8b1080c7056c16a8f41002e1c1415f80631a0252eca0c84cf09d6135467484f680c7005c16a82bf298a44141a8815b1e8227f432586110a6a45fc03142bfa98a07dc882805102b6165437f82bf0da6120451446bd8d7a123227bcb131a0e18f427b49fd8d4a48b44fe4a138536149a031c0631a0d27f635186850bc513de26a8b9b09ee33523bbc1c32db913de187854310c10b5600b805f8e0a184402f42bf82b6046e2f2838d1d69005e15f80170dfa046c16a84f708c61ddc465499f81ca285a3bbc5951a5513de27b82d5002e1bf415f815b2dfa0a740fb81f9161a0f0c36985b720a113de15f82d50236531446585bb002e0fec2e083670c96163436682c909ee3f84382815b02061284267851b0ab215347a884570d560a141f38ceb0eee06ec94347778d721b8436f87771a9e284c6dd44f785aa0afc0ad899f09ee0a740fb81f9078608d446544f7933e0b5400b86fd057e056c7a096fd02b613dc0fb900a936f16dc684499f857e53147cd48b78e3a1c6457a446986c616e216dc31d13f90b5616a88cb05b6005c15f811b298a1bf42ab8469290a22dc14e823502b627bc0fc81f70b2a16e45e182b30e660b9a16dc2d51196046c00b82db1d1246fcbc1490981d6043216dc2bf053a005c11a859505aa046c431815b0dfa1c142dc85130ce6531401d861501e20b6c165890885b72cac14891531a4a073c16d49099a4a444a42bc20905c919ce2ca9485067e562216dd117136e443a16ac01705aa0fec39982bf02b6005c37e8f4103ee402c14e82b305c90b5600b83fb0e660afc0ad80171e823e6c2e0811b0e0a146416d85bb0b36402c37e83fb0ce60a7464082ed036604bca3291d708aa1aac73a80cb05a90fee0ad86a307f61a921f3c6112cfd046e15f811b059a232c15f80170dfa046c16684750aa6056c2b38c812dfa215c8e089090b7236d47e8900502521ccc1f3490986da16dc48448578dfa0b342a985c10b760b241b386cf0b3604a48058e8d05d90b3623a85952d49055637e8cd71f5a1cd208dc2bf02b6046c4cf811b002e3ab4465815b057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x558c874512b9c2235a45fc8dc516d625746f28a1318b9449e65e8cab224113a66ca84e91be124be38e871918b11db6ac98b690eda24bc5ab5123981646f439a51219bae313c8248be89ff32b0c7fc8fd2a23b14744e38eb294bb08b4198496d94de2b545258a5d150a25b456950bba17632f288bcc4706122f82874d0e91615443e8878ecd91fe3b3494c4e25839e1b5c6dc8cab159638945f4511398ba2b546668bf91b8a3b0c6fd510fa1fa43b2851cc5d15aa428c66650fd83763fe2876c72325321f1c98c8af906122bb2874cc8317e604b2870cb0b15f2292c57687ef169d42ee85d8df0a1472fe43f78de4a05f007c36390a29ff329bc1848a5c9d9b06ec525467d8c92190c6b443dd87ba19f43164e8f9d1e3fe4766813b205d437e1b28b0ca197341cad04e95a5263a52851c72d2e6a18b2850c54d1c89400e4a5810e934700b41ba9708930718c403c89a3130600d2520c66714820fcc35486c72da65c8a226c451089a3e9cb9186c72f2a264a7d3d1d5015615aa520c3f31482400a1f0c3e1161939f607f812102cd37be4d18def0da600cc8da4def934600d4a35862d1cfa18ca1b0c36128d60652572c16f2145276e21a8aa292c3428478045ff8a8a3e9a2f6c5ed0bfe1c24ad2885112c2276c4e994f515c9274e6f7864316a517b64e985ec9fd3199cb9286a32da600cc5204ae595ca190c5f342998cce1bec2ae82988ce31c7433849db8c7e2ec44ed8af729e62baa2ffc6df0dc62f9436f86e30bfe2fba4edc1c120cd25864b086430c8e32ea4b0cb090c7e2c1230cc9db0c3225822e4c6d70dd2208c7f487a70b91430657c8a4b1d862d1a85dcacb17d2313c7618db8a173020c71350a393462dc25f9d01f15092e062a08ac291175aacb2487bf0c961ebc445972692870c2c1878b808b931724a20478f89ae1e3a053c943014e04ec5f94981893a2602850c02f2f85423628c9199129541a625f8518a01f1b343649069086217a23ddcacb1b2a375c62787bb19793f3e22e900e9f073f3c5b5863f16bd09a69f382689d0b3e0c7424f2fa7f60e5c351417582ea03da796ca2905750e7e1cf8f2d075a45121cfc3b9073e3cba4c0cf6b1301422e33296c32da61a92833c6470c7e2d52807d1390396162a800d681140d341e1b68d069fc7313c1168b5e9eb304d40b14c039806308a767cecf201e42826b3cda100c2371265acda10a6e3792624c72f2001300e6418bb3166240946b34be39b3e3d646154b758b92171c87e4b3b8a3a10e24e8c5a313a23f8a4edcc49196a0c245f1468d8136027434647fd8ffa276c1888b7518052c9638b95da92272cec322864716490c56489831519b5417e6c78da1087e352282ec17126d1413e6d0864f1b49350e827905d1b292cee59d86491a852e1e2a2853b1b0521164228b8706160c3c5b950038d8e400a780c6331e0218b282ec35306ae3582827c35506ae352246fd16111bd40f628784a0a06b1b5c36c8aa6a03f06f40dd8cb2a0232b0c0e08a84a01f0e84851500598462ecc6aa87ef190526e64dc8a72a0075a243165001a24e00945274fff8cb629fa7fed55b1d810f861f08d708a47148c6ca4a058e361c7461e49dd8e361c7461d49b19362273450284d113b93fae6d08ad51bca5c5462e4fe387b218ca7e7c6430c8e381a7e6c38d0bc93e2eb7e86c49f073f347e74f3d89761b4a485c49d12153cce0fa8b209d33338c67a8a9b06662c824a6c0832b45057e0af898a877701447c143b187620f041da83bb1e7910ce2cb843292975a7c4a68e988b5b16b479983a10766452a2d6d1471e5a0e9c8a2453f8b5a14fa001c0b913160e847c580031fc6060c7f54813a97e204c01a49439286252c80f4fe39ffe0e84800440b881614a40354f4d80620dd278dc4b900d5220e78d912d074e44aa1d8c88307620ee47a648df9a72338c21f8d1c8c6b1994bb888df2d8508be33286348433166c2df415f845e08640af4f339e5e0e6c7994fe188ba01aa7e6c3bd074e3f324c7c98f0ec53dce8df93fb274d3cfe79f8ef49167018c45949698142504a35acf730d69226e4b4889a9f370d849428b0c9ee7567c7cd4143a1f2050c8204f03a01e2622123d035207a091c7b94efb9df617242e591429df743cc2e390fa846308c477d85c71e05224e44986309e7f43cc1d390f69e0309ec11c4eed8872141a318c62f0c6201ec4d14883a2aa0efc79f421d9e02220c776821d21993c068768f0121753bfe02789089337164c14d905e931b3bb487083a721bd2606027837492473bec1d28efe8463172411848c79336260449188c712ce26327d6d12322420e847894f8d9a66183469a4f83ac6e0dd27b5c031003e04327a4c4591f0634a2459c8b31a713c9e1c883ae9e4302bc89f4e73848e39ca4b4c9691ed5138652584e1168d0b5636686c905a9243e48783bf07623c8247cc8f91e923e347934f9b9f3613cc26c8ab09f372b0c2708db69f07025405184609eeb35dc0898bc09313262489e4f6ba9a634ea7acc22d167d148e6278be90a46375a7a9d70d086a15c27a5c43b1ad13d26954839b1e410d364e284670db21bbc14d834c9e5310c41c88f690ad53b762a2871d1d81262679483a12281243e79383b92275226e4878d3689bf262444d84df11213ab6be48e8d86ce5b9ca7e8049010e027406683eb23c1) (ReplayFast.packedGroup 6 0x2ea45d98bcb17aa2fdc1a984d309ed1ce66f08f051c150f1e62a8b83187a308c62c82030796020c87589311f650be663c8a052b260a1c4c186d92ab6212c3918865232e1e7c3db87fb078e450c6018e210b2644640418843183e0be41294675ae32143436486cd10aa0f0c15985590f661ce40f8867504fa1cd26fcc0630cce4e4402ac667274e165cbab805493a75c6428684790ab23af41ca816523a23bb22f6c72113a613c42f64317862e5d9a622caed16c62be47828b4e96ab2d5462295b69b87183cb344bc3940a329c6498c0d17861b6475d431785660c5a1e3c3c718b1360e10180831f5d260e6c18bc11b363c14615431783960c5c9bc806312ae2d9cab6898313da2504aad94192bc217024c1c31726f2018cab68b6712ae26d463c912b1306250436c8d6d8e461edc2fb9142930f07046fc4983a6fe0db42dd86cd1fae1284568815901ed0c5e14883170b82169656d821107510c5ea1897188397072c2d282f7057641dc2a681cf062e26a4098898300c624bc83e8e251ada145c05b89869307199c429953b1126558428b80b71cc1224e4d48892862f0aec2a681cf03ee07e418b8517016e370cb54866713063a9c3b58f909d1b58e49e54e61839e3f2c80e8187214d072e03b8075012a027c0e582f71381388635d85270dd61bb45e5467d8cfa2cc43208b6a87ef2d5c6db8c471b9e37e41fb8d588b4b0bdc15d85a5039e3a3428b80b7211a11346e1c063125e370c7fc863d1cc2261e710901c889b199c1ee89a91d02261c2268fa78d5249649fc841300a218c21eec66703ee165cb93918507ba3e9a846c291016e145c51082f71d3d3a36406831783ee07e41e18316930f0fcc52086c7130d169617b82bb0b4a00c4740817d2dce3a34833908d229f14646da508daa761464546941c9d1b169417b82bb1d0216644e883dd135e51c498b45a58b4a3a34833880d00c60bdc15d81f90a322a341ca8e452a760dc44c48e98a0cf018c4a08b670db2419a746c5a505ee0aec5109077101a0bdc15d81f703f21b1474683c32a7612848468589229e04cc990942ea29f03dc0bd93210a7d42363558ea72642453a83bc2f7205f0aec51090768b4b0bdc15d902f0b2e16940fd805100925d9c6748a40a05f457417b82bb22e245ec0fd89a900a2012424386d3205e104c8468506a2f70bdc15d915d22e245ec8c2ca4122ff1134b9196ed23a945ee4d793172962466c28c84392cd145c60f081f72e465d9a8aec2f70576457436686c70b2e1694252916f93523cb28aed15d101a0bdc15d81f90d8a0f0c3698ea715a25bfa8aec2f7057628840f0972320ef0a44a17503782162e724ddce0716be3f8c6f88cbd189e2fa40e089ba9c4338848ae43c7878e40dc6f05067970e24bc43287fb20ee24bc5c38ecd0f751fbe62c83c715a61fbc6f05005a00a2a826a8cc831aa22a82761c4771ada05bcab78b0c9b8731645698ccb1b862fdc7618df893a7419c4e9514783820cc27fecf470d4d3dd6229840e9aef4f6431c947a83bb077405b88651ffa200c5e08aab1aee363c8f38d829c771b6471d8f75155525066158bc119262cfc6d08be3128144f662e8b6b1ef237ecb538e10a25b28140ee8ffca1fb14ec61e42db8dfa0b6a860c79321593fae66a8207124e41f408785ef1fd63312702ca0519aa32f46278e011b2a2fa489e8e052ab61bb414d94b49fd7281436b87230f6e451a6b0cd61197905ce5028207109205cc4324daf9d2a16fa0b9c7f9102a3fac86081731b5e27146e750c19aee360c9418d8e9fd730ac61989c5188d388e62e8f7917f2388c6f24523997a358429147bb999a599c56a81bb1fd513a656584e90f7541de542915d20ed3ad63678eb506d616fa7fcd0c116151ece89187b32289388605b85171ff244b40dd8e209d9b43b487e8ecca2c33fe40dd90eca2bb2a1407d8c9285030a04b7a515b80d6043a658c6d9191531166228cb106122f7a8aac5471ac5350ea8c86d295bf350c56f514b8dae470a4d9c9b31c112ba6ab18c831966324c5748c74a28f17bc8a145278a4e3152509cc551b7e376c5f88d6314262d8a8a2d30b1325450e62a8ddb206e2fc2249c4931b353586627830917d11afe6ae8d611c0a313c6eb8fe302e20f2c35f4927997a38146278be9124e2d7a7f1cfe31c09446688c91d91b86450c5e5513da27a2fa2134c47704d24f2a8a1cb47204a30ca293cdbf1bb6358c2938b62a27b3814627902516bd03460689406a0bb35846278be91be2375c5af808320b9168e36685a306e6129289dc6330c5a19fc8ea4a17989a51ac6b84193839e064a4f5c6fd142e0b9a4daca2d127a238c4da896713d51a26344885ea25f36e456587bb09ae3652893d12f0dae449a897cff9104606ecabf50eda53243b47bc433386662a126a4cb3f01063522896cbc11aee30ac7618d8ea2332f046cf8b3f204a30aa83bcc9b20ee324a2c7c3cf255a163c7054397872e252a237cad515422b345588ab715a611bc88c4f6f839e2c2c5ca8f6f1905064e0c98a849edf326c5f980831edd430657690c116ad04b68029563039e06ec0964fe98e3a3f4a4e5c9cb07e63fa436397229aa335646118bb31d86354263ccb0b172a320c64d8c0d18f2329c5098cca958702e41d6898a86672c2c64183331925064eab18a4b1542064c56150e9839e)) (q (ReplayFast.packedGroup 6 0x15407c81dd0592018ca0c83dd079618f429c43dd80c62fdc2938cca8593165c33382c907ba024cb9184030a265bb43548239264247c45038bd683bb05ac0968d7b02e6015433a806318f20ae41f4412d82e605ac02a8109025a0ae44f68842825b03e4bc0867500c631e48709593025a064a0b9d76709ee05ac02a80f903ba041407f858f0e72018c5b381728e735efc4e88def0d8a4ec22c7c4f702d6015407c858f0cfa05ce0b98bc30db2260a2c7c05503ba03fc08284f700c6165cbdf8def27624f3489d4539a25a260c5e141dd89ee05ac02a80f9165e145c05b88cb1ff2444c5028e3b0c86077227bd76700aa11340b58103021203e428d9669144e3d2421c97811ee614e20b5c80d00aa13dc0b582b901fe3e9227bc05502d604242c7854d00c6430c497959318f2260c36c8d6d2256545427b43cb988a2c2a1e3cb0915ee2d848ac8aea82d701540b582b913da4de42a6914f20cd05ae226805501f25e042c787390a9a018c8028c7921c254543f782870796357cb6b816b045a0f1a0b5cfb702d644421e5d1251f7e05ae1e5816a8e735e0407c854d0a730a44031892f2b26401463c912b21c20a347df8e5702d614e4766458f86f20152226c2b500a90b5e41d873883972be438e83ae820f07d4083858e82d7020c6aa41078be2227a02ac1cb00aa0aec16b810702d63354bb3844d00c6081c4938a9f11e3018c497907d13360eba39cc0631fd511364d48667089a158c09a81631b5647448f886a882d726a4bb3816b108611dc9e597c308061aac944932123e23d620b5ce8d0e71041e16b80550576072c0fc8ac1020e144ca0c816702a24d1c0b58a0d12a505ae962816a820f2b0402a82bb03f207dc16b81cb1e1a5b9c509953d020e05bc4788a0d02c5041e03189b5020e4142509c5972e46124411c49e798ba2fe46d0829b0db244f23c9ce5713950be6148828d062e0be42fb8dbf09a2366a18bc2912a4a0c5a27fc28d1cb10d4e2fd84fe85af015415d81cb14263a04bb383530a9a114416b8e450f2614344f343538a9a072c02a82bb14265d9c51082d700c6545463c8d3f06a5284e02a82bb039607e45608a13215a2ba42a68a410f252ba6018834119d24b148634a138a9a34fc5108a1300c6545463c8353970e0d4a520c59722fd284e69f81f70cce165c52097270062284c05596ed026a161c0b14ac1a05e015602a880c953f17c4662499b850e266c23885f118a90ebe5768af916162b045ab43358422079c0f597228593199c98a862d0d8e1eca0acc0d308b5015619a81cb00aa15340ac8f0d10a6144ca0c82b305922a7ca0c85131ed20e54031820702ca0ebc9a38952875f0f142028407075e16fc60f8d35164233d42c6863d045a1b649de4a9f82ca23c69a385330ac65d1a164cdab23e2084c10e4159839601542a6833502b20b24a0c88f0941b474473a48f1839601542a6833502b20b2428982b31fba084410e9321010a24c4b2e8952904b199c2cb9727274e284c1ef8ae8859315349c493cb2dce133c0b0944d05664de454f816d2a7a11dcbe1802f047e08441648b0b172a33146068c83141a332a164c2c9038211dcbe1802f04225c44a5094eb10490b265f08df511e2311a0acc0630cce165cb9393a707be30f40318667274e4e240ac82b30ed63e441644c3d94262ba604d845b2dd9284e8ea8fdd04710cd619a976691bb0a1c57b4335839601542a688dd00c60cd478689d39282081c36c89cb00c633142fb8ccc9397018c4978b6721da26ac0e091172e390cd6148833500c6558c4978b6712822ba436c8dc3135643b219ac47727124f2c6d98161289a14fc108975f005e512218bc67d062e36847bc8c5d1bf61b647f443178cfa0a3417c81c1126a0cd482f843f0f7e1b645598c2285f32d5c5f08df51b06356202ac31700aa0be4421c83b00c6141c42185fd1989210e83e8c45050e210c4cd847103821b5c890499b9bea17c46f848438bfa315241dd7252d8a4c842b547398cea018c4ab907d18f255b482e8c450dae0fdc271c7230f8e138a33ac66707e61b1cb91862d085a5cd42b58033015608e217cc31705ae0be42288ff71a550be618b805505ae018c63c82f9170e381433a85f114250be60e5805513a50b5e33393911395015618b81cb00aa0be4031895705ae3c34a0c8739194e324c5ca8cc5193630346598c7519961b644cd4739988a0a1c4ab89830db219d431e873908e21fee6e78be11e0a37d239ccf97188d19d633a8c5885af01540e5831705f2018cab6959318f2545462282870e720acc7ee821113060f1c36c867508e208b46e78be11b6e0b5c6ac473980c631e4622810726fe07cc510806318f20a1c1e386751eca08b43cc91f3231a300c8b695e917c250ac5e5410780c631e46228351020e018c39c4107987a308c6198c59188e041c60f4739850e19d4116910717c22ea45d98bcb020e2f5233ac73917ed0be633383dd0b2e024cb9393a723365d5cb7686a91e1a47c411c93210a2600bc09a816480ab0c5c02a82b305f2155c33a8363218119d62df94e72ee5149e39c8c5885f3114433385972dda024c9d386a9042647c4203932102f6057a02ac1cb062e37e402a89b518f219d46228b8705f113de1f48a2106a50fa67ee83e904220d4e622828713060f1c1a9829b0e72409441d852686a7) (q (ReplayFast.packedGroup 6 0x5cc16482790662018c4978d771ef20be466642798592009413c8bf918ba33342a9835284f300940b982790b2a1bec0318677104e0c5c2f44279859205cc0128279066a333213cc2c902e6009413c833100c624bc6bb8f7905f3381c36b8fd30aa637ea13cc2c902e6009417c806317f2317413c83539bf6064c0b8855d1bc90be62ca86fb0cee209c9d382f90bd10b2645183530592183c63a431985122c2a164c353063205cc012838d04f20b242ca93b308860ac4305438d86a60c6401286fb04f20a3416482912ac65c3c497847504ba116446f910d1cba208c3918865107e1edc3f4860f0d3e300c69a8b211a3a186c1fe431982e6165401286fb0cee209c9d383190bd10d4e0b98025066b018c198c59d0cee209cb2f431985f20c5e1c68677121a167437d84c32a0e41340fc8eb485f30e34b9b42d78aba55b2157c6410c7e31ea0b9c02502e6154c03182af16d62fe462e8ccd135638441438a5c855f05cc0318317004a05cc2a9806305220a3416489e50aba0bdcab6879282e709e40b982af1ef238345fc8c5d199a26ac81042af82e60c5c13c8173004a1574ab682d705f209e40b980250aba0f2c1448a052ada0b5c4f282af224d0c5e2fb8cc485f304b40e58a0503821b6487642d78c8615741e5417384f2009436a860d0aba27740b982d7109235ec157880c82e709e430682f91eb605cc5f78aeb09ce2f7c36f8305850e545a0b9c6e302e6287a17cc60d004a15744ee8279055e17b428342d78daa1ea42fd83c71be6314c18b8cc2855f165cbdf90cb262d09e62a980248227081c6ca8db9159603ec0304025804a1be408987ab17a219b448341138226009413c82af05f2279c5b3892f040e0b5c4a082c905121b645ca8c0d1936332c6598723053608b423384d10f461edc1828253030a3b72157c6f900c619dc41380630b3a0c6213cc113004a1534148827900c61be48918ad1055e0c9a134c92f051223fc134432796d631747088ccd1bca08b40b8828720e10abe03189410db22e1c5b3892f055e2c2c5768a1b15f10abe03189410db22e1c5b3892f05220a2413490651096217c30787bf0f3e46347c68ba9183e0c9c7b24269981a332c19a8ca68227044c76480248227044c17c8331004a1be414882af08ee05bc1a9810927960ebc7578269178e55bc1d493dd0bb21cd21d7c16f0b2a341c5b8435385220bdc0e791131ff225b4144901f21310abe08982f906622d9c497956d055e26ec36b885f231a180c71142af96ce0abc148892f1e1a31e4895834d851a55b422c88df1cba217c30791f3183e344468e92831a090abeab6829116ce24bc17b81cf22263fe41448e572132443c5f941139146009437c85570b2a044cafb8bd10bd20e445f582af2dcd044e012854d0aae0be419886830226143478681090ab23af40b281c9136a02c2089c33105f2009437c91230a9a0a4417b8ea7069a044c3078ba882270d344b68b67125e044c1a98309051a395c8cb860f29961d1a1a9cb0b19960a2445e434da256428c07c8126822730cc62e8c0d21fa044c71b8ecc866b08b40b8907086630be40314329885a3a2217cc86d004909e62ac86772bee0c7c13c97a4846f164c0b885b48397260c649412d825a311a0c9c1c10f5905ae0e08bf2825b1fec659405580aa2f2c3758bf080ab1bb43778dbe804b203401282ad00a9049e9e38eac80ab1b3c2dd402582d6015407c812d004a049c66a823705f2081c0e5819310a60ca20c9c025024e015407c844d02d604b411b82f90396081c66a8193065323c449341cb953e32f20c9d07f0cce081c66a8193020a03fc449863104561ecc39881cb050e0ca46b08e5f232d0ca614381f51ca2461a18bc28708e10be603188532a4a135417c85f90ce2189a17cc91305f21ec43228d4a85f31c2442887f706520be43038b4285f3191c3248d4c846f5d9c093c025025a05ac226805501f2049c0ee8063062e0be47b494190a260e5415c833128320c5c031820705ae0a1c11b4331a282435c1988b63168e0dfc59043318c7a0a1c1248bf718b2261c198431780c624bc6598b95198a326c6068c93069a332a17cc0632b26081c07c82d7050e506411b42d780c624bc59f86d9075d08de49782370db201848cb8bcb061230ca11bcd8f18562f045f1914683bb214c4124127824e08dc0ee89d28593081c4a086d9139507762cb81dc846f03e409382070cfa08dc6598c9b181a324c36c8741138908de0939781046e440c8dd82f8846f049c8dd8316824f018c2cb812703bb0f6c13b94e11e01049e26a9525024e3d7c14881dd0e3a396427f88dc83bb218cad2412789aa0d4c881812706a61c240b9c84f10b21e943e383c724fe07045aa4025825a05ac2268055021235c459781cf02e600940ee8e2521763fe4323819310a60ae447881f517e6421a0c9cff9039e2cbc07c97811aa2064c7b781bb01063e620eec055089a05ac0968d7102e60094084806310a64402012d4b10212073c597816f0216040c7eb82b916e227b42df890b0d6a5e0486f83650e5e54f419a83df2e46158c39882370162312401280d314a213bc7424173aece0a440b78103021205cc031892f16ce444c7fc81dd1ed21b144f641dd81f25e04874956322c20a2c72b417382de0f840fb9378825b05ac0b9812d05ae04b40b9816b089a) (ReplayFast.packedGroup 6 0xacc34d408183c20cd4281823701020d4c5968291016e073c031846f1786457c0dd909c846f008c19a86fd053a11ec42a943103ee40e2040c80d0102008c37e83350d9a1564473854d053a07bc0fb84d500460a7437e83350d9a153404082b303df36bc8eb85be810302041a984a70046156437e829d0a4e320419a86cd11ce0f7c352873305da4b94107408180461bf419a86cd0ab2239c27183350d9a149c1a984a706a2008c2ac83c70dfa0a742ab960919020784473852b0a9a2b4423283df03de08dc04084e116410206040824315362a845588ab715a60ef439f4237878e137c678858b0d5206dc3258d73048608dc2a38a88846f1b544ab8243151208dc32495ee83df3eac2c78b2116d22d8c5988b4f03de2d1a2c7cb2712ae169c10e946308ae163a2d3cb1b161e3b8a2c7c883131a3a141118e9d030a3b1229fce810c09149e29397668a571b348b286328a4f0e3419a4503a2ca4bda205d43106690e3601186fd0d9a156447384e30b750d4e28d802306a61bf419a85030aae0a745f5840a86a7140c0f08527071a0cd41a985030aae23140f085270a9a146423c849708f63e2c1c880951fc2231a293c6772e4d140e28d8503101908de53a8a8114fe29ec11b8a608a070cd41a980230dfa1b342ac88e709c707dc15984d58d9a0a7434d8759041d0d4e1a9851a86ef0a4400b95630d7e180c1934353866a0ddc28c855706a611e41c8840b923e228a1e5c497021e160c2054377866a0d4c406433580460cd41e58503053a55bc1bb81fb00a20acc29f437780460a74281956f0dfa0f2c1bb84a1066a14ac29381cf016e135464087ab0cda0c7429c85612e0e02c47a38aef0d5214bc271452b80460a741f084e689ff02dc10e43e580461bf4911967909cd0dde011850307ca1eac18e8335079614ac2508377016e073ca9d89a902ee254a1f2c33500460a7437e86d30a0616741e5852b09424ea44d484ff2e725f0c0bb80ad07c914fe14e89a91cfe14fc16e89ea8ac73c9c087437780460cd41e585030a560a749d484a106ee15644d4812f0a7f0a7437e82b31e16400a295c023053a140c37e86d307960cd40f084a10a4e14ac64087ab063a14e4b838f408a7313bc2b5828f0146277a295d525016e33542ce8d5d052213fcb9c85391f5614ac0318b0b03761db2295c52b114114e6046808b00364e7a295c8b714964e3c52145278796008c25093ad0a060cd42ac917307be148c3d582cb151a0872291c54d09fd140e19a880c87970f2c28c44ff802e1eec301912e89ef014466744ef81325672273c023275a0b2c40c43e98dfa4a2c17643cb8a360cd401186fd053a1294b1893ad07960b2c911881907c31764b3c43cb8796155c9ac85e30cda0c5a1e5c0230dfa0a7494983350da60f2c2d392e50a9a430418b43cb80461bf42a683a907960a4219ac023053a1bf436982350b3645441f08023053a1bf436983350942165c11a84e70b6e07e44fd894b11663204277828f0196034c20983e889df073c35582eb0a7d139e011829d046a1bf419a83e10942135464080b7039e139c2b0960907520a3c0698439002e19a463a8a9b03863472273c02319022b441d4828f09c7032c4a944d5816e1136148821c87c30cd4011829d0dfa1b4c2cd823509420f84221d67907fb5acc39a43e18b2e008c2a686fd053a0f842db89fb129622cc6da953b07d3018c74c43e18046156418b8c8107520f7eb6d93331322162a1e3cafb1402162a19ac023053a1bf4369859b046a454428d854d06690e360938518866b008c14e86fd0da60cd42db84a50a310cd618b83352db60ea219ac0230dfa0a742ab85c10da616642cb90c1289a32042ac817b0162115c355933302bd07be375837f1ec507860f080230dfa448a0f0d0b700461bf414e83350d9a07bc0f091d523ca02ac84b41ef80460cd41c683c703de5d9c1eec52b1d1107be64088530cce45940f743c780461bf41e3883b0797199c85e43c7a16e0c5a1c6c02328620cd21a9c6cd0b7e125c28c43358dfa5d54bad867f10310cc628193c08653043c4a593290762043a18fc45922b50c665b48b0b16d61c64b8e431785220ea217ecb69168e27f459f42f9a2be333416bd15f06310946128962d2b6d0b2636c905f1cb9072e07f8105006905ce76c91b082d7470499a415180920a5a096c6f90cee1cd41949794804b45645764023804a15740118173004a0544031812d1182279429186090a0d04b60a88025004627942a986fb00c6072c36c812d2ada255c1ee83cb0c7a0b240b58b952b7607046e5416b8db255b414d816b045a18f4ab686892dee3262164c63d0db2138c606416b8c96414c39a4023804a1574012817302d6159c2a987ab00460bdc18f8bd104e6271c28e8e9e82d7008c0b980250df6054403181cb0aa6073c09682c900c62e1c17b8ad10f6605aa164c2f7181a29bc17c81c101f608445eb8ffa82a305cc1648024804705cc01285530046157416b4023813e02840a88f891466018c17b831f12f624f448b802311690b5e0b98f4105ad0bee6068fd3188d0b5e01284750df65cb40b98ad10aa60bdc0e787b30592018c16b812d05f205ae0e7816b20c24254721817105f60bf46f088f5169d0be66068c551706070468042c98df645144f1866719f509e66ed8acd1b3640ec6fa4173804a)))) (q (q (ReplayFast.packedGroup 6 0x3a04085812702d604b4183806320fa13a44ab8112825b1bf426282ec824f008c04089a90ace320414c8f890cce3d1c7d3409f8102157404f80b7816e2032089c2fb0be209e205bc081004603d404680b70aa6044c4e38463004602042ae85651902049c3e98455051e0872093d2790439044e04080b70aa6073c2b3855d02f602342e0944d138e254a05bc08d016d042e2a9808081eb5d9c040855d01ea027e011808102b60a747e8809f1c3103d6040808d0aa602dc4e3844c816f02042a9851c813f1bf47f3812902f60c74176408d81021574011829d28be02342b3817b1fce008c640829d276e0fa43998093993a1a92046c08108ea008c14e945f062e079404681fb06d258ea046c08108ea008c14e945f0b6e1292040c0810572008c0468c810102024c5eb809f041e19b41fd409f81ea024c011851701021bf414e84ff2642049a049c023011a320404086fd053a040c085809313da0ad41b08e7f13d642dc18e82dd013e02dc7618538816f008c14e86fd056a320471984770a71027e011829d0dfa0d847fb8035041207ac91183cb16e25c8c72240938102042c0818023011a320437e829d0126285c04f87ab0cda0c94a62831d016e08241658b0d238a02542b5828f136a1aa41b9810f17d6137c2c18988813f0204011829d0dfa02340498a17181e040c64080b7041e00ac01992230932126c10c8113025a0c1c04f412d853a0ad44f54113990215642ab8cf10ac502de011829d0dfa020408182b52d35027e4ab8d5d00c6558c35f83f70dae073c7e982fb16162fcc65381f502e2416a049c10b02062b941f9408d81020ae401186fd0102023411b8093047e0a7409680f9013e02dc0318206816f02dc28b8b5b0522018c49782fd0226359c0fa82d72199027e2a68081004615649d78093053a1bf40468237025a08fc5ad81e10c2a3dac8da85d92bee0c1c04f412d9ed6167473b94c281eb008c0968080813f33541488063170e027a049c093046e023404080f905225e0485b979b165a03d4011829d046e0204046823c847f165477f85be8127008c11b8081011a2f5c07c86fd053a0a44bc080932f362cb411e80f58a2e02dc07a423d9ed615348da82350a45024e11c91e5012508de04082b9004602040468bd722a20786011829101020234096851709fd04b637e829d0ab2049e4798d0a8127024c17640f5aa4a3eac03182fc813f0c9c1348318812702ac479408d8102042c01186fd053a03d40468093013e049c09686cd03c20adc60841e180461bf414e8081013e0c9404681271d86078411b80f5025a126c3668ec72e122c320f0c86d013d04b6011829d093e55bc7cd412780460a74040809f064a024c04686fd03c21b3423b812d046e049c1048ec7056e1a6a093c127161908de605823d237a02ac79041e1813e024c04680230102042c08186fd053a1b4cab785eb0b3a08fc093409faece024e011808d039e03d40408103053a08dc0f08325046a11dc24d809304860adc362809f025e1cbc44a8881115a22744b38888848702040818023053a03d411b81e1046a126ca564237aefe418c7658b2a83c30204085810300461bf414e81e115ca285a0f0c0810206008c37e829d03c21b4c23c8237056e1b144b4869a846f0204011829d0dfa07843698cdf0b7d0786040810b02060782046c8a30102040c011829d011a0c942a6823519be52b40aac15b0d89023604080f50ab2040c097854d02aa023466f847906510236046802282ab020401186fd0ab20a74081812f0a9a042c11b86cd19be11e404981550b820adc914869a81275efc3628092846f008c37e829d0da607860ad8fd681eb03d428d412782de01dc1bb40f580460a74040849901ea08d445140f58102040c0118559025e1264046c6fd053a0ad4719408181020d4c19a86cd03c2008c0469723214203d43d5831d1e52247a07ac80d00460cd4366808d19021bf414e8243081502364518335010208dc04694c5071a08dc04681e1066a1b340409799024e008ca6281f9138e073c1a986fd053a0d3407a80f1223a254c04382eb013a2fac59d801715350d360f083350d9a020411b9799024e0d3211bd767011a020419a86cd0b7608dc1c6d28513dd08de19a86cd010216ec0fc808d046e02dc1a9834d01ea0e342778086871b073c4a9434d866634a211bc08106a6129c1b3880c811b0cd41a98081004615342ac855703c21b34046979922e627fc4518127046e0cce014802d090d08de2298f751a1a162a046c335071a2032040c33501020d4c36680230dfa0a7404682370cda05e41a68333039e02dc1e384e72a76254a1e3c66d0f1a5392199c3350a9a14fc199434d810208dc0468353094e58e4199c66d066a139c807423791460236040808d03df19b458a8f40811b07bc04680b7039e02041a98335298a54ec11b89ef00ee254a11bc1e101025e6c4ab81ef011a0a44a62953b165a018c3dd834d0665023619a8855011a11dc23d817d03de073c1a986b512a507be19a80810d9a1534462823703de2a34a9d829106a6153456883c70f760b5c80a8fc3030a41d21e3c1e101025e6c03141ef80461bf414e81ee846f0204462855706a60cd423c847b046e1b1404a8fce846f5314040c80d066a0204205815b13dd020619a86cd00461bf414e8237010232040f78243a826) (q (ReplayFast.packedGroup 6 0x160c37885151a0e0d9c4db845906db3d5c7b083a882bf057c0c9c2b30b81057e17b86f11d4e4dc40af85152b1e341c1b6849d0da626dc2cd85971fae393c07b816d039e0e9c0c98669089b06f40dd8c6a832729445488a730326298a1d3c3a7039e19a42fe8ffe874f073c03389230cd217f410d865b160e3b820afc2f70de23a9c28582b50b0a153424395cb23ae464413184830d564a2493c815e8173262c22683a70171120e17b8ea70a160ad42a6848705ee1bc424144879a522b4415082b3286203da241d5cb23ae098c18b41a78162462c0d3875a88f31bdc388446f9f9239e41d08fc6847b406c74883a12031020611e90d280f35b6c03c897b147224f4471846f06160202237c9d7145908de53e8ac915750136237804d03ee08dc70c446f853a0aec0fb81f9046e1d82231c287241d11865908453850e2c5a0f5c6c703d511367d1906b1f463e3c7f742378d9a16643818ea9046e00d2225d3212d8a15ca1b9d64706e5110e37b8e828867196431e8b248853192c102c5970409102e7a3841287fb0d8c1b58ea8864b24f40118a3912f65f74185832511c50fee22887d287ef040c81b43f386160ca40b88fba87d31c043bc43e58a82151459c417382e60ddc9d781770036168a1eac09d07aa112c0ea43e18e3a1c6453541ab835606cc1bb43cb8dae18fc1e543df8e2e30b21eec71724d50f664998e6e87971bac3288b24878f46fc78c8410875f237c6fd8f4b1a710e6623b856123510e3610282771666355c0d78d5a86ef11dcad4410d821a4eb21b9d24f03a903d607a9770803300644d14369815602b43474361811a20321a9c3db13290d364ed862c866b0f6401a43338a1a162a194c1711e710c9e29d85411b990c96b6d8a0a80bf005c02f431f8456524218ec30f10c10c66bdf843285fb12a437042fb88f2258a16ed54500450b6e373869285af1904a1b42c980ae22ba152cfd922090a663738ef284f31c047c34269833a377a121c0af0cf501de03b8f70847f1b9c4b5423d9dca0e8486a4237825238ca117c64b2ca108663248d5282271fdc089420f815e48920f8c20905d907ae3668f9c83cb5e249c48a09068231320b9c47702e62dc20f0c4b30b15077638195c92785071e333972682e74d14ad4416b8ffa14d41bf8838825b07046314127838e0724335411587b60814551868d08520752089c6bd1045042e1048ec72a8e4fd4091939680bf02dc02f410789ba488207ad1bf045d02de9bc8062813f19942ce86a5092254bc67e408d8b3a18d2040c2872215008e04681ef0102008c04f808d0aca049443482ef13ca320414e82db0dfa321494794631c6607ac23e972328da198c05b845515dd02de011808105de023404f89e510d2321414e81250dfa38cc94781eb2e4611f42a986631af6255c03186bf1aba3354425882d020e17c45b1409f811a07bc4068023053a023404f81f703f21bf404082ef1902504c1529038813f023401180811902027c05b8023114e03fc08487b905de1bf414e82e902a6042c0ee90dd01ea3f5c0f884848217008c37e829d1b5e3f5c07ad6db1362087204fc0810046027c2a68112813f008c04082ef053a229c08487b9011a1bf417481531bd65bea046c081021602340118869024a154c10482ef053a027c08a81fb020a014444381631db2535407a810e822b008c14e810b01020234434809f05de04942a982090b3e229c0e58a3302d2008c14e859f10d2082445381cb012a03fc3dc91c50aa60934087846101eb30bc035409f80460a740858081011a21a485b979b024a154c17789e5046a5314232847d0c76255c6bd891b14662bfc0b184cf01f23b044e68951139226fc4c286d51fe50236093802301020bbc37e809f011a333c082805101ea059c80182dd07321cd2046c127013e008c0858209011a0a740fc815b166903d608580230dfa0204093808d01ea153428940f582123abc1d793ca811b049c15c8127013e042c01180810dfa0a7409685d90ba6176c33b960f01ea14fc04f810b00460a740408127025a176437e82ef0ba6176c33b960f01ea0ccc4ab84650d02082c85b829105b605ec2dc808d06a2048473e8f7b02c6133c18381b716fe4b1c08a87d31af62cb4a10801717860c9c16b8c2b05923c2207ac47b08f203d4667804900a21044253850d063d03d636285b91e1a26dc07a412d85de206416e816702c616140b9408d8b2a02342dc41278102042c01188a702120bbc14e87b901fe228c37e82350b2a36bc2df83dd2656153486e92851d8e2cd2085c0230102042c4348c852de207ac515410b82165d9a089c8a702121bf408982dd0e6a59e4818922282270bbc14e8f7b1c6640c4b59410b813e008c14e808105de0b6c37e810b245207dca0981f91ef659e405080af02421b147eb913f09061b4a085c0230102027c45387b901fe16ec0f58fd70142083a07ac0a3012a312c463409f8046020414882ef285d02362db8e94810302340f788a3004602344238080811b020401186fd011a027ca099229014202ac640855d02f65d9c14e8fd11c3204a494e8fe6813f027c40640b78cc6083a04fc023013e023437e80b717ae110a05bd43107c9027e046808100461bf414e945f08ea07ac1f083fc811b023415c808d056a24a2046c08d0046020437e829d01ea02dc2ae809f19aa) (ReplayFast.packedGroup 6 0xc5618a89930de2008a18ad4e32bad0bae6978d3d0cb234d20f4c1370cb606f4656413d804607a4a4782f505aa008ca4782f510da07bca62800307c21bc438684cf1dfa043c81a813c83d307bca628023026e1bc43868c3903d2043c1488e8f0c12183c2318cba85ab245400141e983d2073a14fd47726521a8a121c22d1eca4d8c8bb42378d820c7c35b4223a5ee090c8ea420d9c822bec71541ab88ce1b9429e84d11cde0f64937887110e621d43fb880110422714257857b008a216c1c087688327292c1168a6e82fb132426191c082ef105c1f7886e82eb0e6c6d64147807a01a4bd980bd2121045608a817514790506759895b02823cec0a38ea08283256c0a08e8a82eb0a341438a48822b0a241438a8281eb088c78a82272191000e1598002814f0aa437989f502ee0b5475180af17d5000e08a94c5014e0bdc18a82b5022a0a9c3798003092e03d45f585dd2d8a0ea207ac003092e1bcc369874501ea0a440ba83a90ba60a7a0bac29107521f8405580af0ae104f6304823681eb1bcc36985a10b3a03d43a29575041a073c3348609195503d63a281cf0262043c4bf81ab064214d407a829104463a3c09e8a7281eb55d410685e3075219bc990857080071d140e786f327961294098847b02fa1e341ad806b003a0bac00140a7854e0bdc08a82b5062a03d405385150de605d41b7821125f2012c78c85851faa2b0a0bac2f7022a0c5407a80a70a2a1bcc3c6858300d503d637985c10ce62b6c106827f015e4d649d040a7854e0ad408783150a2a0bdc08a86f3014e084497c804b0b0a14d41908fd50589029e7538e7b01520bdc18a81150de6029c0ba85c501ea298c54c8a511516151450d40f58522043c29a83210a2a03d42c4819281eb0a440878535064203d40c9c223032503d608781750b8a39ec05481b713e22e2494c8beb0ada16bcb51835308261a2c96294830bc5029e08785351cf602a417b81150de603d44bf80a7151628fc53985452a69029e15a810f0a6a0c8418a851505ee045437980a70b1228bc22b9575051e088c74740a7856a043c29a8321022a1a8c35592892db64b24990828f24f2102cb2382c50a5a14bc2ec80a70cd206ec631436d876228bc4a54251850e094218ac2f725a6045214fcbd123f5088e11282291dcd064e84d904b027e3c520bbc6d3163a56220bac0a914e631b46398c6518ce18fc3c7411582b60acc08a415fa15642bc1d08eda8263043c2b4411583260bdc08a815f04460c543858131056a0dcc24b972d02ee0a7c201836d06ee15a4be181752dbd0ddeb96813303fb4c841d44177ae8258040bb837704660e640fe437786ee15a21b9c2b502620bdc1118193022a4f2cbce836d0ad105ce3508f9e82630bdc18a870b0446064c098811502be0dcc797806b092e5cb40b9829f0d561a8c94486d3051e5d6c93c95ad0c4a0e9a0b9cf2f00d6073cba0944d02e608cc1cc8ad1017105ce03597410ad25f0c9f3889702e50dce155898113f601aa18ac193056a129c17b958f0941088e0c982f7056a1d1210ec2b5094d07f6277967a832704c417b811502be087428a8f2f03fa064c108843908061c34a6086c92f8615a20c9c515032507f60af8131043a14540fe421d82620bdc08a815f043a1c2c1538f2f04461144856806b15b6009c4ff8d4284470dbc2c1937100d50876098811502be4dc40fe8451087107f69b8836f129504f60548a93202e2a42098c2b503fa057c08782f7022a08741b78211026204f428a80271b5104f611181cf027a1312111d3ab08a227c45c487d12592103c89c86a906e60f6c347421d82be043c15a81fd05ee563c3a284a10e165cb41d49321205507f608a815f03fa0bdc15a83970a2a5e741d4821d27224c94674421d821e14d419083a9259219a499081330b5e0c54111821d0376460c7554397821e1d149e58568843b088411390b483fb057c0878115056a129c0fe83972f3a08720fec10f064214d40e78d6f03fa43648a490a9195616cc0fa822303762bf21cbce6b275633a40d4854b19d5087673d85af062a088c10e8ea70279088e087853501522a4c54e8a51152a29cc2e48a62843b02a45c491f1044608745888b1309ae28fa111c1b7171247c410e95ef14ed04560af82230229084600d8f4c83d31614a604115822a1264159815f05ee0ad43a281cf021e0c8414883a90426084404d80ab003a00bc043817703d1045615981148447183c2fe86091bfd07a60878535058904560af8115056a0bdc3858223072e0c5c0f489fb06420e7c2fe8838872f116418b4223821e14d419083170426084404d80ab171200740178177010e0b1208ac15f056a0acc08a82f683270e5c1d84115894e530438686c70db64dc4148894b1cf6088c2e28535032629e48c0856d022a16ba0c9c3210a6a43641138f3482bf0bdc243819302be135438584df056614549bc8583070d137e2858d0706ce26dc9bc83872c025b7a26ac2f705664ee2262ca3f153a2944aef8a72890f064c24382f70e160a44262849985661262262cd07092e26dcb9683a8890f0acc17b815f03260ad4243849985221692243d3890e8a15a2241c09b26190e1e35193130d55088e1c38321113614d489490db04463cda0afc2f708b2057ca60413d9d6629dc4ad81bb027911667878b2923f5057e0c982f702be))) (q (ReplayFast.packedGroup 6 0x26c06790f30ba605140c4d08f1c6a14e20a2cfb11dea158487b8419099e16940598e55036e0514209840d0eae1f7c3f8818921e212dc222818307da0fc483784efaeb243d225bc56121ee15d4277851f096e0fc487a852f0b9112de04c8187198e16ca0c4cf5d0e9a1f2c3a587cf006e10641fc933b155e061c22380970312190c0304413895212f45e49040881b423c2b18ef4819f033c1eacfb1019650ba067c09d1e2e43c425c85a50ac243dc05983f9081a4394067908f1dea12dc1ea90fb082652c4b0490f50e5a1f6434891a087ab106c1ea4413a1e2158487b83f900fa169405985d1082643d420b84450aea13bc29685c9830641ba25bd08f0fe21d3c2e483fc8827104c8b2440d8ac243dc04e84b90b4a0a1434e937117d60afc2eb86a687cb033c29c417fa0de147c0bf9040828b00dc0db85a50ac243dc04c809524a21d3c7ae8e1d026e38a40a283e521f2403407288f309521c0c25b8aaf081a43c419b804f093a287408645d3819614e22e4d08f006e169404c8f5d1c3a04dc71490f9098223ca2dad1bf21e916ce80685a7848243d22d2c56121ee0efc77a437786ee085a1d2c3a521e5168e77a83ad21e509161dc90f08483060c8b5906e80832104020824521660904871458f8b52043a2b6d3af20dd15ae83780d725d5159e02786608ac704dc7148145097a267c806456181a614e66bc90e4892741bc9a39040885312f482043fd830e40321f2d08f1dea38a40a292d520190f3e0e08aa4817f1fb43c480bf0aee0714146889884f31bdc3869575210a130413c420783665b7a053c3e5040e029c2ff85df1f2a478c43b87c7014e17fc103857f0bbd06c6159943a814f081c6bd80230de20ff40d883cf135a15742ca94c5014e1c3a1fec3fd0c0623f21fec9a51e8226b41e7c2070bbe3e541f297c705ff0a1c81342578dee44142ca836b07fa1b4c24286631e89081eb0d820684971bdcaa188aa840f005c10340f793e22e247c0918b01ed09260b081ce846f315429c8b6304961ef48be87bf0f3609248aa8d63046e331418581f5050e19240418e011566094c356822b045a1ca42e78e0a849733145798b6284932d8c11b81f3198a0c2c38e8af303ea1efc3de8e010f5e45f44f68d9b20ca092431e93c905fe382c0b886bb1bb610a43944237998a0c2c5b1856115e60a1c3df87bd0f361ebc8be8f651c1608dc4a68d630ac637d412b86471c02165c125824f04565c9c13b864b1bb656340b88fbc84972d8c6628561050e2bcc3df87bd22fa1ebc185879b1eca382c11b85631bea095c3238e010e4225346b187f700fa092c67493c905fe0d441b381850d86124a12bc79b129a358c414871d20ca095c6cd807d19d20d441b383cf1c01158e6628b63050e2bcc3df879b129a358c7b28e0b0f7a45f41858541060232545d58ddb1b7e14fc700430182e20c022b0cb63198a0a1c57987bf0f363d9470587bd22fa0c2c3928a251c1a0a448b186430456095c03e97670b2e5c9c97b864b25c25634a748fa9138638645f8455783e6170229fc59707b611f44b0422fa8aa08bc59245398046383a295c30b04a1149e38b955e8a470d44bb98ade8a2f1bb43728bfc8a1b53fc73745038a5e5cd227fc427182913a624b837486fb06f41be44e180e24c421eac695088d0e6e0168fcd10250c76084839b20790afe63982bf1a360bcc69c80231a76005c7698ba6857f0bcc69c8c73004634ec1ea8017114659a45d3831d0a8a0afca658cf287ab0bcc69c80231a761b74639801700c6228cb348ba70b2e0c3c58f8649050e3384ac6846907aa192cad784d783ce5c9a179cc7305e634ec26b830b1839135e26b8a9909c232fc63982f31a760f8439588770f8e56dc58f44e185e634ec5d38c7309c20f8427487bd22fa55da274c2f318e634ec60e8af3163d138626b8a9909c221e226bc4d705e60c8414882f31a7631cc26b8ba7061e138488f8287163d135e639813709c20bcc69d8b1f05220a1c60e84d71a36070c84c90c523b5139e37482c32cde188a271c5950de6562475180af04fe0e449d044e185e634ec1788ba70dd231cc187847b0dea0bd454c870d1dfa24542678cf31a36070c29e899685e730741798ba709c62c7a179c2f309c22a62271cc73050e441c813822d1a5a34cc231c67708c50bce179948e89c3135c68d81bd026e0bc463981cf163e0a44abc44dfae36325226bc4df09ae33ca26fc77b1a76415c54c82f118e650cc1f09443037636f226bc2f10885102e00b8d2687c3319c2058cff16260a1c1f08b9b204e304a26ac4af09770bc423d44afa91e008a252c63d0e7912663798487ac360e7a23dc2f50005102e1f0840b0de60e7a231c5bd021d102e68280630b3a183431a8d0287c3586c00b8d04874f47349d0439fa912000c387439b8d92240a1ccc463073107c636886c903e10e6665d828916090e5e1438b4c862b34f463a830b183d054618a86a31b0210bc2dc94710d5616ec0a893cd00f639d42dd85b90b1614bc24e82b313810c5618a837287034fe435243799e3e088487743778da64704079900686e7544c4f98d64862b4c5c9bc805100f60d042cb8373062a0de4b6f916506ee12ec8264379892233c21bbc423262e51c42cb888f06f24e221b9c423262e51c42a7960086a70d4c114822121cd0d4e78a821f1ded) (q (ReplayFast.packedGroup 6 0x1654a5f80eb0de650646a740c3867e5aba04bc15b009e4a6c19f80439a520dc201bc00d018643dc04b90f9031200dc021410189524bca01bc03721e6052c19f80c321ee3bd4060809721f205148208189001a00042bb908f086206a41c884a910f641bc4ea91c70ea23d74bb08fb1216601d40be81010399052e77a80c321ee025c87c803721e605148208189091200348788a092f661d2c3b381a30aee052c84784a902dd068e00697b30ea61fcc3a8880909f205dc25485b483130ef477a4145812e00dc879933d1412473a021c109152100de04b90f9018643dc000818900860514254809721f2030c87b90411dea00349058037238e423c0b7c9d5034641ba021c1450952030c87b8419001a00040b781ad2082157c2ad80b104b23bd40608bbd008506b604b90f9018643dc0008189831215dc84781a9029e074a0c4c1450952025c87c80c321ee0e8c244800d09f220249058ef4828b025c87c80c321ee0e8c1f081090289052e2bb908f086246c2079c00d1eba1d4c3f980f3095641048ba908f0306321c83783f10a0643d2079c00d1eba1d44404874b0ece04d427c90f50aee423c8ba850301e641020a2c4ab133e410204bc0c321ee025c1f68144828f43cc19d85b4812f030c87b849d21e2051c244800d1dea00f4bd9874d0f96025c1ae90f306760526bc790f4828f0ecc77a4145893a43c4000814387f2283c7d8411d9c065b7a061c0c301930004b3d40c381860bec06490f3084a0474027849b06ce472c9718928823b127c36486d108ea28ba064c0c305f643e408e90f1093e282423a80c8823b030c87c800d0812100c1b38fb121ea047477a83ab026a043c2548206826b0eac067411d880643d41b380c321f20fb4820811d07563bd208ec4ab001a043cb9590b10faa147c213856f238e06bc079c9d520dd033e95a8f5c81870fb4244849d0212073c8788ef5211e0ee406140c9a33243cc1ce83e1095641040d99624818702f401e800d00d21d2c3a687670f96025c1ae90f3066e00442128391095213044269040801b14e409b800d2592423a05fc41b1e9e43ea006c00d1de9026600082b9051e085a006c1b70296103487c400187aa000487885a50ac20f940068ef5028e1d2c3e4908f019e43dc04c8183016641bc87a80f3244e147c32e400180023bd2009c19b033243bc669904080030f9484780010ac243dc04e80c92082004c87c803726b243ca059c187048100de2558bc880270f9484780c9208206640068057019e158487b80b31e2e43cc20c81450196439405f874f04b6438c0f6803700e601bc87a906f01e6004a01bc0cf07ca423c78b90f3028a032c8728057019241040cc856121ee1064059800d017e1d3c12d90e300021b4401b90ef01aa43ec7bb81ad15e102fe06785a5016601a410b8039017d00de1f2908f1e2e43cc0a280cb21ca158487b8419001a015c061874b006d03260678001013203bc14e8134801b0f9400080cf0d9e1b2c04c813711ce38a2000c0cf0ac243dc254800d21e2000477a97b30e961d4c3e787670f921fcc55790f30972132c87c9041023a2754877906f2f6a03cc80680c9211e068c28f852f0cba43d2064c57702ee4bac87a404390f641ba000c137001a43c4067856121ee3bd406490f30832050c07784bd263a43e416c804321de00047d841439dea032409b80cf0d961b4426692c31c51032625c84cb02850036254856121ee003420c841721e643d478b84cb20823bd40a1809d013602540c48ef5006e1d2c3b3884d13aa15aa01bcef50b4a3d741ea400d8952033c2b090f7001a00dc87c84b9097a43cc82081491dea482c8e380c8829304dc0678ef5027640340748566806f003406784cf1dea00dc0a581430292423c16c8791201900de00684a9019e16942b090f71dea00dc8478577038a410416c84cb21e6482c40484fd0e0a008c91741c58ac243dc01b908f0aee0c1c25485a50166394c72a8199023a1dc492487f310161e2c44c844509f2071432085432e39047601b908f0952033c08e89d5057a4d7483740378952033c2d2809d0132026c6868fb11eba1d2c3b38037208203264ea81ad20dd00de06782d901de4c740e48a34801b12a406786cf0d961b442d2809d0136025487780011f6200dc8478e351dea439412f800d21f203240cf81a120de410426590f303c63d743a587cf2e560ddc87a41e382924cfc80640c99dea015c03680cf0b4a02cc3ed874b042e3d740a480bf85624032006d0ef012a027404d8037211e38d4872825f00023ec477a805700da12a406785a5016612e425e90f320820684006876302761f5c10b900d2e56078c074900721e900de8778ef5033600047d8806d095216942b090f70166015c01b841321f2158c70e874b0ece1f6c18681832812124a000c5a50ac243dc05980cb01923bd4872908f0656066c20990f90ac6000405f44138972104c87945638aee052c9318e1c817f052c02b819b018602fa067c0cf07a913be20b90f4819f025404e809b03123bd401b80cf21f216942b090f70aee38743a987f3030641bc2b190f10b1e0fb41f884ee8b1f16942b090f7016602640c38445201a105c2d345639dea033c87c80370b4a38743a987f30ac243dc2bb809902ee061c2d9424184824032296c1830a3e044483744b78b1e0d7a067c095013a) (ReplayFast.packedGroup 6 0x3f2003c001006e43c4020904101ca004404b90f3084a010482080e5000e0e448e584c702b628744944007800e03a401b809721e60d2424f801f008241048d5802d01ca1c5403b93ab1fbe228a03bc0e9000e1c5401b90f121f2025c8798349093e3bd41db834721ea0d2c2128001141e11747d885b90a460fd43038cda8083025c879800d008200c4073906f00ee030c3a587670202275203bc03721e203a41da90f8808321ec8378041211e000406a4041806e43c400380010b0e004687b80771dea0104008403d807a387204bc001002203a487c803721e20e74003809721ee02cc82084ab07c215242aa858702220382059c0b5006e01f40598410816b03a487c803721e20e740068001141e3ec405a90f507ea033c8208ef51eba04d43a584a90f9245d4663908f036614b2067c0b521ea10740008a0f1f6200dc87883f501d243e41ce800d09564c0c85887d50a3e471c4ea8c0f20dd02d60008a0f1f62025c87b80070b0e423c0c180b48167025c87b80070b0e06cc059908e816b5e5c8374097806e43c420c80cf1de900de07490f9000e003404b90f3006e43dc94f8fb1016a43d477a8135095641042c381b3211e060c2b640b5812e43cc07490f91dea0eac01b90f71dea0d04201929f1f62025c879800d1eba1d4440480b50912566a05ac0e921f2001c2ba800d2ea213e482084a901ca45d497580e0806f025c8798037016a1fc201bc09721e600dc06b80e921f20e8c20c80070aea3bd4060844507da566a070d06f0306423a06bc0e921f20e8c20c834121ea02d43f88ef5000e15d4060814301d6111205ac0e921f20e8c006874f1dea3d74082403781d2000401b803106820bec87a93571f620fc40208ef4806f122487980e921f20e8c0068001016a3bd401b80c101d243e41d18419000e15d40a184451f620fb407940b5891243cc07490f9074610640038575001a12a427c8805100e1f3c3f8972b21ea1524216973528e60fb47d880bb0889025e77a80d701d2001c05a90f70d0a50cc04b849b01c21144bbf88a281c3035c04b849b233a1a1437f804f2542056c15240b581c23ec406b833f000e01041f683f121ea10ac8cf85490721010600680e921f20ef47ae87530fe61d343aa80b5000e15d4222841b082e43ec87a92eb00f6010483790e5030602fc84740d7867e003406b80e501ce4104837819d025a3ec408081190ee21fcc77a8143a53e43dc0008a0f01d243e4003857501820ef408e412d867e039482080e720de067406b80e921f200340808119238e1d4477a83c11eb903a609680e1028643c4027849d067e025c94d959b01d20f1cbe58595297d050e00381430b0643da0a1c12d1dea033c20b8148825b00040038ef50aea0034879812d21ee3cfc20c80c1019e43c424e814307da111401bc7f10e9e00da0a1c0cf21e203040038575001a00049ab959b1f620d047ae90f50ea60fc470b412d8b06001a067c0070aea0034067411d87da101c2778444820b03847d840c39dea00347ae80c281d70fc47d840e1800248c2067d7b30ea61fcc06740d583060042067c07710dd032600080d504be43ec67390ee81873ec4a179259125101de00083ed028500de7ae8011a4623ec2003c0370186001c847815d2bce0042003cef5000e43c406483b900ed032600390f100020fb45078fb107f2032487b4077818600344dc81532082004428483e1291e01dc0968cd880ef001c87884a900ee0ce40a34077806e030c2548515020a003477a800721e200f405e80690e9a1f2c3a584cf014e03e41ae8467091e1fd43ff80cf01c241bc03b90f30952133caa5937502f21b6c2e8890681c31d9c91f86ef2a95033e01b80c30a2a003477a800721e200f405e80690e961f2400885e70a3e331c79590f50ed60f5c83781cb00de03840eb82c8819300041f683f52c02120c81190f48023030c267800721e200dc00685130a3a46b42548153211e3bd482080bd007a032403480110e961d9c4ea841301f2181c63a818d1a39032677a80070489004601e80bd0952003400080690e961d343b387cb109a00441af83ed082659ec87b40c3806e030c87c89c72832000443480232b663144ad895bd061e43bc97f828721c9030e87c800721e200dc8d38fc51ade033c87b85690a3e003477a97b30e961f2432e90f5085a59b4b408570800f032401b800721f250646b780c321e6033c87b83a307c212ac820814f08f24002067d1a7084e5b7cb3696808193001c01b85150a2603240678403291e1c3c364811d0bcd033e01b800701863cfc87b80cf0a25032601b80070a26030c06490f71e7e033e04c82f3291e1a7434a90e521f609d421a8a190de64bd204cc6a3004e523c21a943b2519001e06190f30952001c77a80cf01d605740a9908f20822f2487b8483013103ae003890b019f12a406190f31dea03ac87b8ef5001a10247d8840321ea0eb406740eb800e03ac209908e81d7003406190f30952482c8e3816e800f12a406190f321f23bd40a283ed01d6471c0a590f7000e423c0b7c04f006e0034000940720de27548d59040800f10641d58c870fe249443a78383000e38720a5c00d0812100c7d8813521e9051606190f3006e0034000959b068243d409a93571f6103ae3a8800d0756482c7ae90f708123ec2061c04f006e4a6c04b80e90186))))) (q (q (q (ReplayFast.packedGroup 6 0x3e02008c03d21e6001487a8007201a003400890f71dea3cfc01c80c10175004601e90f30012423c00290f5000e403400680110aea162487c8ef5026a0eac7d8972b253e1f54878880927b5004601e8009211e00440d2800521ea43cc19e8007201a003400081cd1dea055c01c90f9026a0eac7d8972b01224a7c3ea87cb21e22024b94848b07da13eca91805e807b00248478011034a00040e890f3007a43e4004908f000a43d420e85750b0e43dc1d18ef50012423c00290f5000e40340068039018200dc03490f10ea61fcc22283ed07e23cc47d8403d895200248478011000e00041338157005203c407780f680234104879800521ea001c806800d1dea00e400885a300ae5caa008c0451dea004482090f3095212ac87c83ad0012423c2c281a9000e403401c800521ea43cc19e841d001a00f487b80c100d21d2c3a987cf0f921fccba78cc70712016c223403da1e60024847800521ea00348d9803d0a3e10246638fb10fbe1d3c7ae4045800e403477a80390022410400290f521e60cf420e8009211e0034878944b008a12a425581a921f2161403a90f723665b7c28f8cc70fbe1f3425b40758012423c0d4800521ea107400697b301821d2c3a9902d0f921fcc5d6865d0fb2016e326851f2bf643ea01ec009211e000401e40118012423c00083ed002200f487b4045808a4c0c02bc7d50fae471c3a9808f206500f62c3967a80230fb400290f50012423c1f883ef1f623cc48784009800a43d4003900d001243e4008841d21e600f477a80391c3a1d2c3b3805721e24cf419f904102022fb202bc009000a43d4008841721ee107c87d803d21f2001c8068ef5007238743a687cb0e961e54000848b06760d741f683f507923ec40c0807520de06bc6ad805b21c643940ed9523216500f601e90f88023002487c8011007b0f0477a4011807a43ec00890ef0336002487c800521ea01cc003900d00023bd401c80bd00ae099404b8d5a80af015c03b403d800e403401e80b280834cf4820403d807a43c400490f901123bd41de804081130044877826d0336002487c800521ea01cc003900d1dea015c01c80bd00ef48cc70e4041a53e43da01ec01121de09b40cd800921f2001487a80731dea004e02b83b7017a48cc01e4011801243e400290f5000e403400081b50022109c6ec90e3002643c4022848b06763bd402b83b7017a00f43a5874d0e9e1f243e5835d07ea3ec403a8ce721f613844358197033205fa009c007201a004494f80b28023002487c800521ea001c806800d000243dc00880c50aee3ec477a8039006e0ef470e90f10ea6012c3f9811d0111002600480410b450026003900d0002030c00484270b06116c20480b280130034003900d1dea00e405e80690ea61fcc3a5874f0186010487990f700223ec402580092082066406481af00ed002606180111f62012c03a90f700120f8402090f3000a43d420e833d001a001c8068ef5007202f4034874b0f9e0e1437587530fe61d3c02e84cf00e600047298e55036603240cb8013033641bc87780ed26fa339c16f90fb2526173401a81d70e6e037406f92a508e5032603a800521ea107419e87cf070a017403980010fb6096406480b121ca10d487d865301ae111a061c0c3017a3bd2061c00521ea0104879841d067a002487880cf01861d34003900d008a00340348ef4819f43c400290f5001a15d42c190f7006e3bd2061c7cb0fba001c8068045000a43d400080c721ee109c22d83ed01860f32063c7cb0fba0fbc32e80c386be147c2d4813080130104879800521ea001c80684a9097a5cac0049040808306dc003803f097201049ba943b0972001c78b85130a364f2c8e78162807f12e4218858307224dd462b943b0a25004600383fc800b00148478007201a030c03b4009a3922fb2002c011018e3ec40028423080a39b2002d0f7007e001400440bf815643dc77a80c100ae000406790ef034250bc05f8e8714e2438a067cd45285d0016006800521e23bd4bd987530fe61d2c3e7874f0182015c01f80c71f620044000811f01aa41041338157019e0694099801b20de01bc06d819f21de10b43b7831b269d036e20c800521e201ec000925504b202c421790fb0ca609840ba90e501af0fb414b40d58832004401f800d000a43c477a97b30e9e030402b80010b0a1dac3b7906f04b201bc0ce9254807f0014878800d007e1d2cbd98ef4807f12a400290f100221f3c55784b921e500268df90f2800b0044003900d00123ec401f8187030a423c002906e819f03b41334011800e40340678fb101aa101c878840521ee030c83780db000e004480640d5819e3ec4000808a819f001c80680c3030a41ba063c1a9018e41bc297817a818f001c0c2900c818714bc56840bba56a01a205ac26f2a5d00260008008807f5e3c01f90f7080602d201fcef501760e948798007201a00fc1a084a9001a01a43a987f30852003490591c7083201ec003900d00022f244ea97b5211e41bc877876f0a06339c13983ed21f61a6487240b58846000432f40b3830e3ec2020c041067e15d487b8007201a003477a803901820e440568415077e24e40ad80010892031c34a90e5022e43ea04bc007201a06a40d7908f00ef06048374041a1e215d487b800d1dea16d401bd7b3252a05da008d0f9001a3bd4bd9874d0eca) (q (ReplayFast.packedGroup 6 0x138ca6240978dea1c3c1788c17012e02fe96586f5125602662ca910500823b5c0068363096a413204bc5fd1885021e70a830b199901d6327850c80ab16448a5403f851a236a004c0090a9a002402a80dd017e00fc01897c2807f035400480bf0a92015406e80e500ea160cb83854f0a9603a46788437072214cc9be816d013200fc50080ed010e03ac4a5408787c22c3c04380f90282059426240878b5e021c1a885c10b7207cc363870d19c62c840418097050a2492043c0e70dce021a077c141056a1cba074ca5312421a92043c47f01ce16bc04380e9050a1a943258727164a21cc36c86b30f522e6462f8cee81db015403a80090b0600fc0f240e781ce2c8a043c08715f903a60748b2315fa52cc56e40e9810e039ca599179172d039e8bc8ce4810f45e46314075801201542a585490722039404c80d5007e1aac9468285298a4414028808706e20ccc17b873b00e902fea7180be81cb015400480dd01ca5314156823481cb015400480dd013200fc073843706e614cc2c1816d01ca1b1c37b85b9046e0d4407480f9271203ae8eb97c281d303a48bc85fd19c503a62fe8b2081cb002402a803f01ce160c0f280e481cf002401f854b2519039602a803f001203741b985330a9e4d14be193471c66006c27a40dd88ee4eea05fc055007e575a05ec0fb03761dd2043c91500aa50ec96986f30a1619cc99582c700810036b6685ba801300240ad8087001a3d04969844b0b061aaa006c0870012056c01f84d5089600341b486a4810f008c004964700aa112c045815b01aa00fc352800d035e0da4a6282b305722702006d647254e2402004c0090aa600fc0ad80bd1e0d002622b805502b624540458583007e02f42a88087001216641c980bf0d8e1b3400681f30b6e252c03180da817f002448a815b017a166c805855519e2021c13a809901ba0acc41b400982b624542a9855519e200fc05e85510b7616e48ce80090d4a026449082b301b900262dd827f2d6238641598063001102f637f91050b2a531402a80bd283e5bf483940bd80a216541b893bb2b965a941cd4087810e192c58a40878c961a8c3258087013202f4990844f08ae4aac05f80dd0aa600fc15994c505d603862fe823681bb154c2c180dd0646132426589050b760ab436940dd8bc63bec11b40bf889e008c2b940bd922a1a8c7ab9321254d026601f8062810f192c352405588a201542a685591fee00fc47b405588a2015448a84bb0131015607080d5275653149ba8451007e039405e8087017e48c400f836b085a5f241f585490a9e146405b87b91fda01544ba85ad05d603745d440e581c2114401f94c5081e10b494640e181aa11447fb803f01c2103c67483d3068227fc314842d0b6e01442a78901251a5a347f8806312ea0ae416240e188a2496435540df845a14aa06ac5870d564a248f840c985d634f463a8295183d0246372958c80eb0f8403a8d3c807f03547c2803f01aa165c22896ed23e100fe064859701aa00fc92c80cb0b7e0dac043403f8192035422885972dda0a3c06a8451081e0f6c67497bf0122591c333803e812303541b1859708a25efc04840dd964234f401c8c7481933e1406a40918122032206dc0a919c62c8463a8083050e38ac23040d5a6f203544d740d7ae8a2a8206ac0d52f7e1aac22b8597092213fc0a840d581aa0544a7185972daa5b14a9783e30a9a0a0435140d58b2e18cc9fc9378819f0a1c94340c983c23cf42c540c799ee3c7a062c3812e4d030e57c8b6d06162c2a060c6e5086502fe20781d5017b032c60040bb847656649b040b399a207046fe4097810625340c887850f41024615086c51d69023e2ce8d0e811313744fb40618dce119c26887170db250d403083dd10ca2c948c0819b018a200c20d826d01b212c203cc5fd171d01de101800080eb31d475f8c1e80d34c4ca17405b80465efcbee807880af008c70a40458c965632020d105298a3b5c02892e6807b2ce401e8c88807f3d5c011403d808a00f45db8c250612029c38e80411b0e1b5c01f9534808b00fc01e8bb7184a0c2438e80a71b1e1b54a9a4041807a2edc61283090e3a029c14380450082363447f9107065a1ab4115822d0f82362c3d4979b2d825102022c03d176e30941848d910dd25634883864b045608b4b938d8a808300f45db8c25053626fc1198f411eae362c6c4864b0b26129201fc03d176e191c31e86490c86361c6c58d411b1a01046c7937904664c5cb548d9108061ba43558285007d01063218d8d0c7a362c3238d87007a2edc3718287007f2edc6128309220e0cb411587bd038e5c9c8be93bf1b2100f6b0d80171b1d00e61438037861e5632008c2130df21f82006c3a91b62003411482251ddd003678e8227219d002611b89752ed9001e36f8516800b026c13a97b88003000401e90f11dea0044003900d001a132c25c84c302ce43e4251848b076e2a2a000c009211e000400290f703524b5a002c00521ea00f4878833b000e403477a8039001a0eccbd980370e9a15d4063403d80220cfc0808ef50022001c000803d21ee010482097b71f6201141e0803f21f10116003900d02b63bd40068f5d0e961d9cbda90ef139e50ba020d33d002100f60088041001a3bd41df8007201a00e406080690e961d9c3a7843702b60044004908f000227548378431017e) (ReplayFast.packedGroup 6 0x147c03f81bd037e06e402e82d30ae2398c0d781b3062238fc1348e3880bb10b42188e671cca01cc02e833d131d01fe25487250aea15a428f800b07da1a4422f86b10c8210fc03a86570caa1944373854100c215f4725881d103e206cb36875d0efe1f94400917d085a10c409b8a2324063db47338e650626017419e83d10fbe1f8c92892490ec60e1403f84d9247e12c203ac6910a821b9c39284a90aea39bc5928875104215f422f8d571cd210d42b881af1c7e06040c18e31141e38ba030c6910e4a184c3278b2508be3d4c734400b801603ac2a086e70e2e01d436b863f018a46045928299103a0c2c327810700c2332c5409115172101862a0800b00ea18fc36b82990dce46041858b250c9e1c5c062881d020e25bc0308c8e80eb002c04485410202110426c8075047e0c2c65c400b819e03742a086e709520414069859d00161bcc0a386d70c7e050c5924147819e041406986f301ba002c2ce84a901121504080844109b214340a1c64b095a18bc316839128fd034e0698089028e21c464a8cb70dae18fc0a18ca0828f034c04485410e2e203c06292831ba5041606e86910e4a12a42ba83db1aae037e8d281d4819f0374069808901d6150439284a90aea08dc2ce80cf07b641b41c6864b0d921b4423b8aef283210dc28640cf81d61504373872501be2074438920313661b5c31f8143019e344206fc0eb0a821c5c40780c52506375a069c0890a820f2c2fa81008113037406f830b062203ac34885410952022422085f509b201d42868579103a203c941864b01a6329c1028cca81a7192c06989711992328c12b8b9081a708141d38ca08113037406f830b01d61b9c39284a90aea022443894d90e4e2cf4325811118e20e9c6374089901e4a0c06e80df061603ac2a086e7020a034c08381bd0112206c8be87270c9631a41028c70820b0c2c18885a90e4a15d40888c69128e14d412b911518de319432881aa81bf150438b872b10e221d4410810701be5c4411f8441000a3c346328afd0c86419206fc72b10ee1f1c4388301099e134426c8fa118d2349463240dd81be041406e40df8a82041463d8c63055e1b5c22084d907b903760a385410952037c631844109b201d428680dd18fd051e07585410d2215d467183af09b208fc1858c8281d71c5c0a340df8dce037c66e86511f26318a06fc541088217d426c823f061631f2067c44109b215e2062c6d72565026604c80c5000a17f40758a68813302640678a6c8133001406f8a670012031404c84a90bfa092c0208a688133037c53380c51112299437a80050bfa4b2cb0d809914d1037e3048004819f183c00240c594de033c533806301be29b406286650bf629a206fc60d14dd033e3038a6e80ff01fc0df818e800b05d4539816f1536001454b80df0202165c06982bf0012224401180b71c322a744dc8a3f0d6a1b74067417582de2a6c0028a9701a60afc04685fb152905be5398005152e034c15f80df020208cc54e961b14a228fc01c864b0189037e06982bf000a2a5c04f85f11529034e069860d1535034e539828d000a2a5c531961b14a2409c54a8463098900160b78005057e18dc51f828901a6037c5288a7300722a74a47812d09763bf454580a70db25e4c53140d3800a0afc32780d3021e2a7206fc16f000a0afc2fb8f251529034e00282bf02de192c327864d02ea2a7205fc63d01bd001605f864b02de224451f863d02ee043c0808a9d0dae196454a86f30d4a1a8c14280d314e654bc99096c525fe09c4aba8005210a2fac36689152a5209e4053852714a105de05f864b02de22447ab86a30d4a2a7432c8a952a5e4c84b6286f30b2a001205fc177017e28fc0808a73050e090c531417782de05dc54e8a3f14e600e4b0d8a5082ef28fc0b786f102f605e40bb417b8db22a2c77e848682f300242a08a9082ef0024548863d02de02a44dc94fa82eb16f454a416f8c26018c54d416d9dfa12ea0b2c50b06ce5dfc3f584a682af165c610404d9d3601320a8c2cd1b3100e63748038829f0d0c27441418a8e05020a5c537264505262d08a8e801719e4005410b8da2042a0a3c4db05b5044e36c8112828b1ba444541438e362bd20a0c64911d504d63219386826750cc2889057200104c6b5592091df104b6178891508f5047e17882b72c4211ea08ed2d30a0a1262079c3611145035615484be808303cc88280d506ca010208cc291223d045e3d7831e8223347469e8c1f18ea04160e084de820330640808d27002e141a080cc6d19ae2c6457987bf0f821ebc3d48a550202335c14d916d18be40941158d212d86348a080cc6d0222102c08881011832171408241018222306466b830b057e043c08082f109be0f841468cbf039e427c84c82932501044660c85071742044469086f3022e345448a839e822f3b4c66b4105815204440828d208223335c1859497057d041638080171a4e415c48a91df15260f843c78cec8203070468a40c5818a4de207ed65b17c103de356958c81e7531423484e281db0d9c1e189f881cf56dc70d87be817f2a4c0fa8a3e812f03dc07980e701da310c05f8097049503ce07980f7988e184460b40f381ce3bf4b7e961b01aa310c076c5fd182d03aea94849881d3143c18e40e7982e182462040bfa20a3b5c19f80d51dfa02fa072c6f32911037632583a681ab))) (q (ReplayFast.packedGroup 6 0x22d44f6836703e607e40fb9051017e0654081807b15a501be5428099001e2b5c5258af30f7e0a1c1858aa10c9201bc56580d70a8e2acc07386ad0456064cac685cf15a501c656b8ab1150a3afc04c406f949607d40078ad715421b5c542806d8e2e114a02ecf1107820eb488d4047808e005c02e806d001e24fa036c06d0f4e011c039807100de1b8c03f406f801e246202ec05d019e01bc0388073008e1b74181864b00da1efc93e82850d2e1a9448840cf80e201cc02386dd00da1e9c03fd441043e441a02ec05d0f6a1e14039807f26d6025a03fc06d008e01cc474887129d21efc303892d0012593c34b893680bb01b403988e910e253a43df805d00fe3ed4b2780970d2e0024082406d81a61ebc03f879b00e601b40679453117d033e00787af00e601bc03893c9019e04f4472407f80e601bc038807e81a71e6c039804700da01c405b81f3001e033cb4a88be819f1ebc3cd807300de01b403893c92d2a239203fc92d001e4f2450a4073808e18444a2405d8c0e011e037807300da04cc46180dd111a04d44a7800f12fa1c5c02e8973029a050c0e7895f0a8206f40c787830efa1e1c41991f30e46038c9a18e491c7a389c4b7895907b614c4023405d80ba03e40998135129e037444680d9028e1e843f488210c0625944a2807f01d6257c4a4850b276901760998135129e0364037807300da01c402e895f0a16050c4b981470f321e844178785032214ec2a3895901a62524504847727121884bbf82fb019e25ba0a1c0d9026604d44a7850b00124b4c0a1405d82660374446806f00da15040c887810ee601744a2414d826604d44a788c30c7a191c324896f12ca055c4a441478266230c03680710c864e0a09ac133128a04cc037806d01ba223407d854503221df43c087f900e647cc9af8959288625542a4895f0ee6017206ec133001e25f406c82f5026a23bc038891d01ba5dbc3db88770e5621e44aa414387fe17c44b2413590fa0362099c0d900de01c409a800f11ca051c09988bb20ae050c4694133826a03640a382f5029a06dc0e0813311a5053609a806f0f5a22fa0a3c135001e239406c806f00da21fc0dd8147117651443df877f26d6063c0c588d30a76151407c88cf11b223220a3c13510fe06ec06c806f00da0bc40a388d3088611e4a1988c9099e23342a280fb08ce123c8fe818e828f04d400788e500de01c40a1d36b0efa46349e488be826b01bc0368071050e04d40a382530e42063c3c287c524fd04d6143813501b201c40db81c1037605bc0a19107012d050e06c8135028606dc0e081bb02de07d4143806d00e20534452800f001222e4458830f0c86039a0a6c0d9036e05320b7c8fb110a053617a813282870a1c0368071049e051c0dd8142828f1e7c3e1927e82870a1c0368071049e1e843c2936b0f3e1f0c09a80d9001e050c17a88b90afe22120a1c147028622120a3c00f0f3e1f0c3cc918d00e245b42bf893e8287276447d413d80de01c414381f5142a24b49e4874924f904d6b0d80d8821f1b5ca40410580de01c449b93c912e503ae039806d0a8e4e1206cc8e112f203ac518806d00e204d406c879881d725e40758a0326d61df406cd18d01b103ae4bc80eb13d2153451b8009142201c4470893b03ea191c29540eb81d6205c3db80d981b224ea075c53b00de01cc29240d992f201bc03893c901b1038e03980710c7a187c357872281bb0c3c188891c81b3003c51b40d392b225f42a6895e819f55a41ed97868197320c0e08d5880f701ec19a40c5a03e4042044d64b05fa371a03fc4f308820df202ec1bd0299008e2a28bcc801f008c00782dd095e0bc416a40139cae465a007c0232916003a008c2bf051257d2007c0cb095e000c02e84b9001e004c04485c0801f043c0098089019612bc001805d001e456c03f84b3234a026c00883a88113032c25780030046017403a86f101120aa49f985b709661b4a044c02300ba032c2578003018a116404440c58972008c03a86f10bca167c06794851ce2031456d835a819f554c126813c81971dec01140c580460bc492184592e2e3a8a044c00f062d01fe00790bf1e350176a608022801f07bc01186f1298212bc17882f5054e08cc22c807500ba004c001810f0aba003c2b2946d07525b6c0b9806b15de0dba03ac2f105ea1404001406185e20bd4282800280bb008c25782f52982004c2e082f1298a11642dd859b0b1a00240e793790176017414296db26423d5c7a8864b019630e478b8669195e018404c80750c7a08b430e88350f463d9410d82271de1018633481e900c2086c2e582211dd101d651e81c11489018603081bb16050186123813f1de239cc76f405d804612bc1788013298a11641d440598dae32c2009c2b3095d003e01184af05e20bd400185650de24cb41c984b925a5002e2a086e70e4a1c5c25485750d22002c1f68641087e018403a86510caa195c02e82d72302217c4328299240a137426c8313231a1e143f481bf14460fb4254845f1aae003c2b8842d086201640c184010026455c7a1405980b201fc9a390830842420203fd0590842415202cc4ab1a8e2dec840400f87da06bc0d9807f2052016406c8d470322003c07180830f2d01fe0c0818304d23f6c5078f7c80bb002c1f68641087e01d432b86550aea12a4373854100c21a44392856908be) (q (ReplayFast.packedGroup 6 0x12849fa9281285d00c600f82ef0066007414e929305c21bdc1a08031003600d44d78017001e08dc0348efa806b0a7401993b1252500ce00e801f02420554453834f016e054cacd9215064a3a5a018c2ef02420a7400787010b2a08d4949943b02aa229c05b810b064a072a00fc031003e006c380801d00660b44a4240338b2a1c0414e8235252603c40198155057500ce24d8efe8063007c380801b053a052401a815b006600c48b74035803e006c027803b006a4a7c93c86aa806b007c7928053003a0b4400d804f1dd659dc3668345049a1c04b1885e30cde4d1c02580350a3601742288f85259202e202ed74103fa04ba01ac7012c62507c0e7803480970dd41b785190a3a012c2a483fa80a7007c00d801d05a2178c02784390d4216c2027c01f1e4a228a021c29d05a213dc15d401fac36007a01ac02d0cd100c69498b0d168900b62d580c480535314451401d80520bc400e801702b6006c01a81490062531445183e9017600b402e86091fc500b614e8701001e00b4021849709661462016c02d05d9010e2ec86a50d465b1499089208077082c23f403580520bc400f4031856600a600e829d001e00a4380954705ce0824bee8033115600c2019d2930576013c5868909006a1654108403184121c0400d829d007600c4108804d151a1464315403183b226a2014c01d00360a7401482e727860b8c37b802b28261cec5c480e70b06146a015d3b1101900a645581eb005248a400796c7285d0076007802b05de007438086f70d8e006c39d80290572058c0b3966b0b1236aa015c01d0e020bbc17186f70d8e006c39d8031006600ac0b1403382ba16244538dab282500c6177816700570ae4014c5bb1019007e00b80e0803b3dec177829d05d209f400797dd2cd6058c084804f168a03fc949804280370a74007801f067e26f400e802b00360bbc7bd82e92fba09f40e596f2803700ac00e801f067e26f414e800f003600a4bee8a29006a013c79682cb005b5b1c1d44029803e0cfc007829d137a0074015802900620e4c00d82ed05ce1754922820b05e25174305802d02b6098a016c33f07262fd4025800d04720dbc31787d32a5e03aa014c33f25e5006e19f89bd06a20a740078029003600b49ac9653237e561c8cc80af013a02b410782ed05ce17542ee82f1090a26642328c3f06ea0dc45468519063217cc7fe8baf002e2d9c65a94211b4100b619f89bd053a003c0168031815e083c1c78214805b120419f801b005226f414e800f07261774176968d25fe02541d4402ba67a007a00ec01f067e0074015802f005a16847eb852907264ca4972809d03a900b6017833f137a0a7401680310066131c3694033a6b202b40974031867e26f414e800f05de04949ac9653041e215a016c02f0056007419f89bd053a00b409b80311a120dd4362810d05e241a2018c02d026e00ac19f829d006200cc4f881cf072630d41c84033867e572c4de829d001e1f443698b892f9659ac0f8403181de00b6015801d067e26f414e80310726082417482ed005a0b3a018c02f0056007419f89bd053a003c10782ed1ef60b9c01d820905e20e54037945f016e0dd2016c02f0056007419f89bd053a0e4c1c88209173a21a4174837505e201bc31d80b6803f014c0198031053a00b41a4801f0d0e0d2c3b0937080a7033400780a3041e0e4425a839300fe014c178829d046a1744b6380e2814726f414e80b106da02c41c880ad00fe0bc417789bd0a32028c47388f32999028e03f82ef05e202c428c839101460e54ac38053137a0a7417685dd04120f0c42a96c501c71a9c45140b1937a0a7406684c1096a0bb40588393015e0802066c3b100a726f414e919926520334071805304165ea426396a50ba2167412e828281630a7426084bf0baa5ea2029c07f23324ca40298425019a038c178829d0566056ca5680b102565ea42ed80eb8d4a228a071c0cd2652466414e952f0416132cbd440cd801e5b1c03f82b300fe0b2c1d44095902616540fd4053a652466414e800f01c6014c094968d2f51014e04a932923320a740078053006a1a1c263968d03e1014e03f82b3019a014c03f40e3819a0254994919900fe0a7410485d510260acc029c2b500a501fe4de800f121e4664994807f2d1a038c4de9329233201fc00797dd084a0a742ea820b0bba486c25f81a702d24854073c72f002e01ba071d199053a22a203fc29d278601fc17240ddaf4a08da06cc00f0641034e144828d160101d668980750c2237a203ac0d916a201d406940d98bfa3772038c64303825ef403840d3801e034c6f340d7839e4262069c00f0c1e344a03ac6f3001e32a4a1d9489013e4b4c09680751572560c6f18dd1014e361431e95f8819f08841148f61207d004e72c801280ff131c2ee407b8dee1c4a039c6e9280501c63df931880df02640078ad7150a0c2c38b8a4b15e60a1c3df87af106201cc55586d900f62b2c0378ad30c7a064cb6891970d822e047b3800915a901be03d8acb00e62aac0378a8514960a1c04c800f15ae01c429f83f3156d01ee0398aab00de2a1404c800f15ae292c57987bf06161c5c5d881f50c8e17c429b807a80e701bc5428099001e2b5c5258af30f7e0c2c0398acb0dae07d432385f1240e01ee05f8251046e2adc569822b0b3a09da039c06f14962a1404c800f15ae) (ReplayFast.packedGroup 6 0x1c02686f30152007408086d715ba1264a44804b00a357c40024045809a001c0228051057e007404f81010c722e92028c64315b9011602680070de60c3c37480510b8a13ac008804500550146003801d013e25fa027c6d70c8e54d2026c00f008e34c468b8ba31da631ba025cefd014d011e00385f1020200742fb82be80831c3438a86f50975001e020800700c5010e69b863d1645001e02180410c1a0afc00b808d000d010e00b850680832c8400780171a7a31d45d48287007215fc32587bf0f5e307c28391070b8608acb938d348077291c31e8ac6806b052c8b38d7480631c6cb984027814e208a012c00f03ea3822010c0092bbe3b4c5ab4007800e0f9c01040078042001c2cb84910126192c0128027007217ec3088b1a804f005c00795a7001217ec5d18ae717b613c41824025801e008400b8009004a17ec5b24025ab4e0a1c2fd8d311bee13c4a8b4021800e165c24880930c96005cbce801d001e08dc01080250bfa34f2012c017003a00240128b5715da0dec7da4025803a003c1438975012100869bc801d002e2e5410182b30001001e00e8063046e001c2fe8c74800f007400b800f00c608dc003979d064225d4012802118c22ff417f8b6c804b192c5ba86a30d4a02d401840218e52024443982870f52009457c401d8012003c00b803b004e0e1c21b80412dbe278496584cf006a0a1400e8501108a00f401680a70b02219c1e7401d8042005c01d800f004e0e1c00480412dbe27849658035050a109c22a813904ea133c8e884bd08d20a7cbce84890db2029c02195e7056a011c00e80791709011e52f8a591476030452d401d90ce00745ed40438012122401080170076003c013838708aa109c234829f2f3a5b7c4f092cb097a474409c95e7006a09d415982b5050a010ca598ac50cd1010e24480a70db2003c0218047150e29fc0608a3c808f00740f48668808731c42fe8cc08043005c01d800f00861a8c21a80208087005c01d800f084e008200ec2310442007409f813b1fe9010605583690125008601080270012116c0ac96ce8077010496994c50b2a50ec06a8ed6806b1a9400b8a53006a000ca1740358d4a005c52980090a0216c4af34033846e03f410181c1172900c60048f2f0a520a7c1c592f708d20564946402d98ca007c3078c908057165426b85e080530a6c273401f803e32342fe8c64803f254400f8c65005218246454029893250ec2ca94c503ee00341548094803f005c649808d00c500768218ea50b8e033c8234015808e005200dcaf3012d005e00e801f0052006c15f8603020207dc0fc801702b60014054829d00560bc4b348b21046a025432183c3005a0f82015c01b003e00a415f8603020200741488011002e056c0f980050152013472b83e1005622acb348b2108c216543218ce3184200b63c78cf4805700a400d82bf0bee005c63a8f2518dd00a600b801b003a001400f8029005600b4226961b134231d45908d1d24fe1efc3e28821006100b60168f848063007c00d801d000a02a42a0810717620f848048100805b0a740079391215a0acc1ed86252d8e0774225402bac36007c0f9801b003a0014007953b002e31d406d81bb259200b2014c01b2c36007c0f9801d000a003c0148009039e1134015953b002e00b663a8d3d19c62c8485c806c8057006c00e80050052002422681cf003e07dc0fc961b015211a40ad801701da31d45908d351a3a14744e380a70c7a3934af84029ac36007c0f9801b0202181c0078032803f586c00f802905220ea400d800f0596005c18a80f48053006c007802b00360074002800f002e31d411b81bb019217c49bc8100803f006c00f8929005a203400d801f125200b4080800f07d2005c014402d8b7653142cd900a803b00743dc88a701fe21f401680b70b76016c7eb402d805a21f4406402d8036007443e801f001e00aea6283e90202017c014cf330065007e0149668803b007403d801f005a007c00e807b003659a200fc01d00f6006c007801f2de20f8400b880d0012044200fc01d00f607cc00d800f013e00d200ec1f30036003c00f802b003a077c018961b211600d600b803398ea34f469a8b21017e307a018d61b00610076177829d001e0072018c02b005b0a4400d82bf05de02a414e800f0022395c0ad8017114631d418a8b21046a27bc0a88b8711fd00ae00f82ef00360a74007801d03be402c43e9668803f007c37b82ef0036003ca1796c706f2005c18a401f80361c0c38086f705de0b84a09809b0156007c28996690012203200fc10911da058a00ed42f2d8e0b9200dc01b0056160c00f401b803a006c035402b803a006c4a5401f803e0acc00f82f105de00c44e3802d039e00ac00e801b02bd00c6016801f003a0872016c01f05e20bbc00e851b0a3a11d4a4a402b818a02dc016401f803a006c47c801f006200ac11e92ed08de06140c3803301a23b3a019d07b20f20e8475c4031803a006c781858311f100ae15c801f9156007c00e801b00be01bc0339348803f007443e85c1003a006c9d68f0302a60204007880d22a65a3497f82251f59007614e801d003e00c401987b9114e0d3c0a992f9242a1c0401540338062007c14e80510066042497c86f70e022032019c01f006201440fd83bb222a00cc0a782a3101900ce00f82ef003a00c40218123001e)))) (q (q (ReplayFast.packedGroup 6 0x10ec1aa936f01d500a6071800f0166005c0688015802a004438f80e4802b003c059801701a21ba4062802913ca00b408280e52406005402d4029801e005c0028051009e01ac1ed8d5701be0f6c06880b32ee2041407280330051013e08f80e3001e02cc38b80c5016221c443a8ed5005a3c3402986d7009d02c609980b2803f00dc086800f01661c5c00b80b10382034437480fd003e4194438800f026103f60078017016202cc06281c11e1a042400280cb087603f4438813381a21ba4098c105240503f607580cb018a1f940a0835127960cc42b440b1801e02cc38b80c50162038c374830f018215fc14387bf0f821e6c83287a9007a3c3407680cb1046253435981f30586531407e40eb838202ea00ac005002a02c407195df01810056272801501a25c440e09212802b139424480a70dd2188c46a899710e221d40758197037a06043fb8ed5091e04c4361846d08d60d64273874303fe0052098c4e50912029c24684950d7206044cb40d586fe0012069c43b000902e6190911e80d702e406a800f00d6577c00b80d28027002407c400b8026002a029c01300a500ae009802a8043004c0104033802600ca012c013004904be0098d4880df004c037408980260222065c0130195021e009808681fb004c07e40c58026031202bc01300ad030e00980c28167004c059412b802608da094c01322bd04960098fb88247004c33e41218026413a08fc0132acd046e0098b868233004c7c1411180264422087c01305f1043600989aa8217004c8614107802641fa082c01312e9040e00995be8203004cb1140ff8026576207cc01316cd03c6009959281df004cab640ed8026558a075c01312ed03a60098dc481cf004c5e540e580263032071c013196503860098ccc81bb004c5d940db8026320a06bc0131ad103560098cca81a7004c5fb40d180262e52067c013178103360098b3e8193004c5b540c180262d5a05dc013161502e60098b68816f004c5b640b5802637ea058c01317c102be0098cd0815b004c70a40ab802635aa054c01318c1028e0098dc6813b004c6fe409b80262ff2049c0131b4902460098c228103004c57c407f8026317203dc013170501e60098c2a80eb004c576407180262fe2036c013168d01ae0098e1280d3004c6d04063850e2e4a02fc395237e5dc202ec4d30009016e93d974280a7003c6278e0916be32f418595b70f7a45f4311801717d101460098c9a809f18e4411404d8a9a0042025c6d70e0d0036529800c8087005c001402b8c96194406e4027887a0012011c357000900460138013000a00443048dd68023005c0028027001e01d438b802b00860bd4008804b09a6139402689e100462f1464b8b41061e013a026cda728663722025c02b166e003c03a8027005600b400b8bb51afa010c17a8717009e2764053401180860bd40158027002235f4a1d85f11afd0046002860900860bd40158017004e003c03a8bcf193e36ec1878011036e07046e485112866235c89b4011801e01d464f8017179e0c3c36c8f5528a21efc3e087bd0f5e1ea48be94e9186e5dbc60480111ba5011e3048004808700ac00b8005004e003c03a8609179e327c55a8d7d061e06ec27680fb00ce5504197402b800a009c0ad86090bfa374ca1d80e9002e000cb1082ab07ed009e021802b004e00dc4ae40278056005c00280430c1e0a4400780750e2e2d345e98ca5072e009c1879535008b0c8472d402b8026010c002802b0c1e3792015c043005600dc1938165186100de30780048057010c002802b0c1e3292015c0430056005c002800f00ea00dc0228b4d166e525c1b391051691011600780750c1e577c5e94037802e003c01b80748057003c03a8017005600de1878b768057003c03a87170026010c00b86d9008a011c5a68ae301a6525cb8e86e9006e2d245a5864b0de600aa023c00f00ea1c5c02180170db254d4adb88ff16961efc5e987af0072192cb93822b2ede30ea022cb4f1bca55cc47f40438026003c03a801d169e005c5ea95df194d009e10c8b4c8027184400240118456192c30b97a51ba900360f397a48017413c6cf400786164a62002c007008e002c0078017000a144407482f50e221b6c3798d3118de2e8c6778545061e1b648c08011163600743238100800b002c003800d28660f840028017001e011c24c8d3118de306c5d181bb0261004600b800f064214d40088118801b001c25d8007122a002e00b800d004e004c005810103ea2bf2013c00f064214d400390d105ea00140e7844d2111003602681b1000d002e0098c6b170a251c0078c77009a001c00e8595001a0afc5ff800b0e3e0f84634847d023639c2009c00f0026347c0268007015207040138101003a0a4415f8b23002201c47208e5705ea073a013c1c10a82001c37980a90dae009c15f809f29122c8c0218050804f41143e3810e8027012c00986e9061e01140268027057e0a349389549006e1efc68c864b0f5e5e94115976f012d009e0038499004e27843df8005089a5142025c013009600140e18eb0804f001c054801d2a5239ec013404b809a0394003401380960afc56e828b008a003c003829100a603a417a80a70a6a004a029c04b05220afc56e828b173e011400281c32ba61efc06b804d0fce001c054882317621b640808b99023e5312025cb9f008a) (q (ReplayFast.packedGroup 6 0xfc93e864b0d6633543df81172e4d004e001800d003e1b6400780af01ca005c082801301a1007e007800d0222007a00dc00f00d60084057801b0db20034327800301ca5e9c0284021801a006c0358719003f1b6400180292e39006e008806b0126048400cc02d0006003403c8101051a03dc01f40138dd2004c0998a4c80271ba438e885f149a4634325864f2ede023c03540118022002401940118026003c00680a7002203fc00c80cd01821b6441187bf001e02dc7d080808033003c009801101fe0064053800d00561b6466a8021002e033a00cc0a7001a024c36c88230f7e04e2008c0a700260064007800d002202dc04986d9050e006cbb896c301be08ac38d918703e65314012401b8022004c00c812b009e003c04986d9016e029c00680392b7a1efc089803106a20352008c0a70026003400880cd00361ab43598cd5002e007c04680cf02560c3c468401b8e2e0034080953480231c5c05380130032003436c88230f7e0044bb8859d01be043400d80c080231c5c053800d00321b6442f91f302561b9402a80c1009a014c2cb8035045e0042026c5a9009901560958717014e003436c88230f7e004c01c804f8be2014a026c01701e500e600f927e80270034016803900a60024053800f015e1c5c0094039801e02ec00c800d03ea0394026806b007208b403e800300d64f8c02a83c516b901360168019001a039400780af0e2e013cbb883c501be05c40984039817607d4016800d01ca08b412a879d1056008c9564019806600640068009009a0334016812f007a0a1c01c81c1041a24c499080851c4d013600c800d009a1c5c00180138db21c8c3db88230f4e004c028c01701a1013638b800900061b6441187bf007202047d080c080731c5c001802b90461efc579927f0382025a00cc00f016e003c05580930db202bc143800d022202a4238809d0012009458b4013857a040c07280bb1812170cbb7812b1fca01aa006c00d001e048c08380f10012004c32480b70102006403680810182165c05d80eb009a051405f96a500e9006600480390181004e006800f015603c408381230012005c06e80db01960514048400d80320144015800f001a014c31c806b0c8e033462880c10046016cbb8812b016e005c061801300e9016e1e2881101bd0066028802b001a014c31c806b0c8e006422880cd13a233e41e280df00b6133c07793ab00de049c351405b80a6008c0b891f480a300340298647010100e605d80eb09bd00ae006811880270a6c10184e6801b004c004800f001a005c01c802b00a2038c07280af0e3e0342028c10500a202cc04d90490151014602695b70f7e577c40780cf065201ea026c0cd07e6020201cc00f00d618f405d80b7004201d2015c5970021004e006802b001e00e400980f8807301fc0b8805701c201fc0648af30f7e1ebc41e80388027165c06f92f71e020d340f6813c801b0034035863d002600d6007801700ea033403680c1016e02ec07582c08027004c006c02b0e42165c006806901d2119c028804d00ba16fc007811f006a192c7378871101e14841e2805a806b00ac006806901d2014402685970e4218b41e2803500560034074800f023e1b9c40a8875240600ac02f405d8056003403480e900a20134390835100ba424c3fa91f3010e0f148b340878e4200ac00680e906a201a402e90930fea45f49d3864b1cde015a026c721009a037c06a811f274e01741a886e70c96424c3fa917d0e52017e043807e80a300ac00680e900d202d402f80df274e192c06a835100a2015a06ac0df274e165c319827b23aa16fa02fc02b001a440c03485970e42017c1a885b880bf03a484987f5023604da006c0090a26506400789d100be005c0468105001a0c8409590ff229a080c06a80e6802302fc008402b8d22003c08f810f0c8602ec31b806b002e01d4ac2802b0456441c09241419402397209fc7191c5a3014035413d817e39c202ac06b01fe015209dc00f1dfa005c082832113ca01bc17b80671e3d04e6059927e82631b64098413782561bac06a91ec826b15fc03841338ca204aa098c537231d046e8f9917d0b3a03a408d83c50c5a3a243258e6f01590496040864300fd047e05b86430159046e05a916901d100be0558083016d004606f8f01002200bc7ea410d8e2e217c8f9822f28aa1b941e29771025500161df800482170eb4002406780ce0012084c5fd000903f61dc800481df13b400240ed89b20012008c5330021037e1ed8010818b152400840bf88fa0042028c4d100a1003600691ba8163003c6cb405bad52088a028c53d07b100a600b81048017180400240038016003c00b81050642001402d806f0006019c78f400b801600a48f4805080b700a42a480518a760042027c12b0bde001201cc01700e1002e014804f00a60024085800b00a215140668017005a00e4067404f809e01ac02d81f50a8a0332027c0b10c06013a058c10b02360f6c856802880b701442a28079005a02fc06640518052046c2a685450125013e2a28068801700a408d854d0c9608142a2800a805300cc07780ed014e0d9c135806b08ee4f140148721299604946b8812b078a48e4185811e8067011c0294029801e150404e401581c6005c068800f016600a40758649002a032a014c01f00a61b5c071800f01661c5c00280290196) (ReplayFast.packedGroup 5 0x2f6a005c00b008e2f9a005c7250026002c148832114ae269c1cc80671e290056033801480130924004402b80560022019c2a9001100be00b80d8804f00240148161005e073a012c025004d008e4228023134d000e08e800280630104001401d803a000a017c12d000500ae030800280534b4c00140278e1a000a012c6f50005008615b8008803f000c09d850f0037010c0044019800605b4004401581de3cd2009c00305ea0022000c001014e14ec0628006800300040038013016200b400b8bb9061e005401e81c100322a9c0e7806701b23b4200cc9e1000500560018bb9286604746c9820305ea02c45dc86e9005a0c3c55381bb1b820a6c6134013802e000c007800901b20bd401b8003108a0f7c00e802d177e368c6148aa90dd20a6c75b81bb00ce42943df81451c3e1ebc4118d9d0c2e5242003c00309760022000c003000e00f40968000800f001c01681c10aea000c007800905e20bd40e78aad01b2019c4228ed0800f005c38b802d03821b5c0098f55000e2dca009c02d0c8e3ac4570401184523a4a004c017000650ec06c80091e3e004407e91308023002406c8f1f002644cc8ce801080270364004810b1e3d004600291348013005c001943b0006002400e8291001246eca174009801e0032000c001002e003c004800d808e269a004c0030002005c007800900ca019c006801d023a0a444ce8a2110723c4c03b828900c5000600b800f0642005c0068001245a0de2000c00d0006047451080c700010036001811d0006002400b800f064250cc9b88f7f002e003c0b5806500ce3c8a004c9d9000700cc006813b001e004400480190026000c05780ab01460274069828701da24d2001c00f0052004c01980110012003c006813b002e0224901887710ea1f1c41080032b6e0052001c03300220024001800d02760cbc071885d0af5004e01980110012003c00b8012803300cc0088009001a04ec786851b144d0046007800d0066005c087829100223c3417b80290171004600880370191004600f80170022036caef80dc8023006401b80108033006400f81230522043c0078003002e0384038830f0a4e396c715922f0115006600d80190522043c01980270042155c58b4021828238aa00fc00f006e02b200dc291021e003c00d803280330a44087800f006600341b3801900371c5c017813e80330064019800d06ce048c0018017104600dc3df80e100ae04d406440198522043c007801700520112009c0b70176030476980748023032404180d6801b00340088003002601a407086d90252003c02b871700be465a009c01b00060034009802d001e024c14680790032))) (q (ReplayFast.packedGroup 4 0x64016401b8032133c0128d6e802300a4148800f002e0c84009801f00ca03d40088049002e3a8c05081df144200cc00980950035004600b8029001e004c00f806506420a440108011022a426c0c38fc080530a44009801f002e003c032832106a5008601380171712084a00fc01f01f6000600c8000803f00dc00b800f0642007c148801181ea00840089012803f1d7c4a18bfa80170424005801f008e32dcaef8b58803f011c0018029003e029c3928321099e0234013800b134e00c46038059197250fc5824031814e192c0188ded012e00f414d86d911ea2d4a018c0a70062029c38b80350386391a01ac0a700261c5c81a9535148d00c600986a50d460a1421b80390075002e08487250c96002c0188be5171a00a400184cf17b2004c00f8a57134e029c0e192010b0100c6005864b021200c4014801f0006029c267808d0dae1c9401a8619007e2e4431c86a30e2e10dc935403f80061c9404680350c3200a400f801300ca029c38b830b00962b6201ac029003e029c26780130dae1a943518285086e00d4020803914b600fc04c40418dae2f7404b803f8c725e4201cc1c3014a4e4a01ac01300521a8c21b84cf0dae2dbc5c88a4f171618e45bc403196fa2e3c0098a590d4a1a8c142843724fa1f144108031099e007c0158bbb0eee) (q (ReplayFast.packedGroup 2 0x436c8013001200140238caa800b003c62d80130036008401792991da200142c08abe800f00040078017021220e40088009003a003c0098017159e002c0034009803a00bc0098067002a00ac004804719563b42003c0070026005c52c809900e61ba47c98171018a2af200cc0190045008600c80a6803f) (ReplayFast.packedGroup 1 0x4008801d001e005c006801d003e004c004804714f900060038011004e003c0098017003a000c04f80210036000400280650032019c05e4005803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38392 : (runProg 6 (evenMask 217) (s38392,get4 s38392 0) p38392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u116 := (R u52 Z2666 52)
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
  have good : Claims4 f s38392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7075,(R u1 Z4 1)⟩,⟨(R u20 Z921 20),Z4666,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1950,(R (R Z5511 u93 93) u96 96),Z1950,Z1950⟩,⟨(R u52 Z2678 52),Z5855,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u14 Z265 14),(R Z3984 u86 86),Z7378,(R u14 Z265 14)⟩,⟨(R u71 Z1175 71),(R Z4834 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z5605 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2868,(R Z6725 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z470,Z4350,Z7612,Z470⟩,⟨(R Z1470 u30 30),(R (R Z5239 u86 86) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2271,(R Z5676 u100 100),Z2271,Z2271⟩,⟨(R u121 Z3059 121),(R Z6814 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4472 u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1779,(R Z5428 u93 93),Z1779,Z1779⟩,⟨(R Z2480 u64 64),Z5765,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3454,Z6918,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,Z7147,(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4702,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1996 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2743,(R Z5995 u68 68),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z325 71),Z4024,(R Z7445 u28 28),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4857,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5627 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2914,(R Z6749 u68 68),Z2914,Z2914⟩⟩,⟨⟨Z522,(R (R Z4374 u93 93) u100 100),(R Z7689 u28 28),Z522⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5256 u86 86) u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R Z2316 u47 47),(R Z5693 u100 100),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u62 Z3191 62),(R (R Z6840 u28 28) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4508 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z5448 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2548 121),Z5786,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3533,Z6940,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7217 u28 28),(R u1 Z41 1)⟩,⟨(R Z1075 u93 93),(R Z4773 u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2047,(R Z5566 u93 93),Z2047,Z2047⟩,⟨(R u62 Z2786 62),Z6305,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4200 u86 86) u93 93),(R Z7502 u28 28),(R u7 Z341 7)⟩,⟨Z1358,Z4886,Z1358,Z1358⟩,⟨Z2224,(R Z5643 u96 96),Z2224,Z2224⟩,⟨(R u57 Z2946 57),(R Z6773 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z553,(R Z4420 u93 93),(R Z7750 u28 28),Z553⟩,⟨(R u65 Z1692 65),(R Z5277 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5710,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3328,(R Z6863 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z774 14),Z4568,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u52 Z1838 52),Z5471,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5811,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3616,Z6983,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R Z7297 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4813 u93 93) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u100 100),(R Z5586 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2850,(R Z6553 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),(R Z4247 u86 86),Z7557,(R u1 Z398 1)⟩,⟨Z1387,(R Z5212 u86 86),Z1387,Z1387⟩,⟨Z2251,(R Z5660 u100 100),Z2251,Z2251⟩,⟨(R u57 Z3021 57),(R Z6794 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z591,(R Z4444 u96 96),Z591,Z591⟩,⟨Z1743,(R Z5304 u86 86),Z1743,Z1743⟩,⟨(R u111 Z2441 111),Z5741,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5492,Z1914,Z1914⟩,⟨(R Z2661 u116 116),Z5833,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3668,Z7054,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7084,(R u1 Z12 1)⟩,⟨Z958,Z4675,Z958,Z958⟩,⟨Z1963,(R (R Z5516 u93 93) u96 96),Z1963,Z1963⟩,⟨(R u52 (R u20 Z2682 20) 52),Z5862,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3996 u93 93),Z7402,(R Z295 u78 78)⟩,⟨(R u20 Z1195 20),(R Z4838 u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2136,(R Z5610 u96 96),Z2136,Z2136⟩,⟨Z2874,(R Z6732 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u90 Z482 90),Z4354,(R Z7633 u28 28),(R u90 Z482 90)⟩,⟨Z1554,(R (R Z5244 u86 86) u96 96),Z1554,Z1554⟩,⟨Z2278,(R Z5680 u100 100),Z2278,Z2278⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6820 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4480 u100 100),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1791,(R Z5434 u96 96),Z1791,Z1791⟩,⟨Z2498,Z5769,Z2498,Z2498⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,Z7183,(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4708,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u71 Z2013 71),(R Z5548 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2761,Z6043,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),Z4030,Z7457,(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),Z4865,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2189,(R Z5631 u96 96),Z2189,Z2189⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6754 u28 28) u68 68),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z535,(R Z4392 u93 93),Z7704,Z535⟩,⟨(R Z1605 u93 93),(R Z5262 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2321 u47 47),(R Z5697 u100 100),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3233 u64 64),(R (R Z6844 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4526,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u52 Z1826 52),(R Z5452 u100 100),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2560,Z5791,Z2560,Z2560⟩,⟨Z3575,Z6950,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,Z7227,(R u65 Z67 65)⟩,⟨Z1083,(R Z4781 u86 86),Z1083,Z1083⟩,⟨Z2055,(R Z5571 u93 93),Z2055,Z2055⟩,⟨(R u62 Z2792 62),Z6325,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4215 u86 86),Z7513,(R u71 Z362 71)⟩,⟨Z1370,Z4891,Z1370,Z1370⟩,⟨(R u111 Z2232 111),(R Z5647 u96 96),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2956 121),(R Z6780 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z561,(R Z4427 u96 96),Z7772,Z561⟩,⟨(R u65 Z1700 65),(R Z5287 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2428 111),Z5715,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3341,(R Z6869 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z802,Z4580,Z802,Z802⟩,⟨Z1874,Z5477,Z1874,Z1874⟩,⟨(R u52 Z2620 52),Z5817,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3620,(R Z6994 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,Z3878,Z7301,Z163⟩,⟨(R u7 Z1146 7),(R Z4821 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z5590 u96 96) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2854,Z6685,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),(R Z4315 u93 93),Z7581,(R u65 Z421 65)⟩,⟨Z1391,(R Z5218 u86 86),Z1391,Z1391⟩,⟨Z2255,(R Z5664 u100 100),Z2255,Z2255⟩,⟨(R u57 Z3031 57),(R Z6799 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z597 u68 68),(R Z4450 u96 96),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨Z1756,(R Z5308 u86 86),Z1756,Z1756⟩,⟨(R u111 Z2448 111),Z5750,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3424,Z6896,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),Z4643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,Z5497,Z1922,Z1922⟩,⟨Z2665,Z5837,Z2665,Z2665⟩,⟨Z3677,Z7059,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7107,(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z4687,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5522 u93 93) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z5869,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4004 u100 100),Z7418,(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z4842 u100 100),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2160,(R Z5614 u96 96),Z2160,Z2160⟩,⟨Z2878,(R (R Z6738 u28 28) u68 68),Z2878,Z2878⟩⟩,⟨⟨Z500,Z4359,(R Z7646 u28 28),Z500⟩,⟨Z1566,(R (R Z5248 u86 86) u100 100),Z1566,Z1566⟩,⟨Z2287,(R Z5685 u100 100),Z2287,Z2287⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6825 u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4488 u100 100),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1813 u100 100),(R Z5439 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2512 57),Z5773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z6928,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z7192 u28 28),(R u65 Z32 65)⟩,⟨Z1041,Z4723,Z1041,Z1041⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5556 u93 93),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6149,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4039,Z7490,(R u71 Z333 71)⟩,⟨(R u90 Z1322 90),Z4874,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2212 u47 47),(R Z5635 u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2936 57),(R Z6759 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z543,(R Z4403 u93 93),(R Z7733 u28 28),Z543⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5266 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2339,(R Z5701 u100 100),Z2339,Z2339⟩,⟨(R u111 Z3256 111),(R Z6850 u68 68),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u71 Z748 71),Z4540,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1830 52),Z5460,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2576 52),Z5795,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3593,(R Z6961 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7266,(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R Z4801 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2070,(R Z5576 u93 93),Z2070,Z2070⟩,⟨Z2830,(R Z6363 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z369 71),(R Z4224 u86 86),(R Z7522 u28 28),(R u71 Z369 71)⟩,⟨Z1375,Z4898,Z1375,Z1375⟩,⟨Z2243,(R Z5652 u96 96),Z2243,Z2243⟩,⟨(R u121 Z2963 121),(R Z6784 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z575,(R Z4432 u96 96),Z7799,Z575⟩,⟨Z1712,(R Z5291 u86 86),Z1712,Z1712⟩,⟨(R u111 Z2432 111),Z5723,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4592,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1897,Z5484,Z1897,Z1897⟩,⟨Z2651,Z5822,Z2651,Z2651⟩,⟨Z3644,Z7037,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,Z7332,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4825 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z5594 u96 96) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2858,(R Z6717 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R Z4320 u96 96),(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2259,(R Z5668 u100 100),Z2259,Z2259⟩,⟨(R u121 Z3045 121),(R Z6806 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4456 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1760 u100 100),(R (R Z5419 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u111 Z2452 111),Z5755,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨Z1928,Z5501,Z1928,Z1928⟩,⟨(R u52 (R u20 Z2670 20) 52),Z5841,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3691,Z7064,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7129 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),Z4695,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1984 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2729,(R Z5969 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z320 71),Z4014,(R Z7434 u28 28),(R u71 Z320 71)⟩,⟨Z1235,(R Z4846 u100 100),Z1235,Z1235⟩,⟨Z2166,(R Z5618 u96 96),Z2166,Z2166⟩,⟨Z2888,(R Z6742 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z515,Z4367,Z7663,Z515⟩,⟨Z1579,(R (R Z5252 u86 86) u100 100),Z1579,Z1579⟩,⟨(R Z2292 u100 100),(R Z5689 u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6834 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4496 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z5444 u100 100),Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z5780,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,(R Z6936 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7204,(R u1 Z37 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4732,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2035,(R Z5562 u93 93),Z2035,Z2035⟩,⟨(R u62 Z2777 62),Z6213,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4047,Z7496,(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4882,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u111 Z2220 111),(R Z5639 u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2940 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,(R Z4412 u93 93),(R Z7741 u28 28),Z547⟩,⟨(R u1 Z1663 1),(R Z5270 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2356 62),(R Z5705 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3319,(R Z6856 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z762 14),Z4554,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u52 Z1834 52),Z5467,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5805,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3611,Z6973,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7278,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z4808,Z1129,Z1129⟩,⟨(R Z2077 u100 100),(R Z5582 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2836,(R Z6495 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),(R Z4235 u86 86),Z7535,(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5208 u86 86) u93 93),Z1379,Z1379⟩,⟨Z2247,(R Z5656 u100 100),Z2247,Z2247⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6788 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z582,(R Z4439 u96 96),Z7822,Z582⟩,⟨Z1727,(R Z5298 u86 86),Z1727,Z1727⟩,⟨(R u111 Z2437 111),Z5736,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4603,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z5488,Z1903,Z1903⟩,⟨Z2657,Z5827,Z2657,Z2657⟩,⟨Z3654,Z7046,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3918 u93 93),(R Z7354 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4829 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z5600 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2863,(R (R Z6721 u28 28) u68 68),Z2863,Z2863⟩⟩,⟨⟨Z440,Z4342,(R Z7593 u28 28),Z440⟩,⟨Z1458,(R (R Z5233 u86 86) u93 93),Z1458,Z1458⟩,⟨Z2264,(R Z5672 u100 100),Z2264,Z2264⟩,⟨(R u121 Z3055 121),(R Z6810 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4463 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1764 u100 100),(R Z5424 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5760,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3446,Z6909,Z3446,Z3446⟩⟩,⟨⟨(R u90 Z910 90),Z4656,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1937,Z5506,Z1937,Z1937⟩,⟨(R u52 Z2674 52),Z5848,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3710,Z7071,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7076,(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z4667,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1951,(R (R Z5512 u93 93) u96 96),Z1951,Z1951⟩,⟨(R u52 (R u20 Z2679 20) 52),Z5857,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u14 Z267 14),Z3990,Z7383,(R u14 Z267 14)⟩,⟨Z1177,(R Z4835 u96 96),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5606 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,(R Z6726 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u90 Z476 90),Z4351,Z7613,(R u90 Z476 90)⟩,⟨(R Z1471 u30 30),(R (R Z5240 u86 86) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2272,(R Z5677 u100 100),Z2272,Z2272⟩,⟨(R u121 Z3060 121),(R Z6817 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4474 u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1787,(R Z5429 u93 93),Z1787,Z1787⟩,⟨(R u111 Z2485 111),Z5766,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3455,Z6919,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z7153,(R u65 Z25 65)⟩,⟨(R u20 Z982 20),Z4703,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2007 71),(R Z5540 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2744,(R Z6001 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z326 71),Z4026,(R Z7446 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z4859,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),(R Z5628 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6750 u68 68),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4376 u93 93) u100 100),(R Z7690 u28 28),Z525⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5257 u86 86) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R Z2318 u47 47),(R Z5694 u100 100),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6841 u28 28) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4510 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R Z5449 u100 100),Z1823,Z1823⟩,⟨(R u121 Z2550 121),Z5787,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3534,Z6941,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z7220,(R u1 Z42 1)⟩,⟨Z1077,(R Z4775 u86 86),Z1077,Z1077⟩,⟨Z2048,(R Z5567 u93 93),Z2048,Z2048⟩,⟨(R u62 Z2787 62),(R Z6309 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4203 u86 86) u96 96),Z7503,(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z4887,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2226 111),(R Z5644 u96 96),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2947 57),(R Z6774 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,(R (R Z4422 u96 96) u100 100),(R Z7753 u28 28),Z555⟩,⟨(R u65 Z1694 65),(R Z5279 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2365 62),Z5711,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R Z6864 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z777,Z4570,Z777,Z777⟩,⟨Z1840,Z5472,Z1840,Z1840⟩,⟨Z2613,Z5812,Z2613,Z2613⟩,⟨Z3617,Z6988,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,Z7298,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4814 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u100 100),(R (R Z5587 u96 96) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2851,Z6581,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z401 1),(R Z4248 u86 86),(R Z7568 u28 28),(R u1 Z401 1)⟩,⟨Z1388,(R Z5214 u86 86),Z1388,Z1388⟩,⟨Z2252,(R Z5661 u100 100),Z2252,Z2252⟩,⟨(R u57 Z3022 57),(R Z6795 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4446 u96 96),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1744,(R Z5305 u86 86),Z1744,Z1744⟩,⟨(R u111 Z2443 111),Z5745,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5493,Z1919,Z1919⟩,⟨(R Z2662 u116 116),Z5834,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3670,Z7055,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,Z7096,(R u1 Z13 1)⟩,⟨Z961,Z4676,Z961,Z961⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5518 u93 93) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u52 Z2683 52),Z5864,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z3998 u96 96),Z7407,(R (R Z297 u78 78) u86 86)⟩,⟨Z1197,(R Z4839 u100 100),Z1197,Z1197⟩,⟨Z2151,(R Z5611 u96 96),Z2151,Z2151⟩,⟨Z2875,(R Z6733 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u90 Z486 90),Z4355,Z7634,(R u90 Z486 90)⟩,⟨Z1557,(R (R Z5245 u86 86) u96 96),Z1557,Z1557⟩,⟨Z2280,(R Z5681 u100 100),Z2280,Z2280⟩,⟨Z3107,(R Z6821 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4482 u100 100),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1802,(R Z5436 u96 96),Z1802,Z1802⟩,⟨(R (R Z2506 u110 110) u128 128),Z5770,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3471,Z6924,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7188,(R u65 Z29 65)⟩,⟨Z1023,Z4712,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5549 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2764,Z6057,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),Z4031,Z7464,(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),Z4866,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2198,(R Z5632 u96 96),Z2198,Z2198⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6755 u68 68),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z538,(R Z4396 u93 93),Z7714,Z538⟩,⟨Z1614,(R Z5263 u86 86),Z1614,Z1614⟩,⟨(R u111 Z2332 111),(R Z5698 u100 100),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6847 u28 28) u68 68),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4528,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z5453 u100 100),Z1827,Z1827⟩,⟨(R u52 Z2561 52),Z5792,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3579,Z6955,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,Z7239,(R u65 Z68 65)⟩,⟨Z1086,(R Z4782 u86 86),Z1086,Z1086⟩,⟨Z2058,(R Z5572 u93 93),Z2058,Z2058⟩,⟨Z2825,Z6329,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4216 u86 86),Z7515,(R u71 Z363 71)⟩,⟨Z1372,Z4892,Z1372,Z1372⟩,⟨(R u111 Z2233 111),(R Z5648 u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2957 121),(R Z6781 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z564,(R Z4428 u96 96),Z7777,Z564⟩,⟨(R u65 Z1701 65),(R Z5288 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2429 111),Z5718,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3351,(R Z6870 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4582,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨(R u52 Z2623 52),Z5818,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3633,(R Z6997 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7302,Z194⟩,⟨(R u7 Z1148 7),(R Z4822 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R (R Z5591 u96 96) u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2855,(R Z6713 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),(R Z4316 u93 93),Z7582,(R u65 Z422 65)⟩,⟨Z1392,(R Z5219 u86 86),Z1392,Z1392⟩,⟨Z2256,(R Z5665 u100 100),Z2256,Z2256⟩,⟨(R u57 Z3032 57),(R Z6801 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z598 u68 68),(R Z4451 u96 96),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨Z1757,(R Z5310 u86 86),Z1757,Z1757⟩,⟨(R u111 Z2449 111),Z5752,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3425,Z6897,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z853 65),Z4644,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z5498,Z1923,Z1923⟩,⟨(R u52 Z2667 52),Z5838,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3679,Z7060,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,Z7119,(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z4688,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5523 u93 93) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2719,Z5871,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4006,Z7419,(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z4843 u100 100),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2161,(R Z5615 u96 96),Z2161,Z2161⟩,⟨(R u52 Z2879 52),(R Z6739 u68 68),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z503,Z4360,(R Z7648 u28 28),Z503⟩,⟨Z1569,(R (R Z5249 u86 86) u100 100),Z1569,Z1569⟩,⟨(R Z2289 u100 100),(R Z5686 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6829 u28 28) u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4492 u100 100),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1814 u100 100),(R Z5440 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2518 57),Z5774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6932,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,Z7198,(R u65 Z33 65)⟩,⟨Z1044,Z4724,Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z5557 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6173,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4042,(R Z7491 u28 28),Z334⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4875,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u111 Z2216 111),(R Z5636 u96 96),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2937 57),(R Z6760 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z544,(R Z4404 u93 93),(R Z7734 u28 28),Z544⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5267 u86 86),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5702 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u111 Z3257 111),(R Z6851 u68 68),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4544,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨Z2579,Z5796,Z2579,Z2579⟩,⟨Z3594,Z6965,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3860,Z7267,(R Z87 u68 68)⟩,⟨(R Z1100 u30 30),Z4802,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2071,(R Z5578 u93 93),Z2071,Z2071⟩,⟨Z2832,(R Z6409 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z370 71),(R Z4227 u86 86),(R Z7523 u28 28),(R u71 Z370 71)⟩,⟨Z1376,Z4899,Z1376,Z1376⟩,⟨Z2244,(R Z5653 u100 100),Z2244,Z2244⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6785 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z576,(R Z4434 u96 96),Z7804,Z576⟩,⟨Z1723,(R Z5292 u86 86),Z1723,Z1723⟩,⟨(R u111 Z2433 111),Z5729,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩,⟨⟨(R Z809 u96 96),Z4594,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1898,Z5485,Z1898,Z1898⟩,⟨Z2652,Z5823,Z2652,Z2652⟩,⟨Z3645,Z7038,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7333 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4826 u96 96) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R (R Z5595 u96 96) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2859,(R Z6718 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4322 u100 100),(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨Z1430,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1430,Z1430⟩,⟨Z2260,(R Z5669 u100 100),Z2260,Z2260⟩,⟨(R u121 Z3046 121),(R Z6807 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R Z4459 u96 96),Z625,Z625⟩,⟨(R Z1761 u100 100),(R Z5421 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u111 Z2453 111),Z5757,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3434,Z6904,Z3434,Z3434⟩⟩,⟨⟨Z864,Z4652,Z864,Z864⟩,⟨Z1930,Z5502,Z1930,Z1930⟩,⟨(R u52 Z2671 52),Z5844,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3696,Z7068,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7130 u28 28),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4696,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1987 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,(R Z5971 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4016,Z7435,(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z4847 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z5623 u96 96),Z2171,Z2171⟩,⟨(R u52 Z2890 52),(R Z6743 u68 68),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z517,Z4368,Z7669,Z517⟩,⟨Z1597,(R (R Z5253 u86 86) u100 100),Z1597,Z1597⟩,⟨(R Z2293 u100 100),(R Z5690 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6835 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4500 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5445 u100 100),Z1819,Z1819⟩,⟨(R u121 Z2542 121),Z5781,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z6937,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,Z7211,(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),(R Z4769 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2041,(R Z5563 u93 93),Z2041,Z2041⟩,⟨(R u62 Z2780 62),Z6217,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4195 u86 86),Z7497,(R u7 Z338 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4883,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u111 Z2221 111),(R Z5640 u96 96),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2941 57),(R Z6770 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,(R Z4415 u93 93),(R Z7743 u28 28),Z548⟩,⟨(R u1 Z1666 1),(R Z5271 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5706 u100 100),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3321,(R Z6857 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z770 14),Z4556,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u52 Z1835 52),Z5468,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5807,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7293,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z4809,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u100 100),(R Z5583 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2839,Z6497,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),(R Z4236 u86 86),Z7538,(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5209 u86 86) u96 96),Z1381,Z1381⟩,⟨Z2248,(R Z5657 u100 100),Z2248,Z2248⟩,⟨Z3018,(R Z6789 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z584,(R Z4440 u96 96),Z7823,Z584⟩,⟨Z1729,(R Z5299 u86 86),Z1729,Z1729⟩,⟨(R u111 Z2438 111),Z5738,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,Z5489,Z1905,Z1905⟩,⟨Z2658,Z5830,Z2658,Z2658⟩,⟨Z3661,Z7048,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3947,(R Z7355 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z4830 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5602 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2864,(R Z6722 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u14 Z453 14),Z4343,(R Z7596 u28 28),(R u14 Z453 14)⟩,⟨Z1461,(R (R Z5234 u86 86) u93 93),Z1461,Z1461⟩,⟨Z2266,(R Z5673 u100 100),Z2266,Z2266⟩,⟨(R u121 Z3056 121),(R Z6811 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4464 u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1765,(R Z5425 u93 93),Z1765,Z1765⟩,⟨(R (R Z2477 u47 47) u64 64),Z5761,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4660,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1945,Z5507,Z1945,Z1945⟩,⟨(R u52 (R u20 Z2675 20) 52),Z5850,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3713,(R Z7072 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7077,(R u1 Z6 1)⟩,⟨Z932,Z4668,Z932,Z932⟩,⟨Z1954,(R (R Z5514 u93 93) u96 96),Z1954,Z1954⟩,⟨(R u52 Z2680 52),Z5858,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z270,Z3991,Z7398,Z270⟩,⟨Z1182,(R Z4836 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5608 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2872,(R Z6727 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u90 Z480 90),Z4352,Z7614,(R u90 Z480 90)⟩,⟨(R Z1472 u30 30),(R (R Z5241 u86 86) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2274,(R Z5678 u100 100),Z2274,Z2274⟩,⟨Z3071,(R Z6818 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z657 14),(R Z4476 u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1788,(R (R Z5431 u96 96) u100 100),Z1788,Z1788⟩,⟨(R u111 Z2487 111),Z5767,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,Z7154,(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4704,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u71 Z2010 71),(R Z5544 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2757,(R Z6003 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),Z4027,(R Z7447 u28 28),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z4861,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5629 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6751 u68 68),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z529,(R Z4380 u93 93),(R Z7691 u28 28),Z529⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5258 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R Z2319 u47 47),(R Z5695 u100 100),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3211,(R (R Z6842 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z736 71),Z4516,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u52 Z1824 52),(R Z5450 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2551 121),Z5788,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6942,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,Z7223,(R u1 Z44 1)⟩,⟨Z1079,(R Z4777 u86 86),Z1079,Z1079⟩,⟨Z2052,(R Z5569 u93 93),Z2052,Z2052⟩,⟨(R u62 Z2789 62),(R Z6311 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4204 u86 86) u96 96),Z7508,(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z4888,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2228 111),(R Z5645 u96 96),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2948 57),(R Z6775 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z557,(R (R Z4423 u96 96) u100 100),Z7769,Z557⟩,⟨(R u65 Z1695 65),(R Z5282 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5712,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3337,(R Z6865 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z783,Z4571,Z783,Z783⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨(R u52 Z2618 52),Z5814,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3618,(R Z6992 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3876,Z7299,(R u20 Z155 20)⟩,⟨(R u7 Z1143 7),(R Z4817 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R (R Z5588 u96 96) u100 100),Z2083,Z2083⟩,⟨Z2852,Z6633,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),(R Z4251 u86 86),(R Z7578 u28 28),(R u65 Z415 65)⟩,⟨Z1389,(R Z5216 u86 86),Z1389,Z1389⟩,⟨Z2253,(R Z5662 u100 100),Z2253,Z2253⟩,⟨(R u57 Z3029 57),(R (R Z6796 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z594 u68 68),(R Z4447 u96 96),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1746,(R Z5306 u86 86),Z1746,Z1746⟩,⟨(R u111 Z2444 111),Z5747,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),Z4636,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,Z5494,Z1920,Z1920⟩,⟨(R Z2663 u116 116),Z5835,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3672,Z7056,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7097 u28 28),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),Z4680,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1973 u118 118),(R (R Z5519 u93 93) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u52 (R u20 Z2684 20) 52),Z5866,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z3999 u96 96),Z7412,(R (R Z298 u78 78) u86 86)⟩,⟨(R u20 Z1200 20),(R Z4840 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2157,(R Z5612 u96 96),Z2157,Z2157⟩,⟨Z2876,(R Z6735 u68 68),Z2876,Z2876⟩⟩,⟨⟨(R Z488 u78 78),Z4356,Z7638,(R Z488 u78 78)⟩,⟨Z1558,(R (R Z5246 u86 86) u96 96),Z1558,Z1558⟩,⟨Z2281,(R Z5682 u100 100),Z2281,Z2281⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6822 u68 68),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4484 u100 100),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1805,(R Z5437 u96 96),Z1805,Z1805⟩,⟨Z2507,Z5771,Z2507,Z2507⟩,⟨Z3500,Z6925,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7189,(R u65 Z30 65)⟩,⟨Z1032,Z4716,Z1032,Z1032⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5550 u93 93),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6059,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4036,Z7469,(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4867,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2209,(R Z5633 u96 96),Z2209,Z2209⟩,⟨(R u57 Z2933 57),(R Z6757 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z540,(R Z4399 u93 93),Z7723,Z540⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5264 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2334 111),(R Z5699 u100 100),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3254 111),(R Z6848 u68 68),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u71 Z745 71),Z4532,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1828 52),Z5455,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2563 52),Z5793,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3589,Z6959,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7248 u28 28),(R u65 Z69 65)⟩,⟨Z1088,(R Z4799 u93 93),Z1088,Z1088⟩,⟨Z2059,(R Z5574 u93 93),Z2059,Z2059⟩,⟨Z2826,Z6333,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),(R Z4219 u86 86),Z7518,(R u71 Z364 71)⟩,⟨Z1373,Z4896,Z1373,Z1373⟩,⟨Z2239,(R Z5650 u96 96),Z2239,Z2239⟩,⟨(R u121 Z2961 121),(R Z6782 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4430 u96 96),Z7778,(R Z572 u28 28)⟩,⟨(R u65 Z1703 65),(R Z5289 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2430 111),Z5719,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3352,(R Z6874 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z806 u78 78),Z4584,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1893,Z5480,Z1893,Z1893⟩,⟨Z2625,Z5820,Z2625,Z2625⟩,⟨Z3635,Z7018,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,Z7303,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4823 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R (R Z5592 u96 96) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2856,(R Z6715 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z424 65),(R Z4318 u96 96),Z7584,(R u65 Z424 65)⟩,⟨Z1393,(R Z5220 u86 86),Z1393,Z1393⟩,⟨Z2257,(R Z5666 u100 100),Z2257,Z2257⟩,⟨(R u57 Z3033 57),(R Z6802 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R Z4452 u96 96),Z599,Z599⟩,⟨Z1758,(R Z5312 u86 86),Z1758,Z1758⟩,⟨(R u111 Z2450 111),Z5753,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨(R u52 Z2668 52),Z5839,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3689,Z7061,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7124,(R u1 Z18 1)⟩,⟨Z969,Z4691,Z969,Z969⟩,⟨Z1977,(R (R Z5524 u93 93) u100 100),Z1977,Z1977⟩,⟨Z2722,Z5872,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z318 71),Z4008,(R Z7424 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z4844 u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2162,(R Z5616 u96 96),Z2162,Z2162⟩,⟨(R u52 Z2884 52),(R Z6740 u68 68),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z512,Z4362,Z7654,Z512⟩,⟨Z1574,(R (R Z5250 u86 86) u100 100),Z1574,Z1574⟩,⟨(R Z2290 u100 100),(R Z5687 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6830 u68 68),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z705,(R Z4494 u100 100),Z705,Z705⟩,⟨(R Z1815 u100 100),(R Z5441 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2535 121),Z5777,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z6933,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7202,(R u65 Z34 65)⟩,⟨Z1046,Z4728,Z1046,Z1046⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5558 u93 93),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R Z2771 u125 125),Z6175,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4044,Z7492,(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4877,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2217,(R Z5637 u96 96),Z2217,Z2217⟩,⟨(R u57 Z2938 57),(R Z6764 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z545,(R Z4408 u93 93),(R Z7736 u28 28),Z545⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5268 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),(R Z5703 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6852 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4548,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u52 Z1832 52),Z5465,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2585,Z5799,Z2585,Z2585⟩,⟨Z3595,Z6971,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7273,Z88⟩,⟨(R Z1101 u30 30),Z4804,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2072,(R Z5579 u93 93),Z2072,Z2072⟩,⟨Z2833,(R Z6411 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R Z386 u68 68),(R Z4228 u86 86),(R Z7524 u28 28),(R Z386 u68 68)⟩,⟨Z1377,Z4901,Z1377,Z1377⟩,⟨Z2245,(R Z5654 u100 100),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6786 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z578,(R Z4435 u96 96),Z7808,Z578⟩,⟨Z1724,(R Z5295 u86 86),Z1724,Z1724⟩,⟨(R u111 Z2434 111),Z5730,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4596,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1900,Z5486,Z1900,Z1900⟩,⟨Z2655,Z5824,Z2655,Z2655⟩,⟨Z3647,Z7042,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,Z7349,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4827 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R (R Z5596 u96 96) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2860,(R Z6719 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z431 65),Z4332,(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R u90 Z1436 90),(R (R Z5231 u86 86) u93 93),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2261,(R Z5670 u100 100),Z2261,Z2261⟩,⟨(R u121 Z3047 121),(R (R Z6808 u28 28) u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z638,(R Z4460 u96 96),Z638,Z638⟩,⟨(R Z1762 u100 100),(R Z5422 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2454,Z5758,Z2454,Z2454⟩,⟨Z3439,Z6905,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z877 20),Z4654,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1931,Z5503,Z1931,Z1931⟩,⟨(R u52 Z2672 52),Z5845,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3707,Z7069,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7133 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),Z4699,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2740,(R Z5979 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),Z4020,Z7440,(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4848 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2177,(R Z5624 u96 96),Z2177,Z2177⟩,⟨(R u52 Z2897 52),(R Z6744 u68 68),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z518,(R (R Z4371 u93 93) u96 96),Z7678,Z518⟩,⟨Z1598,(R (R Z5254 u86 86) u100 100),Z1598,Z1598⟩,⟨(R Z2294 u100 100),(R Z5691 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6838 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4504 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5446 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2544 121),Z5783,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3530,Z6938,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7215,(R u1 Z39 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4771 u86 86) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2042,(R Z5564 u93 93),Z2042,Z2042⟩,⟨(R u62 Z2781 62),Z6233,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4196 u86 86),Z7500,(R u7 Z339 7)⟩,⟨Z1341,Z4884,Z1341,Z1341⟩,⟨(R u111 Z2222 111),(R Z5641 u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2943 57),(R Z6771 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z550,(R Z4416 u93 93),(R Z7744 u28 28),Z550⟩,⟨(R u1 Z1672 1),(R Z5273 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2360 62),(R Z5707 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3323,(R Z6858 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z771 14),Z4562,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1836,Z5469,Z1836,Z1836⟩,⟨(R (R Z2610 u116 116) u122 122),Z5808,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3614,Z6978,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z4811,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u100 100),(R Z5584 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2848,Z6513,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z395 1),(R Z4240 u86 86),Z7547,(R u1 Z395 1)⟩,⟨Z1384,(R (R Z5210 u86 86) u100 100),Z1384,Z1384⟩,⟨Z2249,(R Z5658 u100 100),Z2249,Z2249⟩,⟨(R u57 Z3019 57),(R Z6792 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z585,(R Z4442 u96 96),Z7833,Z585⟩,⟨Z1734,(R Z5300 u86 86),Z1734,Z1734⟩,⟨(R u111 Z2439 111),Z5739,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z4616,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,Z5490,Z1909,Z1909⟩,⟨Z2659,Z5831,Z2659,Z2659⟩,⟨Z3663,Z7049,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z247,Z3966,(R Z7356 u28 28),Z247⟩,⟨(R u71 Z1172 71),(R Z4832 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R Z5603 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2865,(R Z6723 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R Z464 u26 26),Z4344,Z7598,(R Z464 u26 26)⟩,⟨Z1464,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1464,Z1464⟩,⟨Z2267,(R Z5674 u100 100),Z2267,Z2267⟩,⟨(R u121 Z3057 121),(R Z6812 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4467 u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1770,(R Z5426 u93 93),Z1770,Z1770⟩,⟨(R (R Z2478 u47 47) u64 64),Z5762,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3451,Z6912,Z3451,Z3451⟩⟩,⟨⟨Z917,Z4662,Z917,Z917⟩,⟨Z1948,Z5508,Z1948,Z1948⟩,⟨(R u52 (R u20 Z2676 20) 52),Z5852,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3715,Z7073,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,Z7078,(R u1 Z7 1)⟩,⟨Z943,Z4674,Z943,Z943⟩,⟨Z1957,(R (R Z5515 u93 93) u96 96),Z1957,Z1957⟩,⟨(R u52 (R u20 Z2681 20) 52),Z5860,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z3994 u93 93),(R Z7401 u28 28),(R (R Z294 u78 78) u86 86)⟩,⟨(R u20 Z1193 20),(R Z4837 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2131,(R Z5609 u96 96),Z2131,Z2131⟩,⟨Z2873,(R Z6731 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z481,Z4353,Z7622,Z481⟩,⟨Z1553,(R (R Z5242 u86 86) u96 96),Z1553,Z1553⟩,⟨Z2275,(R Z5679 u100 100),Z2275,Z2275⟩,⟨(R u52 Z3079 52),(R (R Z6819 u28 28) u68 68),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4478 u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1790,(R Z5433 u96 96),Z1790,Z1790⟩,⟨(R u111 Z2489 111),Z5768,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7158,(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4707,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5545 u93 93),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2758,Z6041,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),Z4028,(R Z7449 u28 28),(R u71 Z328 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4862,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5630 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6753 u68 68),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z531,(R Z4384 u93 93),(R Z7693 u28 28),Z531⟩,⟨(R Z1604 u96 96),(R Z5260 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2320,(R Z5696 u100 100),Z2320,Z2320⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6843 u28 28) u68 68),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4524,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z5451 u100 100),Z1825,Z1825⟩,⟨Z2556,Z5790,Z2556,Z2556⟩,⟨Z3574,Z6948,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z7226,(R u65 Z66 65)⟩,⟨Z1082,(R Z4778 u86 86),Z1082,Z1082⟩,⟨Z2053,(R Z5570 u93 93),Z2053,Z2053⟩,⟨(R u62 Z2790 62),Z6313,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4208 u86 86) u100 100),(R Z7512 u28 28),(R u7 Z344 7)⟩,⟨Z1369,Z4890,Z1369,Z1369⟩,⟨Z2230,(R Z5646 u96 96),Z2230,Z2230⟩,⟨(R u121 Z2955 121),(R Z6779 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z559,(R (R Z4424 u96 96) u100 100),Z7771,Z559⟩,⟨(R u65 Z1698 65),(R Z5283 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5713,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3339,(R Z6868 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z791,Z4572,Z791,Z791⟩,⟨Z1873,Z5476,Z1873,Z1873⟩,⟨(R u52 Z2619 52),Z5816,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3619,(R Z6993 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3877,Z7300,(R u20 Z161 20)⟩,⟨(R u7 Z1145 7),(R Z4820 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R Z5589 u96 96) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2853,Z6653,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z418 65),(R Z4252 u86 86),Z7579,(R u65 Z418 65)⟩,⟨Z1390,(R Z5217 u86 86),Z1390,Z1390⟩,⟨Z2254,(R Z5663 u100 100),Z2254,Z2254⟩,⟨(R u57 Z3030 57),(R Z6797 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z596 u68 68),(R Z4448 u96 96),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨Z1755,(R Z5307 u86 86),Z1755,Z1755⟩,⟨(R u111 Z2446 111),Z5748,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),Z4640,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z5496,Z1921,Z1921⟩,⟨(R Z2664 u116 116),Z5836,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3675,(R Z7058 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7100,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z4684,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5521 u93 93) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z5868,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4002 u100 100),(R Z7413 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z4841 u100 100),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2159,(R Z5613 u96 96),Z2159,Z2159⟩,⟨Z2877,(R Z6737 u68 68),Z2877,Z2877⟩⟩,⟨⟨Z493,Z4358,Z7639,Z493⟩,⟨Z1560,(R (R Z5247 u86 86) u100 100),Z1560,Z1560⟩,⟨Z2284,(R Z5684 u100 100),Z2284,Z2284⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6823 u68 68),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4486 u100 100),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1808,(R Z5438 u96 96),Z1808,Z1808⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z6927,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z7191,(R u65 Z31 65)⟩,⟨Z1038,Z4720,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5551 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6081,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4038,Z7470,(R u71 Z332 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4869,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2210 u47 47),(R Z5634 u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2935 57),(R Z6758 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z541,(R Z4400 u93 93),Z7729,Z541⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5265 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2336 111),(R Z5700 u100 100),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3255,(R Z6849 u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4535,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1829,Z5459,Z1829,Z1829⟩,⟨(R u52 Z2572 52),Z5794,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3591,Z6960,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7253 u28 28),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R Z4800 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2064,(R Z5575 u93 93),Z2064,Z2064⟩,⟨Z2827,Z6335,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),(R Z4223 u86 86),Z7521,(R u71 Z368 71)⟩,⟨Z1374,Z4897,Z1374,Z1374⟩,⟨Z2242,(R Z5651 u96 96),Z2242,Z2242⟩,⟨(R u121 Z2962 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z573,(R Z4431 u96 96),Z7798,Z573⟩,⟨(R u65 Z1704 65),(R Z5290 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2431 111),Z5720,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3353,(R Z6880 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4590,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1894,Z5482,Z1894,Z1894⟩,⟨Z2632,Z5821,Z2632,Z2632⟩,⟨Z3642,Z7027,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7322 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4824 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R (R Z5593 u96 96) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,(R Z6716 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),(R Z4319 u96 96),(R Z7588 u28 28),(R u65 Z427 65)⟩,⟨(R u90 Z1423 90),(R Z5221 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2258,(R Z5667 u100 100),Z2258,Z2258⟩,⟨(R u57 Z3034 57),(R Z6805 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4455 u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1759 u100 100),(R (R Z5418 u93 93) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u111 Z2451 111),Z5754,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3428,Z6902,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z856 65),Z4648,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5500,Z1925,Z1925⟩,⟨(R u52 Z2669 52),Z5840,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3690,Z7063,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7128 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),Z4692,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1981 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2723,(R Z5963 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),Z4010,Z7430,(R u71 Z319 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z4845 u100 100),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2164,(R Z5617 u96 96),Z2164,Z2164⟩,⟨(R u52 Z2885 52),(R Z6741 u68 68),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z514,Z4364,Z7656,Z514⟩,⟨Z1578,(R (R Z5251 u86 86) u100 100),Z1578,Z1578⟩,⟨Z2291,(R Z5688 u100 100),Z2291,Z2291⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6831 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4495 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1816 u100 100),(R Z5443 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2538 121),Z5778,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,Z6934,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7203,(R u1 Z36 1)⟩,⟨Z1062,Z4731,Z1062,Z1062⟩,⟨Z2030,(R Z5560 u93 93),Z2030,Z2030⟩,⟨(R u62 Z2774 62),(R Z6193 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4046,Z7494,(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),Z4881,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2219,(R Z5638 u96 96),Z2219,Z2219⟩,⟨(R u57 Z2939 57),(R Z6766 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z546,(R Z4411 u93 93),(R Z7737 u28 28),Z546⟩,⟨Z1659,(R Z5269 u86 86),Z1659,Z1659⟩,⟨(R u62 Z2354 62),(R Z5704 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,(R Z6855 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1833,Z5466,Z1833,Z1833⟩,⟨Z2596,Z5800,Z2596,Z2596⟩,⟨Z3596,(R Z6972 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7274,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z4807,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2076,(R Z5580 u93 93),Z2076,Z2076⟩,⟨Z2834,(R Z6493 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z387,(R Z4232 u86 86),(R Z7527 u28 28),Z387⟩,⟨Z1378,Z4903,Z1378,Z1378⟩,⟨Z2246,(R Z5655 u100 100),Z2246,Z2246⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6787 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z579,(R Z4436 u96 96),Z7814,Z579⟩,⟨Z1726,(R Z5296 u86 86),Z1726,Z1726⟩,⟨(R u111 Z2435 111),Z5732,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨Z811,Z4600,Z811,Z811⟩,⟨Z1902,Z5487,Z1902,Z1902⟩,⟨Z2656,Z5826,Z2656,Z2656⟩,⟨Z3651,(R Z7043 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R Z7353 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4828 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R (R Z5597 u96 96) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2862,(R Z6720 u68 68),Z2862,Z2862⟩⟩,⟨⟨Z436,Z4340,(R Z7592 u28 28),Z436⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5232 u86 86) u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2262,(R Z5671 u100 100),Z2262,Z2262⟩,⟨(R u121 Z3048 121),(R Z6809 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4461 u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1763,(R Z5423 u93 93),Z1763,Z1763⟩,⟨Z2472,Z5759,Z2472,Z2472⟩,⟨Z3443,Z6906,Z3443,Z3443⟩⟩,⟨⟨(R u90 Z899 90),Z4655,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1934,Z5504,Z1934,Z1934⟩,⟨(R u52 (R u20 Z2673 20) 52),Z5846,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z3708,Z7070,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7146,(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4700,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1993 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2741,(R Z5993 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z324 71),Z4022,(R Z7444 u28 28),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4850,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5626 u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z2902 u64 64),(R Z6747 u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z519,(R (R Z4372 u93 93) u96 96),(R Z7688 u28 28),Z519⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5255 u86 86) u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2295,(R Z5692 u100 100),Z2295,Z2295⟩,⟨(R u62 Z3182 62),(R (R Z6839 u28 28) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4506 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1821 52),(R Z5447 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2547 121),Z5784,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z6939,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,Z7216,(R u1 Z40 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4772 u86 86) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2044,(R Z5565 u93 93),Z2044,Z2044⟩,⟨(R u62 Z2783 62),Z6273,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4199 u86 86) u93 93),Z7501,(R u7 Z340 7)⟩,⟨Z1355,Z4885,Z1355,Z1355⟩,⟨Z2223,(R Z5642 u96 96),Z2223,Z2223⟩,⟨(R u57 Z2945 57),(R Z6772 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,(R Z4419 u93 93),(R Z7749 u28 28),Z551⟩,⟨(R u65 Z1689 65),(R Z5275 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2362 62),Z5708,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,(R Z6859 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z773 14),Z4564,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u52 Z1837 52),Z5470,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5809,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3615,(R Z6982 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,Z7295,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z4812,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2080,(R Z5585 u93 93),Z2080,Z2080⟩,⟨Z2849,(R Z6535 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z396 1),(R Z4244 u86 86),Z7548,(R u1 Z396 1)⟩,⟨Z1386,(R Z5211 u86 86),Z1386,Z1386⟩,⟨Z2250,(R Z5659 u100 100),Z2250,Z2250⟩,⟨(R u57 Z3020 57),(R Z6793 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z588,(R Z4443 u96 96),Z7845,Z588⟩,⟨Z1735,(R Z5301 u86 86),Z1735,Z1735⟩,⟨(R u111 Z2440 111),Z5740,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,Z5491,Z1911,Z1911⟩,⟨(R Z2660 u116 116),Z5832,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3665,Z7053,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z3983 u86 86),(R Z7358 u28 28),(R u14 Z262 14)⟩,⟨(R u71 Z1174 71),(R Z4833 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z5604 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2866,(R Z6724 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u90 Z469 90),Z4348,Z7601,(R u90 Z469 90)⟩,⟨(R Z1469 u30 30),(R (R Z5236 u86 86) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2269,(R Z5675 u100 100),Z2269,Z2269⟩,⟨(R u121 Z3058 121),(R Z6813 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4468 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,(R Z5427 u93 93),Z1773,Z1773⟩,⟨(R (R Z2479 u47 47) u64 64),Z5763,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3452,Z6917,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z919 20),Z4664,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1949,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1949,Z1949⟩,⟨(R u52 Z2677 52),Z5854,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3716,Z7074,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38392 ok38392)
