import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s33522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 116561923440716) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 6493992588950267789338) (lf 44535120453641) (lf 44535120453641)) (lf 135805726941351)) (node (node (lf 112710479093893) (lf 8265123213309972791320) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 5682227753418909384712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843385361) (lf 7453376409769309945894) (lf 62127843385361) (lf 62127843385361)) (lf 131957436268774)) (node (node (lf 47832447000599) (lf 8855355982071061905448) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 8560226073697495678984) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 8191264204709729747014) (lf 48934106603593) (lf 48934106603593)) (lf 3178761)) (node (node (lf 1279039888305635340) (lf 117659824472116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325111) (lf 7674521155976508391444) (lf 12819325111) (lf 12819325111)) (lf 123710025179345) (lf 3293511))) (node (node (node (lf 1597603) (lf 7822122132363240767512) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 8486529211176512684116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99135754527527676485861384) (lf 8191147090228696973344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129454227529)) (node (node (lf 2214731785) (lf 139648178307096) (lf 2214731785) (lf 2214731785)) (node (lf 3020251149) (lf 7969669054559328321544) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 7231979457584931782704) (lf 14295916691) (lf 14295916691)) (lf 974947)) (node (node (lf 963870386017198226) (lf 6863008545114027376684) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309015) (lf 7969660049559096819724) (lf 4228309015) (lf 4228309015)) (node (lf 1008925627905638552) (lf 8560262142076933308496) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227927)) (node (node (lf 1564827) (lf 102266795671606) (lf 1564827) (lf 1564827)) (node (lf 15235326147) (lf 7231979442191768993812) (lf 15235326147) (lf 15235326147)) (lf 15772459235) (lf 3359063))) (node (node (node (lf 11074117765) (lf 7895981166252251250712) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 128657222615126) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 7305658340891777351716) (lf 44535388921869) (lf 44535388921869)) (lf 7449960523)) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 6494001586253917896712) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 8191327243009885143088) (lf 119311307415701) (lf 119311307415701)) (lf 8523800631)) (node (node (lf 119307280507029) (lf 117659287601196) (lf 119307280507029) (lf 119307280507029)) (node (lf 450585) (lf 7231844329804901122060) (lf 450585) (lf 450585)) (lf 999919527894007962) (lf 3227941)) (node (node (lf 123156108116120) (lf 126456051843126) (lf 123156108116120) (lf 123156108116120)) (node (lf 125908377247941) (lf 8781623037976501747732) (lf 125908377247941) (lf 125908377247941)) (lf 128108474425509) (lf 3440993))) (node (node (node (lf 79791760605869320014209030) (lf 9371783742546483036184) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 128657893703776) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362968211596) (lf 7969930278730879074340) (lf 114362968211596) (lf 114362968211596)) (lf 925741)) (node (node (lf 117108525670547) (lf 7527046293573482151976) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 7969849198544423469064) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 8191327250706466537534) (lf 119311441748119) (lf 119311441748119)) (lf 1720444884026638398)) (node (node (lf 10404369013426299748362) (lf 9371765743541136310324) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 855786745484361882) (lf 7231979437793722482700) (lf 855786745484361882) (lf 855786745484361882)) (lf 140202833862871) (lf 3522869)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 7969849206241004863510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798886) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 10469212171) (lf 155659) (lf 155659)) (node (lf 8412526040113757855906) (lf 8634103159368411021388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 7231979445490303877146) (lf 48933703852101) (lf 48933703852101)) (lf 9076870068535266394278)) (node (node (lf 112161729912964) (lf 8486511163792654336024) (lf 112161729912964) (lf 112161729912964)) (node (lf 129205167022243) (lf 6493884492663606050824) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353741) (lf 7969786166841337839658) (lf 132506252353741) (lf 132506252353741)) (lf 7584211025)) (node (node (lf 10256777044238889312262) (lf 8486466136592473571368) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1482805) (lf 5534689831825006821388) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 8191291226307494019142) (lf 48934106505241) (lf 48934106505241)) (lf 3326217)) (node (node (lf 86322065875085) (lf 8486529193584326639668) (lf 86322065875085) (lf 86322065875085)) (node (lf 139650796044470) (lf 7010456383720266088468) (lf 139650796044470) (lf 139650796044470)) (lf 123709958062288) (lf 3457353))) (node (node (node (lf 2483101701) (lf 8486204919017992585240) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 128657088397396) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 8191210140623480274976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13282128667113555558440)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 6051252706886319079432) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 8560145030894435418160) (lf 14698569923) (lf 14698569923)) (lf 679987)) (node (node (lf 2214797335) (lf 102266124582956) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 6051207673089068548108) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 8781695132953935151192) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 1827007) (lf 112162400469046) (lf 1827007) (lf 1827007)) (node (lf 14161633475) (lf 8191210134026410508308) (lf 14161633475) (lf 14161633475)) (lf 15504007363) (lf 3490135))) (node (node (node (lf 13221798021) (lf 9371720692151699734552) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 8412724223781565628506) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448837) (lf 8560054952304818077732) (lf 5436448837) (lf 5436448837)) (lf 131407411765419)) (node (node (lf 46732801122323) (lf 117658213859356) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 7969741112153366380552) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 7969876249829001691198) (lf 117112082825364) (lf 117112082825364)) (lf 17114783975)) (node (node (lf 88520954912905) (lf 8855464070661142249516) (lf 88520954912905) (lf 88520954912905)) (node (lf 335897) (lf 7010501415318493364236) (lf 335897) (lf 335897)) (lf 69825498701915) (lf 3227943)) (node (node (lf 2886000675) (lf 12482838586) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 7969714098252183502870) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 127558718603428) (lf 3391845))) (node (node (node (lf 11275411588) (lf 10201137176) (lf 11275411588) (lf 11275411588)) (node (lf 97318121808009) (lf 126459138850916) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 7305703377987562766374) (lf 7449747535) (lf 7449747535)) (lf 1957999)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (node (lf 16107577512) (lf 7305793433487435923464) (lf 16107577512) (lf 16107577512)) (node (lf 135804250415303) (lf 8781695118660283990078) (lf 135804250415303) (lf 135804250415303)) (lf 140203773386943)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482925) (lf 8560145011103226118156) (lf 1482925) (lf 1482925)) (lf 14967070935) (lf 3440955)) (node (node (lf 88255274378863047984037892) (lf 1008923970718318664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 7969930271034297679894) (lf 127008023044291) (lf 127008023044291)) (lf 131407277777123) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 15301640199) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 8855491109851092566092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933166948361) (lf 8560172040397571784730) (lf 48933166948361) (lf 48933166948361)) (lf 9076870067985174806694)) (node (node (lf 385041) (lf 8634103130781108699160) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 5903624711100845686792) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16107962577) (lf 8560145027595900534826) (lf 16107962577) (lf 16107962577)) (lf 132507192074449)) (node (node (lf 118207768879251) (lf 123156577386536) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 6124985642184786214924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287234073) (lf 8781623065464292442182) (lf 53332287234073) (lf 53332287234073)) (lf 3162383)) (node (node (lf 10805813389) (lf 9371972909123995729972) (lf 10805813389) (lf 10805813389)) (node (lf 401441) (lf 6051252713483388846100) (lf 401441) (lf 401441)) (lf 123709555343520) (lf 3244369))) (node (node (node (lf 4630618117) (lf 6862945483724127797272) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999074) (lf 8855419057754612645974) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 129207314768067) (lf 8560172043696106668064) (lf 129207314768067) (lf 129207314768067)) (lf 132506789404841)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (node (lf 11611234445) (lf 7305631303900850290696) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 7969876242132420296752) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 2214797333) (lf 1080958476085690412) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220161190) (lf 6125012663782550487052) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1558295504352788506) (lf 3391773)) (node (node (lf 53328528777241) (lf 117659958689846) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 7969885233938512265236) (lf 46734412161093) (lf 46734412161093)) (lf 8634112179769926238370) (lf 3440987))) (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 126458467762266) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 8560081973902582349860) (lf 114912724082885) (lf 114912724082885)) (lf 130857655943338)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719405) (lf 7231916385199915925512) (lf 3288719405) (lf 3288719405)) (node (lf 52232775720983) (lf 7674737351848366751806) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943)) (node (node (lf 720660063086346376) (lf 8855491092258906521644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 7305676342096147333132) (lf 34638576050203) (lf 34638576050203)) (lf 69825364418639) (lf 3195179)) (node (node (lf 15235063971) (lf 117660227125306) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 7010501420816051503126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 3408231))) (node (node (node (lf 221195) (lf 112160387203096) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 139653278580836) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 7305766428382346068006) (lf 7449731143) (lf 7449731143)) (lf 69826438324327)) (node (node (lf 117110136348821) (lf 9371765736944066543656) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 7453376393276635529224) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 8560181070686570725444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140203706269886)) (node (node (lf 120409073868947) (lf 12080185396) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 7969885229540465754124) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3350935)) (node (node (lf 125905424130211) (lf 15033172040) (lf 125905424130211) (lf 125905424130211)) (node (lf 15436792007) (lf 6051252716781923729434) (lf 15436792007) (lf 15436792007)) (lf 131407277777095) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 6198808653873847435288) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 8855401042256591503444) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 7010510433512864399392) (lf 57729796874249) (lf 57729796874249)) (lf 57731273498665)) (node (node (lf 9961593105863934033926) (lf 126454038577176) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 26941055131661) (lf 7969660047360073564168) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7969885246033140170794) (lf 6107619411) (lf 6107619411)) (lf 132507124957392)) (node (node (lf 12282159251) (lf 131952670539816) (lf 12282159251) (lf 12282159251)) (node (lf 12148056213) (lf 7231790286609372577804) (lf 12148056213) (lf 12148056213)) (node (lf 123709622509721) (lf 8191291228506517274698) (lf 123709622509721) (lf 123709622509721)) (lf 3293455)) (node (node (lf 1319063) (lf 131953475846196) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 7305631310497920057364) (lf 5033746499) (lf 5033746499)) (lf 7181492323) (lf 3424597))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 123159664394326) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995074) (lf 7969930276531855818784) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 128108541542568)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 11611185293) (lf 6272631650169745866760) (lf 11611185293) (lf 11611185293)) (node (lf 1531272257522401300) (lf 7969885249331675054128) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 135255098540210)) (node (node (lf 48930482233353) (lf 8855355984270085161004) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 7969687071156861091852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122060489244874) (lf 3178785)) (node (node (lf 10805813401) (lf 123157516910646) (lf 10805813401) (lf 10805813401)) (node (lf 97926681079912863791333380) (lf 7969903248337021779988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731139018789) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 100065759117336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 139652607492186) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362968260804) (lf 8560172045895129923620) (lf 114362968260804) (lf 114362968260804)) (lf 876621)) (node (node (lf 83418980732527781374738436) (lf 126454307012636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288702993) (lf 8560081958509419560968) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 7969903271426765963326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 139649520484396) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1414162721943142426) (lf 7010555458514021908492) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 12913288357932668993614) (lf 3375413)) (node (node (lf 12013887651) (lf 9371972912422530613306) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7010555464011580047382) (lf 56630151028807) (lf 56630151028807)) (lf 57731273252903) (lf 3309929))) (node (node (node (lf 42334217805837) (lf 8043744270026546003992) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915941000) (lf 131957099724906) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62127843418185) (lf 7305793449980110340134) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735787)) (node (node (lf 7822230220957885309074) (lf 918826688061177896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 8560181037701221892104) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 8191327254005001420868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 18143888236557) (lf 8043735278220454035508) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341879) (lf 5682272796012252938260) (lf 8523341879) (lf 8523341879)) (lf 1585320401457315920) (lf 3227973)) (node (node (lf 125905692598437) (lf 1080992560946430024) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 7010483408616565243930) (lf 57729259987013) (lf 57729259987013)) (lf 128108608413863) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 117661435084876) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 7453250302382673575962) (lf 57730333745223) (lf 57730333745223)) (lf 131407143297191)) (node (node (lf 112711552835717) (lf 119856968712216) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 5903588682303826657288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 7674737338654227218470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 139654084813030)) (node (node (lf 10256632912558071889926) (lf 112161460944936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550824099) (lf 8191327221019652587528) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 8560199086184591867974) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 1279038238836817932) (lf 119858847760436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866551) (lf 7969669061156398088212) (lf 140200551866551) (lf 140200551866551)) (lf 123710025179297) (lf 3342663))) (node (node (node (lf 106663500726404) (lf 7895909108658213191704) (lf 106663500726404) (lf 106663500726404)) (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7231979448788838760480) (lf 1663051) (lf 1663051)) (lf 62129454227497)) (node (node (lf 3288473609) (lf 8264898035527627112476) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 8559964864919107715080) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 7305766433879904206896) (lf 14698602707) (lf 14698602707)) (lf 974931)) (node (node (lf 1253401) (lf 7527091331768779194412) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 8191020978444014092300) (lf 3691307031) (lf 3691307031)) (node (lf 119311374647448) (lf 8560289163674697580624) (lf 119311374647448) (lf 119311374647448)) (lf 3277079)) (node (node (lf 1826971) (lf 963870381587365942) (lf 1826971) (lf 1826971)) (node (lf 13624729795) (lf 7305766418486741418004) (lf 13624729795) (lf 13624729795)) (lf 15369789635) (lf 3408215))) (node (node (node (lf 13221601413) (lf 8043555118842196099096) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 131955757547606) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996997) (lf 7969741127546529169444) (lf 5167996997) (lf 5167996997)) (lf 7181262891)) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 7231871349203642138632) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708356) (lf 8781695110963702595632) (lf 118761551708356) (lf 118761551708356)) (lf 7986798679)) (node (node (lf 88520954929289) (lf 119858310889516) (lf 88520954929289) (lf 88520954929289)) (node (lf 434217) (lf 7305631306099873546252) (lf 434217) (lf 434217)) (lf 1826911) (lf 3309861)) (node (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 5903651740395191353366) (lf 117111747289221) (lf 117111747289221)) (lf 125909316706469) (lf 3490145))) (node (node (node (lf 92919001325701) (lf 954846689523990552) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 131956428636256) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 8191327236412815376420) (lf 5436465227) (lf 5436465227)) (lf 827469)) (node (node (lf 117110136283283) (lf 7895981175048344272936) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879678120) (lf 8191210127429340741640) (lf 11879678120) (lf 11879678120)) (node (lf 122610110881991) (lf 8560262132181328658494) (lf 122610110881991) (lf 122610110881991)) (lf 140204310388959)) (node (node (lf 10537361555) (lf 7822257255745224917044) (lf 10537361555) (lf 10537361555)) (node (lf 1532085) (lf 7674701295563557027852) (lf 1532085) (lf 1532085)) (lf 15101321431) (lf 3309881)) (node (node (lf 55528894308389) (lf 981896874993221704) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 8560145016600784257046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108202919607636519910162470) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 11274616843) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 8855464088253328293964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 7969849208440028119066) (lf 57729796874309) (lf 57729796874309)) (lf 8781695141208057757862)) (node (node (lf 112161730035853) (lf 8855446045267516456984) (lf 112161730035853) (lf 112161730035853)) (node (lf 102266125508770) (lf 7305541231908302716936) (lf 102266125508770) (lf 102266125508770)) (node (lf 131956429430988) (lf 8560081977201117233194) (lf 131956429430988) (lf 131956429430988)) (lf 62129856913457)) (node (node (lf 10256777044238822162438) (lf 117659019165736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557187621) (lf 5682263784414951669772) (lf 3557187621) (lf 3557187621)) (node (lf 53332287332425) (lf 8560226107782356140102) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 10537361557) (lf 8634103146174271488052) (lf 10537361557) (lf 10537361557)) (node (lf 516145) (lf 7231817312605183361044) (lf 516145) (lf 516145)) (lf 123709958062240) (lf 3162443))) (node (node (node (lf 4630585349) (lf 8633778871607937433624) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 131955623329876) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 8560145022098342395936) (lf 120410282221763) (lf 120410282221763)) (lf 13282160193960348811304)) (node (node (lf 5436219409) (lf 810733699665920028) (lf 5436219409) (lf 5436219409)) (node (lf 11879686315) (lf 6493974564656153624584) (lf 11879686315) (lf 11879686315)) (node (lf 14698569875) (lf 8781505959779352690736) (lf 14698569875) (lf 14698569875)) (lf 1666396739890462770)) (node (node (lf 1677910025) (lf 9371783753541599313964) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 6272568601973985820684) (lf 105015642742935) (lf 105015642742935)) (lf 52232909840411) (lf 3195163)) (node (node (lf 999903581619568790) (lf 8265096208204882935862) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235375299) (lf 8560145015501272629268) (lf 15235375299) (lf 15235375299)) (lf 15504007331) (lf 3342681))) (node (node (node (lf 7231862348606289805445) (lf 810731500642664472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 8855446081551400173658) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 7010555471708161441828) (lf 44535388872717) (lf 44535388872717)) (lf 129207851638955)) (node (node (lf 29139004497941) (lf 119857237147676) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 8560036922513145774088) (lf 7449468967) (lf 7449468967)) (node (lf 118761551593620) (lf 8191237178713918963774) (lf 118761551593620) (lf 118761551593620)) (lf 17114783959)) (node (node (lf 119307817394325) (lf 125355869110316) (lf 119307817394325) (lf 119307817394325)) (node (lf 1405152774043533336) (lf 7969732107153134878732) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 53332690001999) (lf 3260711)) (node (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 6125057705276382412822) (lf 954875284410613892) (lf 954875284410613892)) (lf 1044961022799544484) (lf 3424613))) (node (node (node (lf 92369178402948) (lf 1143997876692123672) (lf 92369178402948) (lf 92369178402948)) (node (lf 128104984289445) (lf 8855491123045232099428) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989323) (lf 7969786164642314584102) (lf 6375989323) (lf 6375989323)) (lf 62129856929895)) (node (node (lf 117108257235077) (lf 6863008542915004121128) (lf 117108257235077) (lf 117108257235077)) (node (lf 131953275011240) (lf 7674728314962298044424) (lf 131953275011240) (lf 131953275011240)) (node (lf 119311441649815) (lf 7453376426261984362564) (lf 119311441649815) (lf 119311441649815)) (lf 140204243271902)) (node (node (lf 12550627475) (lf 9371783757939645825076) (lf 12550627475) (lf 12550627475)) (node (lf 1482909) (lf 8781505939988143390732) (lf 1482909) (lf 1482909)) (lf 17114587355) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 1035945568885194824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14362927298) (lf 8191327228716233981974) (lf 14362927298) (lf 14362927298)) (lf 128108608643271) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 16107044871) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 128656551526476) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8191327230915257237530) (lf 57729259970569) (lf 57729259970569)) (lf 1908841)) (node (node (lf 647185) (lf 8855464059666025971736) (lf 647185) (lf 647185)) (node (lf 128655344099490) (lf 7010429355525432049672) (lf 128655344099490) (lf 128655344099490)) (node (lf 1728595) (lf 8781505956480817807402) (lf 1728595) (lf 1728595)) (lf 132507192074417)) (node (node (lf 12282175639) (lf 125355600674856) (lf 12282175639) (lf 12282175639)) (node (lf 12148170917) (lf 6272559594774731063308) (lf 12148170917) (lf 12148170917)) (node (lf 12691792317210438467608) (lf 8560289158177139441734) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211535)) (node (node (lf 10537312397) (lf 126455917625396) (lf 10537312397) (lf 10537312397)) (node (lf 175926021586976) (lf 6125039689778361270292) (lf 175926021586976) (lf 175926021586976)) (lf 1859683) (lf 3342673))) (node (node (node (lf 2483200005) (lf 756688305114120216) (lf 2483200005) (lf 2483200005)) (node (lf 126456052383911) (lf 119861129461846) (lf 126456052383911) (lf 126456052383911)) (node (lf 119860459299010) (lf 7674737335355692335136) (lf 119860459299010) (lf 119860459299010)) (lf 132506789388457)) (node (node (lf 1812127763) (lf 6863008536317934354460) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 7674566185375712411656) (lf 11879686309) (lf 11879686309)) (node (lf 1531272257522516036) (lf 8560172052492199690288) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1859795)) (node (node (lf 1677893641) (lf 11543314476) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161174) (lf 7010456379322219577356) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122610245066955) (lf 3440925)) (node (node (lf 6509830173) (lf 119858981978166) (lf 6509830173) (lf 6509830173)) (node (lf 55530505183301) (lf 8191246162823429537812) (lf 55530505183301) (lf 55530505183301)) (lf 1876069) (lf 3490139))) (node (node (node (lf 581639) (lf 9371756720948718764056) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 128657491050586) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 7231979450987862016036) (lf 114912724082829) (lf 114912724082829)) (lf 129207784521898)) (node (node (lf 46732801187861) (lf 8486529180390187106332) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703087) (lf 7305703361494888349704) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 7969885257028256448574) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 7969714099905612644488) (lf 128654404042796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414164371814629418) (lf 7674611223571009454092) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 12913153249393756520526) (lf 3244331)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 7969741119849947774998) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 57731273482279) (lf 3424615))) (node (node (node (lf 352267) (lf 8265096191712208519192) (lf 352267) (lf 352267)) (node (lf 1044931881915957412) (lf 128658296356966) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 7969849215037097885734) (lf 7449862223) (lf 7449862223)) (lf 69826438291503)) (node (node (lf 117110136283269) (lf 8264979106917989695528) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 7674737322161552801800) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 8781541999571487998020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1148553160883421374)) (node (node (lf 981886983818403986) (lf 8265060178308352278580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341815) (lf 8191246158425383026700) (lf 4228341815) (lf 4228341815)) (lf 53332690018385) (lf 3408193)) (node (node (lf 125905692565667) (lf 1080989262411497544) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200121538) (lf 6125039693076896153626) (lf 126458200121538) (lf 126458200121538)) (lf 131407277777063) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 6346382606463792283672) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 117661971955796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 7231916398394055458848) (lf 57730333745161) (lf 57730333745161)) (lf 62129454243913)) (node (node (lf 1140957193) (lf 8855491081263790243864) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 5903633718300100444168) (lf 3288703019) (lf 3288703019)) (node (lf 14430150867) (lf 8781541985277836836906) (lf 14430150867) (lf 14430150867)) (lf 132507124957360)) (node (node (lf 14429642899) (lf 139649252048936) (lf 14429642899) (lf 14429642899)) (node (lf 99517749035156) (lf 7305577262904345001996) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622493337) (lf 8191327257303536304202) (lf 123709622493337) (lf 123709622493337)) (lf 3227925)) (node (node (lf 1564833) (lf 139650057355316) (lf 1564833) (lf 1564833)) (node (lf 13356277955) (lf 7969714097152671875092) (lf 13356277955) (lf 13356277955)) (lf 6913024067) (lf 3473749))) (node (node (node (lf 11074084997) (lf 6715389545532692463640) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 125358687682646) (lf 2751782949) (lf 2751782949)) (node (lf 128657491845314) (lf 8191327234213792120864) (lf 128657491845314) (lf 128657491845314)) (lf 131957033582760)) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 6493992579054663139336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 8191246178216592326704) (lf 119311307530437) (lf 119311307530437)) (lf 2023543)) (node (node (lf 5972959257) (lf 112161729380396) (lf 5972959257) (lf 5972959257)) (node (lf 450613) (lf 6051252709085342334988) (lf 450613) (lf 450613)) (lf 122060489244826) (lf 3211553)) (node (node (lf 15100813469) (lf 8634103147273783115830) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 7969930269934786052116) (lf 117111747289283) (lf 117111747289283)) (lf 6778560549) (lf 3342687))) (node (node (node (lf 79791760533807327459983364) (lf 9371765728147973521432) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046766601) (lf 125359358771296) (lf 7046766601) (lf 7046766601)) (node (lf 936861435992506508) (lf 7453376408669798318116) (lf 936861435992506508) (lf 936861435992506508)) (lf 876589)) (node (node (lf 86321931657363) (lf 128653330300956) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703085) (lf 7231979435594699227144) (lf 7583703085) (lf 7583703085)) (node (lf 103367511405016791359471638) (lf 7969930293024530235454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884563640414)) (node (node (lf 972865490711117960) (lf 8264961099116549947444) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325099) (lf 7305703363693911605260) (lf 12819325099) (lf 12819325099)) (lf 123710025195735) (lf 3391797)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 8560081966206000955414) (lf 56630687899719) (lf 56630687899719)) (lf 61029808365607) (lf 3342697))) (node (node (node (lf 80999653353768227677749252) (lf 8265105198911463276568) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 139653681234026) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 7674728331454972461094) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735783)) (node (node (lf 7822230220957683957892) (lf 963862685005971496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8781541966586139164680) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 8560262135479863541828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 15944730714125) (lf 8265096207105371308084) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 5903633724897170210836) (lf 8523341871) (lf 8523341871)) (lf 1585320401457315872) (lf 3162439)) (node (node (lf 99517145063557) (lf 15704342600) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 7231844337501482516506) (lf 40136939708425) (lf 40136939708425)) (lf 131407143526599) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 119860458373196) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 7305703371390492999706) (lf 48933166964745) (lf 48933166964745)) (lf 135805189808295)) (node (node (lf 94568470126724) (lf 9371927857734559154200) (lf 94568470126724) (lf 94568470126724)) (node (lf 129204227498147) (lf 6051162634893771505672) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901283135817486237712) (lf 7969885243834116915238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 139654017663206)) (node (node (lf 10256777027746147745798) (lf 8265096200508301541416) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 8560262102494514708488) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 8781560015069509140550) (lf 53332287348809) (lf 53332287348809)) (lf 3260681)) (node (node (lf 1279039888305586188) (lf 9371927873127721943092) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325179) (lf 6051225691885624573972) (lf 17114325179) (lf 17114325179)) (lf 123710025113761) (lf 3408201))) (node (node (node (lf 1089541) (lf 8264843990133075312664) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 9371972926716181774420) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 7305766425083811184672) (lf 58829979623499) (lf 58829979623499)) (lf 57731139051561)) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (node (lf 3288703013) (lf 5903651732698609958920) (lf 3288703013) (lf 3288703013)) (node (lf 14430134467) (lf 7969849220534656024624) (lf 14430134467) (lf 14430134467)) (lf 974899)) (node (node (lf 1677910037) (lf 100067101294636) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 8559955859918876213260) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687640) (lf 8560289168072744091736) (lf 123159866687640) (lf 123159866687640)) (lf 3293463)) (node (node (lf 1564823) (lf 12214403126) (lf 1564823) (lf 1564823)) (node (lf 14161600707) (lf 7674701299961603538964) (lf 14161600707) (lf 14161600707)) (lf 15369789603) (lf 3424599))) (node (node (node (lf 11074183301) (lf 8264916047727113371672) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 9372026971011221946454) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 8560036937906308562980) (lf 42336231399437) (lf 42336231399437)) (lf 61030076604459)) (node (node (lf 7748434236364146507923) (lf 8634031075386093895708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 7305658325498614562824) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708308) (lf 7305793463174249873470) (lf 118761551708308) (lf 118761551708308)) (lf 7986798647)) (node (node (lf 119307817394327) (lf 123156845821996) (lf 119307817394327) (lf 119307817394327)) (node (lf 434201) (lf 7969714092754625363980) (lf 434201) (lf 434201)) (lf 53332690034775) (lf 3162407)) (node (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 7969687076654419230742) (lf 125907840311429) (lf 125907840311429)) (lf 128108474179749) (lf 3514795))) (node (node (node (lf 92369178402948) (lf 1008889885857742872) (lf 92369178402948) (lf 92369178402948)) (node (lf 128104984289447) (lf 9372026976508780085344) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465223) (lf 8781623046772594769956) (lf 5436465223) (lf 5436465223)) (lf 827437)) (node (node (lf 86321931657349) (lf 8855211866882985787432) (lf 86321931657349) (lf 86321931657349)) (node (lf 131953275011240) (lf 8560145008904202862600) (lf 131953275011240) (lf 131953275011240)) (node (lf 135804653084887) (lf 8781623061066245931070) (lf 135804653084887) (lf 135804653084887)) (lf 140204310388927)) (node (node (lf 14698127515) (lf 8264979113515059462196) (lf 14698127515) (lf 14698127515)) (node (lf 1532077) (lf 7969849200743446724620) (lf 1532077) (lf 1532077)) (lf 17114603743) (lf 3359035)) (node (node (lf 55528894341157) (lf 13690830920) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 7969876227838769135638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 108203214755541699262988326) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 12080021511) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 125358016593996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 8781505947684724785178) (lf 44535120437257) (lf 44535120437257)) (lf 9076843046387410583718)) (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128654404575394) (lf 5534689829625983565832) (lf 128654404575394) (lf 128654404575394)) (node (lf 15034097868) (lf 7231979454286396899370) (lf 15034097868) (lf 15034097868)) (lf 62129856716849)) (node (node (lf 10268893331) (lf 9371909852132142661672) (lf 10268893331) (lf 10268893331)) (node (lf 3557187605) (lf 5903624713299868942348) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 8191327255104513048646) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 10537361549) (lf 8855464075059188760628) (lf 10537361549) (lf 10537361549)) (node (lf 516129) (lf 7305604288900155785236) (lf 516129) (lf 516129)) (lf 123709957996704) (lf 3244363))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (node (lf 100066833784994) (lf 139652204838996) (lf 100066833784994) (lf 100066833784994)) (node (lf 129206375243971) (lf 7305793446681575456800) (lf 129206375243971) (lf 129206375243971)) (lf 132506789404901)) (node (node (lf 1204243) (lf 8043591149838238384156) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 7010483398720960593928) (lf 11611234469) (lf 11611234469)) (node (lf 8043744303020015894674) (lf 7305793455477668479024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023651)) (node (node (lf 48929945346057) (lf 1026915279751938092) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 6493929530858903093260) (lf 135802505322663) (lf 135802505322663)) (lf 1558297154224275530) (lf 3244315)) (node (node (lf 1318945) (lf 8412670160794827784246) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8781505944386189901844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772442819) (lf 3359067))) (node (node (node (lf 73735) (lf 8264952076524132401176) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 123159932829786) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448781) (lf 7305703376888051138596) (lf 5436448781) (lf 5436448781)) (lf 130857656139978)) (node (node (lf 46731190542357) (lf 8412724189696705167388) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 6494019600652427411464) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 8560172060188781084734) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 119307280490633) (lf 9371972904725949218860) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 8560027917512914272268) (lf 1531963) (lf 1531963)) (lf 69825498701911) (lf 3309863)) (node (node (lf 11476967587) (lf 8412670162993851039802) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 6272631657866327261206) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 125909249589412) (lf 3457381))) (node (node (node (lf 11275534473) (lf 8265060162915189489688) (lf 11275534473) (lf 11275534473)) (node (lf 128104447385737) (lf 128658162139236) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 8560081975002093977638) (lf 7449731147) (lf 7449731147)) (lf 69826572574827)) (node (node (lf 117110136316053) (lf 819747495990444072) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 7969876220142187741192) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 7674737355146901635140) (lf 135804250415255) (lf 135804250415255)) (lf 140204243271870)) (node (node (lf 14698111123) (lf 954862082686779444) (lf 14698111123) (lf 14698111123)) (node (lf 1417373) (lf 7305793435686459179020) (lf 1417373) (lf 1417373)) (lf 17114587351) (lf 3522875)) (node (node (lf 95119098552483) (lf 14362001480) (lf 95119098552483) (lf 95119098552483)) (node (lf 15436669122) (lf 8781623039076013375510) (lf 15436669122) (lf 15436669122)) (lf 128108608643239) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 131955086458956) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333810761) (lf 8781623041275036631066) (lf 57730333810761) (lf 57730333810761)) (lf 62129454243941)) (node (node (lf 385035) (lf 125354526933016) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 7305577260705321746440) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8560172049193664806954) (lf 5839167571) (lf 5839167571)) (lf 132507191877809)) (node (node (lf 14429659287) (lf 126455112319016) (lf 14429659287) (lf 14429659287)) (node (lf 12148170901) (lf 6493920523659648335884) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509781) (lf 8781650087062056714310) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 720662262378037388) (lf 8855491096656953032756) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 7010483405318030360596) (lf 4765294659) (lf 4765294659)) (lf 6913040483) (lf 3375445))) (node (node (node (lf 4630814725) (lf 8264898033328603856920) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 8412724221582542372950) (lf 126456052375714) (lf 126456052375714)) (node (lf 128656552321218) (lf 7969885240535582031904) (lf 128656552321218) (lf 128656552321218)) (lf 131957033582820)) (node (node (lf 10134659219) (lf 8412535038512355262492) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 7969714090555602108424) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 7453376415266868084784) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1859763)) (node (node (lf 5972893717) (lf 8412634126500250615852) (lf 5972893717) (lf 5972893717)) (node (lf 1107986125593821334) (lf 7231817308207136849932) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122610245001371) (lf 3490077)) (node (node (lf 6509830169) (lf 8412724203990356328502) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 8560181044298291658772) (lf 55531042054213) (lf 55531042054213)) (lf 6778806341) (lf 3539291))) (node (node (node (lf 1122313) (lf 6863008534118911098904) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 131956025983066) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 7969849213937586257956) (lf 112713566560397) (lf 112713566560397)) (lf 925803)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288703017) (lf 7674638242969750470664) (lf 3288703017) (lf 3288703017)) (node (lf 52232641372183) (lf 8191246185913173721150) (lf 52232641372183) (lf 52232641372183)) (lf 1144050110474928310)) (node (node (lf 972865490711134356) (lf 131952938975276) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1414164371814629402) (lf 7969759128750899150860) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12913288357932669026390) (lf 3178801)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8560036930209727168534) (lf 1630279) (lf 1630279)) (lf 61029942616135) (lf 3457383))) (node (node (node (lf 614411) (lf 8634031073187070640152) (lf 614411) (lf 614411)) (node (lf 1044928033423917192) (lf 131956831289446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 8560145025396877279270) (lf 1712209) (lf 1712209)) (lf 110621361578709332299202606)) (node (node (lf 6641530511650192507012) (lf 102265856147496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 7969885227341442498568) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 7969930296323065118788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 1286173) (lf 8412634130898297126964) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 8191327223218675843084) (lf 4228341807) (lf 4228341807)) (lf 53332690018337) (lf 3522881)) (node (node (lf 125906229436579) (lf 15301640264) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 6272613645666841002010) (lf 44535120453701) (lf 44535120453701)) (lf 135805324288199) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 6641530511643681980440) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 119860995244116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877828) (lf 7305703374689027883040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129454243881)) (node (node (lf 2214731789) (lf 128653061865496) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 7010438362724686807048) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 8191327239711350259754) (lf 14698586323) (lf 14698586323)) (lf 132507124760752)) (node (node (lf 118209782145171) (lf 810742495758942252) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7453151215494289850380) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 8781623067663315697738) (lf 123159866687700) (lf 123159866687700)) (lf 3162391)) (node (node (lf 1826977) (lf 8264979114614571089974) (lf 1826977) (lf 1826977)) (node (lf 13624713411) (lf 7969741118750436147220) (lf 13624713411) (lf 13624713411)) (lf 6913024035) (lf 3490133))) (node (node (node (lf 13221568645) (lf 6862963498122637312024) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9371972927815693402198) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 6494001601647080685604) (lf 1679437) (lf 1679437)) (lf 131957033566376)) (node (node (lf 10403111059) (lf 954848888547246108) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 7305649318299359805448) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 8560181059691454447664) (lf 119311307530389) (lf 119311307530389)) (lf 8523800679)) (node (node (lf 5972893705) (lf 8412670155297269645356) (lf 5972893705) (lf 5972893705)) (node (lf 3691421737) (lf 6125039685380314759180) (lf 3691421737) (lf 3691421737)) (lf 122060489179290) (lf 3178789)) (node (node (lf 15100813465) (lf 125356540198966) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 8560226080294565445652) (lf 125907840311491) (lf 125907840311491)) (lf 13134550210374361710628) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 7822257240352062128152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 9371972933313251541088) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 7969885242734605287460) (lf 114362968260748) (lf 114362968260748)) (lf 925797)) (node (node (lf 99516071190675) (lf 131951865233436) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703081) (lf 7305766411889671651336) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215052822) (lf 8191291221909447508030) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1720444884563640382)) (node (node (lf 1269787) (lf 8412535051706494795828) (lf 1269787) (lf 1269787)) (node (lf 12550824107) (lf 7969786150348663422988) (lf 12550824107) (lf 12550824107)) (lf 140202833862875) (lf 3424565)) (node (node (lf 8338730055520019054755) (lf 128655343566906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 7231979443291280621590) (lf 56630687883331) (lf 56630687883331)) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 81000833945388945089052676) (lf 117657945423896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 139654083887216) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 7969876236634862157862) (lf 62128917192781) (lf 62128917192781)) (lf 140203773485287)) (node (node (lf 7822230220957885309060) (lf 1026913080728682536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550856883) (lf 7969930263337716285448) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 8560289157077627813956) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 18143888187405) (lf 116560312827956) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 7010438369321756573716) (lf 69823216705591) (lf 69823216705591)) (lf 1585320401457250336) (lf 3227975)) (node (node (lf 125906229469349) (lf 16107044936) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 7305631313796454940698) (lf 48933703852103) (lf 48933703852103)) (lf 131407143526567) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 10469212167) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 123158993305676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 8560081968405024210970) (lf 57729259986953) (lf 57729259986953)) (lf 9076870068535266394310)) (node (node (lf 112160656171140) (lf 8412724187497681911832) (lf 112160656171140) (lf 112160656171140)) (node (lf 129205167038635) (lf 6272523563778688778248) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901350691461298454544) (lf 7305703380186586021930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1974385)) (node (node (lf 84023517546404981246148614) (lf 116559507521576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 8560289124092278980616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 7969930297422576746566) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325175) (lf 6125012668180596998164) (lf 17114325175) (lf 17114325175)) (lf 123709622460577) (lf 3424585))) (node (node (node (lf 872488965) (lf 8412417942723020161048) (lf 872488965) (lf 872488965)) (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (node (lf 99739700883462732043010058) (lf 7969849211738563002400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129453998121)) (node (node (lf 3288604689) (lf 8855211860285916020764) (lf 3288604689) (lf 3288604689)) (node (lf 3020201997) (lf 7305604282303086018568) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 8191210149419573297200) (lf 14430134419) (lf 14430134419)) (lf 811091)) (node (node (lf 18143619768329) (lf 9371765739143089799212) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 8781316788803793485836) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 8781650096957661364312) (lf 123159866671256) (lf 123159866671256)) (lf 3326231)) (node (node (lf 1826967) (lf 8412634131997808754742) (lf 1826967) (lf 1826967)) (node (lf 15235342531) (lf 7969849205141493235732) (lf 15235342531) (lf 15235342531)) (lf 15772475619) (lf 3473751))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 139652339056726) (lf 7046766631) (lf 7046766631)) (node (lf 5167996941) (lf 7969759141945038684196) (lf 5167996941) (lf 5167996941)) (lf 131407411962059)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 7674593206973476683784) (lf 7449468971) (lf 7449468971)) (node (lf 972894631594852500) (lf 7674728344649111994430) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986667575)) (node (node (lf 119307280507017) (lf 8634103141776224976940) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557105689) (lf 6493992581253686394892) (lf 3557105689) (lf 3557105689)) (lf 53332690034767) (lf 3211559)) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 7010483406417541988374) (lf 125908377182341) (lf 125908377182341)) (lf 127558718603460) (lf 3539297))) (node (node (node (lf 10201669764) (lf 1026904284635660312) (lf 10201669764) (lf 10201669764)) (node (lf 128104447402121) (lf 139653010145376) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 7010555472807673069606) (lf 6376005711) (lf 6376005711)) (lf 630829)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (node (lf 16107577516) (lf 8781505937789120135176) (lf 16107577516) (lf 16107577516)) (node (lf 122610110881943) (lf 8560289153779092930622) (lf 122610110881943) (lf 122610110881943)) (lf 140204310257855)) (node (node (lf 120407060603027) (lf 8412553066105004310580) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532061) (lf 8191210129628363997196) (lf 1532061) (lf 1532061)) (lf 140202699612375) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 14227767368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 8560172038198548529174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 108203214782563847118569510) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 12080021515) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 126457528238156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 7969876230037792391194) (lf 57730333745221) (lf 57730333745221)) (lf 9076870068535266164902)) (node (node (lf 139275) (lf 9371954879332323426328) (lf 139275) (lf 139275)) (node (lf 128655344107691) (lf 5682263782215928414216) (lf 128655344107691) (lf 128655344107691)) (node (lf 16107839692) (lf 7969849217236121141290) (lf 16107839692) (lf 16107839692)) (lf 7583965233)) (node (node (lf 100615582834835) (lf 119858042454056) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557072917) (lf 6051198665889813790732) (lf 3557072917) (lf 3557072917)) (node (lf 48933972287513) (lf 8560262136579375169606) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 7969687075554907602964) (lf 4228259873) (lf 4228259873)) (lf 1013431976446263456) (lf 3178833))) (node (node (node (lf 2483134469) (lf 9371648634557661675544) (lf 2483134469) (lf 2483134469)) (node (lf 126455112851618) (lf 8412697199984778100822) (lf 126455112851618) (lf 126455112851618)) (node (lf 129207314784459) (lf 7674728328156437577760) (lf 129207314784459) (lf 129207314784459)) (lf 128108608659625)) (node (node (lf 1543675923) (lf 8264952078723155656732) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 7231844327605877866504) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7674728336952530599984) (lf 1744981) (lf 1744981)) (lf 2023635)) (node (node (lf 5972893719) (lf 1053936877918814252) (lf 5972893719) (lf 5972893719)) (node (lf 855784546461073558) (lf 6051225687487578062860) (lf 855784546461073558) (lf 855784546461073558)) (lf 1558297154224275482) (lf 3375389)) (node (node (lf 2214830105) (lf 116560447045686) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 8560172037099036901396) (lf 1613893) (lf 1613893)) (lf 15772442787) (lf 3391835))) (node (node (node (lf 188423) (lf 8633886957998994522136) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 125358956118106) (lf 2751766537) (lf 2751766537)) (node (lf 5167947789) (lf 7969786163542802956324) (lf 5167947789) (lf 5167947789)) (lf 130857656139946)) (node (node (lf 46732801155093) (lf 8486511165991677591580) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 7305676339897124077576) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 8781532989073698357310) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 119307817394313) (lf 126455380754476) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115739) (lf 7453232280287582666764) (lf 34638576115739) (lf 34638576115739)) (lf 69825364451415) (lf 3326247)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 6493992586751244533782) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 127558718357668) (lf 3359079))) (node (node (node (lf 106507) (lf 8855355973274968883224) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 131956697071716) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 7231979452087373643814) (lf 6375989319) (lf 6375989319)) (lf 69826572574823)) (node (node (lf 117108525670533) (lf 100066832859176) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 8560172030501967134728) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 7969885260326791331908) (lf 135804116066455) (lf 135804116066455)) (lf 140204243140798)) (node (node (lf 14698373275) (lf 963869282075738164) (lf 14698373275) (lf 14698373275)) (node (lf 102266662387868) (lf 8560172032700990390284) (lf 102266662387868) (lf 102266662387868)) (lf 1144037465621479638) (lf 3309887)) (node (node (lf 99517145063587) (lf 14630469704) (lf 99517145063587) (lf 99517145063587)) (node (lf 126458200121538) (lf 8781695096670051434518) (lf 126458200121538) (lf 126458200121538)) (lf 135805726957799) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 17046683659) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 139651667968076) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 6493992592248802672672) (lf 48933703852041) (lf 48933703852041)) (lf 57731273498697)) (node (node (lf 647215) (lf 9371972893730832941080) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 7674512142180183867400) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7453376411968333201450) (lf 6107603027) (lf 6107603027)) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 128654135607336) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 7010429357724455305228) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764505) (lf 8781695123058330501190) (lf 119311441764505) (lf 119311441764505)) (lf 3260687)) (node (node (lf 1319067) (lf 128654940913716) (lf 1319067) (lf 1319067)) (node (lf 5033730115) (lf 7231844334202947633172) (lf 5033730115) (lf 5033730115)) (lf 7181475939) (lf 3391829))) (node (node (node (lf 9463472261) (lf 8412471985918548705304) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 8855446079352376918102) (lf 1384489) (lf 1384489)) (node (lf 128657491853515) (lf 8781541979780278698016) (lf 128657491853515) (lf 128657491853515)) (lf 1080992019110461608)) (node (node (lf 10403094675) (lf 8633895967397272535068) (lf 10403094675) (lf 10403094675)) (node (lf 11879686285) (lf 6125057697579801018376) (lf 11879686285) (lf 11879686285)) (node (lf 1531270608053633044) (lf 7674737344151785357360) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1728691)) (node (node (lf 2214797321) (lf 8633995055385167888428) (lf 2214797321) (lf 2214797321)) (node (lf 1107989974220062870) (lf 7305604284502109274124) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 120410684874907) (lf 3522845)) (node (node (lf 10625756950164750401552) (lf 8634085132875273601078) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042086981) (lf 7674755343157132083220) (lf 55531042086981) (lf 55531042086981)) (lf 7047258181) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 7822239225953552613400) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046832169) (lf 9372026973210245202010) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 8781505953182282924068) (lf 114912724033677) (lf 114912724033677)) (lf 876645)) (node (node (lf 83417800140907063963435012) (lf 9371972895929856196636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 7969786148149640167432) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 8560181067388035842110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 972861642219094152) (lf 9372026947921477763116) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1414164371814563866) (lf 8560054939110678544396) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12913288357932669026382) (lf 3211569)) (node (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 6494019608349008805910) (lf 56629748359235) (lf 56629748359235)) (lf 61029942616103) (lf 3506535))) (node (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957384) (lf 139653412798566) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 53331750395977) (lf 8781505954281794551846) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 9371783751342576058408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 8191246156226359771144) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 8560226106682844512324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 18143888236565) (lf 112162266251316) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 8781623033578455236620) (lf 8523341883) (lf 8523341883)) (lf 53332689952801) (lf 3547567)) (node (node (lf 95119098552453) (lf 15435874376) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 6493974574551758274586) (lf 48933166964805) (lf 48933166964805)) (lf 135805324288167) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 702645109585575960) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 123159530176596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527523827993837576) (lf 7969786161343779700768) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 57731273269289)) (node (node (lf 3288473613) (lf 131951596797976) (lf 3288473613) (lf 3288473613)) (node (lf 3020251173) (lf 7674521149379438624776) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 8781623050071129653290) (lf 14295916739) (lf 14295916739)) (lf 132506722107568)) (node (node (lf 14429905047) (lf 98967589650476) (lf 14429905047) (lf 14429905047)) (node (lf 4228309031) (lf 7674512144379207122956) (lf 4228309031) (lf 4228309031)) (node (lf 1008925627905638552) (lf 8191327260602071187536) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211543)) (node (node (lf 1269911) (lf 8412553067204515938358) (lf 1269911) (lf 1269911)) (node (lf 14161584323) (lf 7969759133148945661972) (lf 14161584323) (lf 14161584323)) (lf 15504023779) (lf 3539285))) (node (node (node (lf 10000375941) (lf 7822194189957278826520) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 126458199326806) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 7010510435711887654948) (lf 44535388921925) (lf 44535388921925)) (lf 1925227)) (node (node (lf 14161207443) (lf 10469572636) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 7969732104954111623176) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 8781541988576371720240) (lf 117112149942421) (lf 117112149942421)) (lf 8523800663)) (node (node (lf 84122774184073) (lf 116559775957036) (lf 84122774184073) (lf 84122774184073)) (node (lf 450601) (lf 7010483400919983849484) (lf 450601) (lf 450601)) (lf 120410617757850) (lf 3195173)) (node (node (lf 123705863938201) (lf 9371972910223507357750) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 8191327227616722354196) (lf 125908377182403) (lf 125908377182403)) (lf 128108474425541) (lf 3408225))) (node (node (node (lf 79791760605869319544422404) (lf 102264782405656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 126458870415456) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 8781541981979301953572) (lf 112713499443340) (lf 112713499443340)) (lf 925773)) (node (node (lf 117108257235091) (lf 139648446742556) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 7674701293364533772296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 8560226103384309628990) (lf 119311441748167) (lf 119311441748167)) (lf 1720444884563509310)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 8560081960708442816524) (lf 12550758555) (lf 12550758555)) (lf 15101321435) (lf 3506485)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 7305766419586253045782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108203214782563847118798918) (lf 3309935))) (node (node (node (lf 81000834017446539126980612) (lf 9371909843336049639448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747488291) (lf 5460866824533992112136) (lf 32438747488291) (lf 32438747488291)) (node (lf 62128917192777) (lf 8560172046994641551398) (lf 62128917192777) (lf 62128917192777)) (lf 1144046262788374758)) (node (node (lf 1237015) (lf 11274879016) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 8191291192222633558024) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 7674755370644922777670) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 9371900851529957670964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070832541742) (lf 7305586274501646270484) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 1585320401054597152) (lf 3260743)) (node (node (lf 125905424130181) (lf 17046683720) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 7969714100451206758426) (lf 57729796874311) (lf 57729796874311)) (lf 127008828350631) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p33522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c2bc47f78076019a3fac1271c5d0cde02081911c490cbe19786b1066d1fce1108dd707c11fc62398dd08e2b01bc38a421180a208423f7c0511b8d1fb604e8dda8fd700e403346f780a61bda279c4f309e91f9e1d185ea850301cc14047e1859238423efc6131acd1f760378e0e8fb70b0c6ea4415882e105202ec04d00b90166026805880bf013402f405b809a016a030c04d00c1086e028821a80ff01bc03f428380e60a0a0b0c07102c10f8e02983e287c3014c1f0407b80de01ea214c07508510f7e02983de87cf014c1f343e580a60f9210fc051043d088e0288222843b014410e422180a20882085c04f021504160278104820f013c0834109809e0422213c075084d01f6037807c8fa71fc43f347cb8fe21f4a3d2c7f10f491e1e3f887868f8b1fc43e547318fee1cc23a0c7ef0e811c6e3f7871a8f171fcc70246f58fe61bd23bbc7f30f151dd63bb87748edb1ddc3b647618eee1d8239bc7770e6d1f0e3e287c28f671f143d947a98f8a1ea23cec7c50f391cd63e287348fab1f843ea47898fc21e223e6c7e10f991bee3fd86fa8f9f1fec3e747718ee21f6a3ddc7710f751eae3b887aa8f271dc43c947b98f721f7a3ecc7b90fb11d8e3dc87628e871ee43a147b78fba1eda39fc7f50e7d1aae3f686aa8fd31fac35547e38fd21aaa37dc7e30d55005637d80148deb1bd400a4db780a236da717c0b30207013c0814e2d87460faa715c03d1aad38a601b80669c4f16b40114e25857202126fac051064a37d2711c58709213886251853e9c3f19e4378476f8f721dba70ec3230e9935be01d8d6e8e531fcc3944d538076354a70dc10f0189370e0e5820a8e2f00f403340998e2e0262390c51900cd1c566e1807e8e23013404c804d0e221c543f987ef0e021c8402c8103046e0c74116477b8ef61c026e3cdc7013136de1618db69c33091470bc04d01321c443f9870100ba00141084dc9813237240824e158a2a0f2a708c0711c21384e192874c9c2302cc19287649c1f009c03f4e0d81321c54381805c9c171b641bf4e09809a049c0824d4f8aee353a703c7030f21381638880988423084410e47e58fee1f9435548eb86ee23aa701c69705d13806026823d005201626ffc04d0056104c02d4dd18db219d46ddc68705d11d360268dd10f721d3410d800f000a36ea6e8c04d0e0e1c946e84dc79b8e08826dec69705c91be600a80991b7a1be26fec1a506611de63f787788f071dc43c14dfb8d260ba26e1cdc3013137e60e682068e271c4c04c4d4f8132121c6a787109bef1c0c3874df58166040a140c351050137ce24c85450a5d23163fe87678fee1d9a43ac2b51bc120ae41580cb019e2312415c87501a620aa6f8c7fd0f5f1fdc3d74def9b961d4a38cc719013137b63d487c510051e5e3fb87969bd708a41984de989121a726f3c6bf0a9a1b7a6f2c2f306fa0d526f1c14300d51fe64a1854f12811d263f787488e071fbc3814765809e02646e4810a8eab1fec3b2470d8fea1c3216fc75505bd1bfe37f87f90dbd378602080849bab01cc02881c91baa0a0c6efc7470ea31fd43a84dc79b8e1d226eec0511ba9376e0bc809900fa370e38887f30e151d1604f82a305bd1bf601b80848def1d143a686f70dfa1c043c08dc29bb31c5404c4dc39b8601723bec7ef0ef9375e3a687b90f0137560e4821c9ac700e46b14dd3807601a26e8c0590006040a6a8c03b1aa1373e01c80649b9b372404c4dc59b8a02626e5c7ef0e4137263908dc78fde1c526e2c7170bea040a6e1c00707c1063e0c78db28e3b1fcc38e4dc1809e00a405081271b6b016404c8db50e0136fe3f987448e571fd4395477b8fe61dea6dec7f50e251ce639c81b68e471c8c3ee874a9b77040c02c81e78e3a1fcc3804033861e00cc0f34db98dfa1d32108c74d01321bf438c4209841200641084db78392086a3aac0990eaa36d63f987109b6700fc0424db1839608b26d7c1cb045d36b62a1858c9b57006c6d4c021040d369e01e80689b4b11d422c4da38cf61bb26d0c1d503ae1ae26cfc47f0af1367608b83349b37057c0bf475b8fee1d6a6ccc6c307b6135a6cbcd5f004536562bd84950f82364e3cc84b49b231b0436f4d8f8af236363cb87f70f7d362e24d85171b13039c2624d878a0a0f6c68847e78fce1aaa6c2c7330f331fc43cc4d838f661f143b54d818f2a1eb63fd87ac9aff135c3ca87a18ff61e823aec7f10eb935f600e801f0b6135ee1e084589af310bc22c4d778a0235d624a84b29ae7005c00f83ca9ae30734156828a9adf09a40324d6d874610ca6b5c3a3087535a605a80f49acf359c57e83ff15e9359e20a8b0108062bca20ac41507fa2be26b2c3ed0d9e0faa6b1c14900cd35863bf85f58fba1c8a2f5c3ed0bd617d435c4d5f839e074435c44f38d9e0fb42794d5d92aa0d944ef4d5b817612b26acc6ad0d6613d26abc14f00cd35560a585269aa709a40344d5184da01a26a7c7f30f1d3536364863489f313e435784f29a9707f42e74d4989ea13cc3678d469a8b0e746a24d4787360fb26a2c4510865350e10281f5004535060e9828a8f931fdc3e44d3f8d6e1abc11483349a7b1adc357819f1a7706841994d398ff61fe269bc49f0942008a69ac2f306e60d4a699c1d3046934c62a28d2f893214b2695c50508ee34aa696c47908fe281a695c3db0839) (ReplayFast.packedGroup 6 0x34d23abc73f0ead3ee657c83f715dd3ede00883e68e2b0afc0e282a30e2a01fc1ec870f0e9208727dac02f0e293ece11c8f88985f3cb42ef4c2d985a10046174fb19f62105c20c8d0e9f63341c20d8d0a9f5f0fe45754fad8b3e17223f6c471059601c401787ec9f571acc35684f6952318f431d859f0b99183e1648e128c17183c356860a81b305f406c4a8f951e2ff40bd8b42951f05f40bb8b36950710bc3264a81864a0b246e6471b8e362a4453f8179151d1c6e38d8a8302f62a9238dc17d02ee2a0206cc07d0e3603627d4c30f0b791dee00980050ef53e9e24a8d989f4b10041ff8b069cf30e5473c4c41988209346344fa3847208f456b4fa1836630d254dc12f15353e7e0948a8c9f3b2a6c0928a9096f704dc099812b16f53e6e111872302153bf677e87bc8ff71b7c3fd88029f331dd44024f978b3e18327cac20d06d2082a702c6c31c0a36627c9c4951b3215e43d087bc9f231e043ec86289f1f09bc0364f8d803208b27c5c7050efe10041ef800700b5192e324864b0c0d3e2615f82109c3b04ac70e46f78dee08727c3c6b30d6e07727c2c29306ca0a327c1c39507ee0f7a3c6c1c505960872035c03d00d51de63bc878c9f0317e47924f7f88aa3df61ce84329ef71b343764f798a560582705c2cd1c153dde059810a9eeb0eac35c4f73808e0f327b8c349068a23a2508ca110cce25427b7c6471edb0eac21a4f6b8ed61ecc2974e7f9cfe11727b4c67b1ecf1b243754f6589363d8e36986b89ec3045c3698f5f894614e41e984fa9ebb35c47244f5b885e117a770c5c90b8e01247704f598a9214b27abc1851b0a12da7aac51b1db13d4e021808c987f0c8461f4da38d92368a3e2c7c50ed13d4669c86dc9e9f1fa43ce84b29e9b12d43ce87e89e970f342644f498cd21b727a3c6770d353d1628a8ec298972e440bc8b0e96b30a7414b8b5896932d2414c8c4a9e8710942964f41892e12d259fc37d167d1d863b0879e9e7f126c28b84c49e6f009c02c45e98bd21ae259fc5431b212cce59f8b3297f32e9c0bd8b64967f3cdc5ca817b167d2cce5998bf89e7b15242974f3b9816309c0bc8b649e7315842c54b898cf21a72599cb8902fa2cca79bc17702f22c5a5a2c17b16893cd636586ee9e67074c1174f3183ce040a797c04301113cb635086a709ad3cae08b849b0986351c27b4f2983b2076c35c4f278f5e1efc2bd4f25839609841174f2381120db40434f218166372278fcc2302f2302278ec0fd08753c6e1648dd8825b04b40844f198d7a1b7278bc3c301fa10ca78ac2a915b307341454acb95962b641228c6c9e2700ec0324acb84ae08fc12a8aca8883110421f8b189cef39dc1ef4f11964204b45844f0f9be214ba213c52b084d3c3630182349e1702bc0598b0a9b93013c6e44f098092008a783c5a91e0b1b4435c4f03845e3c0600c80689b9b37340844eff891e163277ecd390db53bee0ac803900d12f4e1908bd29df3125427f84b49de312547784ef78a9a379c77ac57b1de71f0c4014ef189fe379c25a8eef8f321ffa07ec4a30a7503e607e801701f13bb633686dc9dd71cc43df4ee9875e12ca773c6b30b8d3b9624e84c287a70e8c1f643c98792006c1e94ee380861154770c39d07953b7e35685c89dbb1ad42e64edb8a9215ea76cc49d09893b5e24e84c89dab1a443264ed3893a0f042644ed183fa0c6a767c1171d9b1b4c27d4ecb85ea3ae2764c6d306653b1e24d84c69d8b1acc2e485c700920e7c1e54ec389361312760c2f506353afe217853e9d7b0f042e64ebb8912164275cc6d3022e0cca75bc7990ed13ad62d0864c9d6710bc29c4eb18f2e1534757c7bf0af13ab636981170a2e13d2755c5a500453aa624b8d939b261ec2753c0ef09913a962d285a300453a8e23a85789d43127429c4e9f837616320c1c0d303053a763578e9b83421bba74cc7550e5d3a5e143864e9d2b18cc749c5a10b913a4617883589d1f07341464e8d83660602745c4970a613a2602887810efa36e46ec800b04393a1e00b82069d0b1784741c7d50fc53a06021808686ff0d441bf4e7f886e10ec1ce84608ef70f843bd805c9cfb00ac05182590826017273dc5a70c9939e601583fb07c239de3bd805a9ceb1a543404e738d961bb26dec26b1b791cee1908102836f0b8c173869304e901ee03d873b036d1e4e01e87929ce30c940814e6f8946156c29c4e6d89a2042a735c02702f201f2713c5af1c4d346668c846708de33fa68ccd1908ca3402734c3a7074a1ae2733c36b01ed39961928df50e46086a731c7b70ab139866ea83ca9cbf126c2614e5d8fa61ec4296479384de01a2384c4970a59121e3848793090d396e19181029cb316842e34e578cf2194272ac52902c1359e0e382831ace07a2729c39507bd39460db807d0e771c3439d4e4f9baa0f3a726c01700cd392e1cd83ea9c93168432940d780f6035c38dc71b0e1d391e1918e2f0e460882703ce07090538ce01f8e329c8b0c8c7174e4385e20d4a720c39b09c60faa71fc39b079538f601083cc9c77135408547398f161ce271cc76d0d5538de32985a10b5e083a71ac39b07e538ce0c980849c631b2c3754e2583220212708c3231c1f36dc3918e2e9c0b1ea43f44ddb88ae02226ebc39b079d37561d0839f0d71374602c81e71c5d371e36585610dd5359e3a087528ff7)) (q (ReplayFast.packedGroup 6 0x199c5094deb8da237aa813c54f204d44e6115913787d61832846c4992119365627f8d94a26b0eac2e34a1194f219844a949379422197c330893694d7135c4a8c7a50f61251e4a886610cba251a4a8ca6b0cca2542899c1b30af528be2a48a2ea2631a1434c512f868a220a896c0e70a4944ae36885ab0d7144a62a785491471449e1e18460a24b18cc2e3512388ee15e2890c0e71fa1447e17e8f64946b153c51a4f73893a3dca88ec6330b9d446e2d281f10b9144662cf862d0b8d445e36786b89ee7130c76c839d1ee5445644a851714753fee3688ffaa22712740249111808a1322887c3652185443624b910b892a28ca884c7750b1a06b41c951078a160ed425951058cae2352881c657131d440633886bd0db540a61149028a1ff0d0c48750fd891210da87dd0c3087543e626a8b22a1ef153436d50f582de0e1429d90f38d5e1bba878c33b124943be3ea85dea1db0bbc36286faa1d7263c30b8992a1d31664338905c9d57173c2e483c51d55439e514865b127d4396319869ea0d31f0c3d4879d0d7e12542a69068a1c706f429150e18da20cd286fc65b14c143764ac865b14f5436e48f90d98cb6265a86bc0cf103d43461b290d114da19944a95075a0ea0c4286ac6d3022e13d2868c36521a1434e244858ca1a3195c32d894aa19f12242c450cd89121a62426c1b3035e2132862c99b0ce2264a4ddc33b137528268628a08a197010404650c98cb223027bac3a91ee9431632b90c4a18f10d4861c0210036430a814c6d12051282650486650cc624da504c9470cce2822862c65b0cb224d2861c3ab073a17342e38633040d43061e585cca17f010404350a9a15225f285ec33b137142ee84d88b0a173196432b8a0ca16f0eac2d850b5867626a2859c343120542c62cf862d0b9142be25581710a7536562a68d94a15b0e8c21a50ab99b6334c1fa8cc8a1530cec4d750a786862442852c33b1171428e19d89b2a14323a484fc33f12bd427635e8a68a1370d0c4525099875210ea84bc6cb0d7142560d981af110d424e34e82e10c71424669b84c3098a0e74847c0e1004542362a7852ca05b008c07a902ca1170d1444a46a38d461b7a517c54d145d3a9e1e18ea69b07065c2c54715813e1c521accd8306b13abe3d78eaea1130d0c48c5087868a2282842c3451139420e2528022a103171c2e681f90c7541fe36083790db941f63668330a0f70eac1ce85c6a0f3076c0e685c8a0ef0a4c010843aa0eb1aa425a507383660612838cea91eb141be35e866f0db541b61c08332a0d70b245ac4f59892e3d62834c4b309ae0fd42bc47df894e1ae220ac7df0829360624b8e8b1b0212ca833ca5914ee27fc52383db0a8a3432832c049079d418e1a18916a0c31eb43de505f85561a7282ec3db0bbd416e36187d2a0b30ddc4eb505781a63be282ac3b51aed414e1d7847508c13f8e27f80d303663f8c77c505181fe1362827c7951a724102826c50113f5412e19d89bca0930cec4e15047878a411610185cca08723740698a2aa08319bc78c4dcd809e373281fc50b117d40f632a8a6ea077142c4fa5039836605fa40ec1b510393bae0d9857f1dd605fa81bc1d3052540d606981b317353f0605b80fa9f17142c27f89ec932b29e432e8a6c931b263c4c5c657132d027604e898b0caa263204ec65d0cae265203dc09d00f5394604e8e509c3b02947c54b59848a38725a4cb5916913c6e0288f1a9e57145c795437f858a0dfa732c2c91cc9348623a8d2080ff00bc03f4faf880e3eba7dfcfbf1f810a061628280a067053c036503186f236423eec09b0fb93fc62f68ff0806f00dc034502f886e10d424e902d873a1322815c47d0af140a617e8330a04f1afc36d5025816a005c00f8ec3079d408e0e58230a0430c8c80a501f8d6a183280ec1270c1d406e0f3805aa0331adc19a501784ba36c23bdc6490d011bde3bd86f6a02b071411d821aa027159c07e4bf9808a03ea5a2cbf918152ce659c8b4517fd40465bd8aa1024a2a62807c6c30d7e29da546cb7b025e04d609a8a8ca01318848044fb18c42186c5344d2188023f5a30ec8ff0c3a27da3efcd210fbd10566908b01082a2c12690cd211f6140360698ef0a01727d4804c6271225185630a862113ed401e04b821b200b1d2c2fa8108a0070714164821aa00300e405a813f01ed3ffe0e6820a9ffb127429d4ffb8d7237547fcc5ab00453fde2f883ec9fa7074c1464c41988209047e94ff5826e028402c4ff3839608d27f8c6ad0d6609947f7cda1045d3fb60e2821b03d61cfc3a34feb808602127f4ca9902562e0a7f3c5030a0e287a3a0c01b07d51c3e387874103d13f9624b84b29fc71e5c3df857e9fc3124c27d4e51805a39427d9c1c51f653f7e2378dc89fbb0d6c6b84d619ac20f9a7edc4ad0d712ce60be817716713f6626a81049faf3f5c20684131a153f5e676841919e13f5616582c319353f4e11e8c4c9ca305f472840d9805a027406c4fd18b8e3f3e35984c89567126c2644aaf955e2acc1fa8ab09f5f0ffc7d7407f854601fa7e6c7bb0e4d3f2e386807e9f9309f469a4fc78146090415f878b1b921c0400180589f8b100c2078ae89f8710045dd4fc19f8233bc20d8cf09f8310442098d0e9f7f0fec203840519f534862028401080e34827dec1c9042137761618ddc9e571b4c7954fbb84f6) (ReplayFast.packedGroup 6 0x2f6c0e58193066e48143698d9d823e0cd20c3d0a106da376c88c80371b3a173435986b50b4a3dc48c18187045e442a8c1c22f2345061e01b81869b3b4284925836d1bb6446401b8041040e2f6c00e85a5039648446ce8f632217147485091fd214e3dc48f1910b23060dc41bb832f246a27448ff80ff2375367685086af095a36747b852118082081c0e590a1006e496c6af86d3030f14747b88187242214ea92dd0a10d5e480a8c1d1fd23c6470c8c180c724b6056c0d68ef6a4b7196c4a051838cb6460a92cc3db193148869108958a4af1354790525593c20dcc4e3525389fa13e47c55251858e359a927c5a1249b194c0e69218a4970db46ed80210036168c2e6836b040d32de17a8f62995f10c475a483186a220c256acad5195e0fec65b524987f22bd2923c4ab02ce491621a853ea21746dc8855243a36e442c50e416582ca14ea833c56f20cd376e1b38ddaa483123434f523791fe241c2858910a40f23fc48884771205376e903862d06da376c91b523f93f619644f2523d8da248ee5ed86b8a473485435c523785c61a7a91ac9d50a9a2742919c34311fd23de0d381510a4523c6478837311ed23ae1bc88eaa463069c0a8522f930248b61a1890aa4570ddc4e75229866a02fc35c52278da6045c912cbdb0669488e4b4827d132d488653d827d13c1481e1b682e3240d487e6898fa51a45487636987dea40f0db46ed92070d3d486e2d0865320f248661458652a42f16843298df90b91481e1b692071e5f1154797521585f20bec0115207a40e0db43428ddb0d392f6e17f8bda9bb7010c6ed521392662514285893ea42306e40d38158a41f13b427086b8a41b254c4a78929123e24fc2cc86bd24170bc47a7520982220542903c5c50b7e0db402180371d6a194c3488f33051607647978ebd06d6064c71290a124061b4c90291d5a3aa1632902c51d02b63dc265ec5630b192f6e180802295472a8c26a8af883132f6c26a8cbc830f061c0c4815a8dc31b6c37086bd06ee276a7e3c0511f8d480e6fe8334a30311dc2bf51578a9a28ca286c50d22ae460450f520186ee1b7c4628356a3ff277433889daa14f429c4c351fd93360d0c48d51fb82c6036c8fcc1b9032947de36984a706021ae28fac4990a9e36628f9cd370046038426251f18a1627228f7d15923db478c85383430a1623fa833d06714cd29463708f1914a2152452f51eb867626828f4c117065d479e35b8330a38b456419d915fa2be26ba653c9ff145a142c5334c1f8d7a2702440c38b071a307a43dc37310c121e643c88810a9e21ea43fc8850a8a21fa610cc2107160e446144c21994e0e3461051558daa1ae27b8d1c51ee245528f2d1e5067e0d0441c51e590b20d2447751e3920e0d0c4be51e186f20ddc4d051d5835247528efc1650a7d477608f8ecc95972b2c12d8257048e2b028edc0b901761ae28ecc0bd065d475e17882ef133947560d3832ea3a70ddc82051cf88ee473a8e8c4ab0a75473e1d8850b19e9428680890a0a39712a421a51c9876a27f2287c42308b9140e8e591c90a1e140c4f651cd8d9e18228e5ca1b10ee14244f351c990d2140443e44f189ee069c2784f87844a3e1a8e3c6bd147d47167b88850a387418c4cb5087a10e266a0f1c1e503c6239a8e0c61714e946fe2128a02a3731b4430443b7876e46e282ec66b20b946f61a2897ca3771afc26c86da8d831afc36089b09e1f1afc2a784991e1e1b6a8dcc3b513c946de24b8499143546d61a2888ca3671b3c35c8ff98b523fe28d8d12b004546be1dd84c8a35b01241e68021041513666f684d8a3571aa429751518a2225c28a3d14722a144be8978982a35307bc0fd8022a34f108c29651a593360cec4e351a38da636728d0c4a51e0d467e332865712a537c62a48f3d1be236428ced0bd130d42d60d48f68a09341244cb4777a16a25da385d0a313051a363bb870a815702ac34682c105bd466e36382ef0fd1181e1ea8606a3331afc24c854f1e1e1b7a8cbc2ef0d8e1f4a77acef50dbd46567938d30a3270cec4df4947928e195432d865712913bf677e857a9f333e641c94a318a92153451848798a92153443c5191842e17828c7cf750875463601084aca31745cc8b451899cd20fca8c3c5c70092081a8c2c6c709b1460e4ac8ef11281460628889e6a2ff0f6c687517d894a350a6d2c4231b493d467a887949d5f3abc296517b894a1ae28bcc7ad0a5d3ac62858eb11aed45de1d884770a1645d66c78fe4a2e71ec48b8c7991fc927ae35e89eaa2df0ec46bb516d8b3e172a8b5c6b10dd945a624b852ea2cf10946c05165803200841e54f058b3e3c1279ec4971e79458e31981ff0b9d14362869156a2c316940f885cc8a1b143428789f0a2bf26e428589a4a2bb06646a4515b949a125c50f515992e2261c285897ca28b25c41a28868a0230cec8a24a8d951a40428abc88d10d2142c43b5155868620e27c5d1571f1645527f3d1571f1621dc7f38a1aa2af287c4f885011471455650d850513cd454e6f985451d5d4546428834112bd44b6261912d0991453e24d9096a29b1514521514b86060c1401151498b4a07728a3c33b068a21628a2c34311dd450e21d845ea2830e7421a513f8606169435c513d8a8a3abc6984937926e196432d865512712846508865b0caa255289dd13b0cb2196c49d513b92a6))) (q (q (ReplayFast.packedGroup 6 0x451c0d48332823742442e19119030e18cc2e385a307da168405e8527253a450c714811b1f164514582cfbf15da4924582411ba236171c2d1802307da149c08d8faa8b8702f40c39091253a18cc88d83bd0046419c35985a10b3e170c91181670a7e1a1493452238d5a1acc011852724463e2c2b783ef228a421c8ab87171be1488e890921d823a45ee1f684f6a24308d49415067830e18cc88d9091253a02f41de80230a4e172483384ab02ce14fc2289145228e2f6c936912107de1fdc20a5067830e18cc88d9091253a02f41de8023228e2f6c890921d1f16419a890d28f218b1b44114811d0669419e0c386332236424405e929d077a008c1de8527228e4a745ed921d07de15bc3199087228a17243fb91571be3349468684071605324e5ed921c817b42440c38633017a0f0489040bd830e424494e8633223602f42e386b30d6a168c64981870c6602f42e385a30d6a1acc88c83672236424494e802301b64aa40b180c5021e044428e83ef20ce15bc28e8389254502f60c39091253a18cc88d83bd25321acc35a80bd1927008c06d816716ab043406240bda532170c35a86b321220ef41d78367030e18cc88d929b05223aac06d92a9017a031408781110a3a4a9205ec6ad0d6a02f469d815d0b3e0e248d28b5523c237c43428c929be345ec8628a61138637c45294c9399262eb462b830f24454aa606d86b50d663e2c088816301894a9e0878334a1ab045c86a86b71d914a660c386330b9242441de836722364a6c94e80232532036c0b192a90a3a3e2c95352a981b604448fd8457066e1a7c1348150a54f4a945ed810f2542055c12f8334a54b15bc1c490dd2547455c8f08ce0a18b19c4862833b13814a662558167253214fa950c6af0d62031294dd091030e18cc2d0929b253f0f042e3529d878a458a94dc18721220d9c319911b0b42171c2e483c5249e4a6677191fb24b91cb63968dcb1eed42461b69090a51f1b441149136a30f168c1df85c6a12344ec0c3928f251a18cc88d85a10b8e17241df9187093a4a641b3924f212249745ed84c102ce04640625299a51e061c8c386330b42171c1df928d2236451c01180e723a2059c0ce80890329461e31985a10b920d9c8c35297948e27fc2808a2c9103220494acca50722309a949c37707254a3e947913aa523173c2e485a307954a3e0c3863306ce3222946c3c722c54a2e0d0832ea5130cbc12e85c9250f1ad43568332a50b08940ee528380ce09d2300c6010d714a062a1858aa4cb053413b485586ee2152644c5a11dc2322271fc6332162167c114926503fe38fa935c19b02a14996368860c830f0db40c352358b4a07cc2e45157a252455c52651d5833606528bdca270ce228a289cc5a523a942ce17e91a29b531b4c8bd41879b52061c88c90b10c5a167c1df83c706d642847b882070da2362c89c418786d636a40c390a121660f0422f90c3246a13240738f70a46b0f0423086af0d661adc24e85c722861a443278f33240547be07381bf0a36162c0d181949b5336a41b590b1223201242cf862d214249940e782070da208ac1de8335023e44da6d4c36b1b513cb632d8a409b5336a427e91ef1ee206fc2c88489216536a68fe8da906ce42cc2448f7123c606fc2c8858d0a32150c8e38f2d23f319a48dfc2e30d3942ce90290538cce3abe85989769b5b11d46d64da9a3fa061c85391e31b5248d49358423085e45f424b854922e6414c757517da1fe260a8b9d1731eb136a689d91e31ee242840c385a1237e48141b38c89218645f48fc851d1b5249fc1a182d512e225dc1d88cb0a4ff199c4814da99b5247541458b4aa3f33d8493681a301ca47e293ec20724f7072c8d14f0785ea3c1a93cc55b01f949de348864ea4d749ac90b527587b6291a939c3bf093e1322938c6770c9d492e35286de8fbf1b3c3ef520d9a824732644d24f2495311e19f892496bb196c4e14b55927e250c24b920c96972d2c6448b5d053a313a5a5cb4b052e0a8c5aa4b4b96960a64623492186f20ddc490526f86ee0d52936cbdb1ec549ae75a869108b949a62e784510d3125861b98960a39b182c8e68e2ca3a3059c8e84f6389463d8a933c5a1216219dc78a864ea37f16841b3836b237e492c2e490c30d26430432780190515499688c8da9216145f68c3917d2495485e2d085c9242e498e02485c6a4c318b47a34da9809236a41e5525f839a0a428c3d17d249d073e35a81cf230d3fa67f48133024a2a828dfcf150b42493c32786931dc13a1e00e8e86946728cc8df8a40a4bb0e74011525b8872168c1ce85cca497168490c91d58032008486051bb8cb6294a8bed0c30865442e1d889f09bb711ac68c4193875210ca0c3c36b030e376c850819309921acc2e6804109921abc35b8d370396480a65bc1130669061e1b38186983f32dc90e917c83231b7c6c88c1e830f0dac1b68ddb006e42840c881870b9a168c2d285a11ee2064c0a8810f0046020489d4187830e0644850836d0082081c88581cb23a93cb637087fd0ffe1e948dd925b0686492c485891511fe0f6c796525b930225c47d38992a4970d0c178890b092a1f9291ad1c30cb64812908c9150686264a902c8e70686247a8e3d00f238d46ee4e889db1f4e2722885c4890111061e0c3836b23dd061e1b5924b06da376c01b90a1030e16842e68041040e) (ReplayFast.packedGroup 6 0x11448a0535587162c5a709cb091e22384a9a9c79326630e4458a525584762c3a5e4c391161917be2ee839508e20f9a2f4c5ef0bd12bb65e48aed080233d25e4c3f507f62bf255ac871068a25da4ecc49b266126fe4df837313b124ae1bc8377133d249e27484df0d7121ee490892706e624aa42dc87b10ab215442d4a9b95362ad40958bc8953704f454d4def827a2ab25e7d1e124a92cb61408def1eed2ca6594829d052e2cb2594cb2905322f3a9a8d2e51d9113be27786b8976f2f6c764444b823e1b4c27a443f887e2edc2228b1e887f112c21f8b1ca69f045c28e534d807e03ea9a5c04701f5121621f8484a6930ccc9a3c1a1018937062398dc0a5c30e741e74f9f8cee4b827cec1bd0b1d20d60de858a839f073c1044819906a20626c9c4971b2614b2451c37706f2267241ac1b5035e228a40cc8350366206203dc02f02f201ea787c15f1e1d27ae35f89ea9ddf3bbc7f24b7b96f63e7c7ce4aef88020fd45775345999a0e346185307879e0e7422e501f9dc20f2257fcaff080e34227ebc1b31b35312e24d9116972307f496b4b8d845247a259ccb39260d2e161148276967b184c2038fd69677312c5c24a8f96762fc40bd8b90951305ec59e4a87951e2e32542ca87203e2a1414b8a88a03f0a6414e8aba959b1ac480f45b9961e16e458c4ab989820f3a543ca8715720a8c566534384520b8431882729f9f0f047e78ebca68312a49915045878e411299fc5a503e63af27f8c5671c6137de7998ff10c9d18463088e2d0c991f766fb87dca67b02bc083533b8e020162740c4571d014ce611a8270a66f029473b5335837a4cce2b1858aa077288c81d8a5a911f231c06788b090ff034c4c9487990f221fc447533187da13ea997c5a70c9d46463629190a65b169c995c67d0c9d4ca62718e2ca64f476c0115325893a4c8e29f9321834614e271ec0191c794c7e01f808ca63b07e42e4531b8782130a649cc9300454c66365856d0ddd4c5e3198698a62b1b2433e86089ff72f6c7fd5313883a4afc7f24d9f8dde150c6cf505d8c364172988c49b0ef31b4c08b84f689b31afc26c86de8853146c26543b9872e10a43bc83b89d5b126c756530f9e8a145402384c29aff35d424a8d7e9e8712647a1530d822e055a938c5a724e11dee349877aa61702dc05d853aa613122422c51e78cee39ea598c17d02ee2cc2636c2c90441311635791e68fe7176416487f297f72fec12b8251048e30f25fdcbfb0476092c6364bfb98a208fc6224b41845209ca59acb3502f605dc5a04b35966a05f45fd4b8d971a2c6a387c70f16214c1e5908b8f02f22e6a5c9cb8b02f22e5a5c6cb9902f22e32387cb8702f22e4a30ec61d11fe244c31089188c3b18744fe86278c4a29ba30ec6270c3901fe01782a30e1e01fa97ec02925f9096612c8060954304a409b813b15414c1600e80f4a60702cc0825301a3b603d25decbbd08022ed297fcf290515372e6e5873aa5fb093402c492d8cc219744964b7f88022dfa959c01725654bee17983549f3f04c40d68b7b1f3d4be60248023077e4bb2959c01f07990c1e010801f060e37525e5c31f1795233e19192b2841b00ec2e3820c9053233c0da8828a5ef074c1164d69807235a2726ce4d02414a8e1d183f29d13176495183e080273a241f0800d002608427b6cf6d0a7e45042e552d78b3e4b5a97ac55d0a754bce05a8120a5e3045c0ac52ef8a8a15ea913d2e9244d12162318484a5db012410752eb8456081a974c5a907d2183293dc2f524f6460a973c1fd2236352c2e4831b0742011c06e80229edb1acc7b6853ea5cb1adc35884f49d073a0c2ef52e38d6e14ea970c5a70c114b7e2488460a5bb09ec72148018faa200296dc1970a754b662d092d78c5e172296ac4310a713a361798e8d06e61cbc3aa8354a5a7012492e52d194da4b3e3318a12a59b270419d8992802b0e5c01a80149c1b01347064db184be36c2965c46f1f05076e147828b03b61932964c58109194b1e2298087003610ca962c5a10c9d4b0e33c869aa58319e432752bf8f2e1e12013c09b004e374295ec73520714aee211864ca573192421a4df382be37ca95bc2f106a94ad624a84d6a5670c846384cf787f633da958c0d309714abe17886faa55b19e475a52ab8f2e35d2954cfcf0b994a96301822e9bb7150c6ed50778c9241da03fc09f00fd1c5602987148fe30b343f84a8180a22a02951c2511f2137160278dc49e2f0e7478b529b863e400a73bc40d0056016a70ec1271c3a10042fa8e090022000c73b529980e23c82934c4890cee10d2924c0471ae603da911c60b0c1216a41f5521b8352368a85ad0b51b4547ee0768cbca3a3011c1e550918aca1632833c19b0ddd3dfe31985c8997b146c26245c3892e033425a8d851b3506ee2ae858c830f061c53c865f1425061e32a86591429058e2a48d908237193c6a08610817b0dac1b69091030e18cc05e81630782046a0b1c4890d3244642e385a10d09046e0c38633212202f424481bb253a446c1de802302c6046c29141638c661a7c0dd869906ce06fc06d85190b1a058c8fd855f021a3dfc950921b0d0a42c42cf825d226d06ee0dd8590823712240dd8cbc817b061c848929d0c66446c05e83c1230e171c359908f099102f605e818721224a74319911b0b86171c35a86ad0b46046c01191d1034e)) (q (ReplayFast.packedGroup 6 0x1d1e02682cb0bae08443c5800526751cfe0cd81a9161a37045914573844e3c021f9c3f30c0615ca1f9c4cd00420fcc2b9c5731635138e131822f00d22c9401d803d22da00f458c803b0b722c3c00d85d11612041c5868263063a04a4128883702aa23f41fc8b1b0c060fac2ff8b27099a138c493810916460c9c3928b170f721fc2345c107161a0cac47c462b849e2c3a314cb2504ca2c52207c10717910e660838b0d015204a420785d10bba17645938b2507322c740d48b230342135458580711c1e3c8458982bf0ef62c52207c1c5020e2c34094821f0e9617d42b9810887c3071480a821f057e176458a8b2507bf09bc70143dd84c64cc21cacda700d206a458c801916460e5411784d50ba2358408441038642071411d82c904361d2c3a485f51bb2002408143d5820e1e320a1c3211611041e08583dd020e2c940a18b1b07be40cc590840303362c5c1ea819916120c8447643d5820e2c941ef90331642050c58d8da71632042c18e83d50b720f845848de30032244c8b6822e87c3134c81087270f064b2c9b343d5863a050c58d8107164a0f7c8198b211b4e2c64085803b0396378c7ca8b090b66408439287d907aa1744117414382860f7e11b8107164a09446e98b0e828706649b3814302160f7c78092a487bf042c1eec19b04862c5a0a1c10b03362c5c0a1824384c61d920a1cb2703362c5c36c8543161240cc59084d12066042c0cd8f01045e08b430286f326a22432085c107164a2c44121823702862c840a78e2b033a2c8c1ee8b1b1cda355c3fb8b130036009458785b903920fb41f585d109d6377458487470e7e07a414b8b150646042a1eed3651622090c11b8107164a17640a18b211c562c641fc8395033a2c8c23783e10f0236e43bf85f50646087c0078e3a8287090c11b8b11020e2c940a18b19081e0f7458d839503362c5c0ce819916462c2423783250fe50f769b28107164a050c58c840f07ba1fdc03385b900360fb48b6812f10cd0f765888e6d1626090c11b81231c22065c5854143820e2c9438b8b1102862c2419183dd1636176420184d313ee26944f68acd23450f7638b81431612090c0918237162239b46a38e4b162617442668f831bb90f56207862884872c441ea8b2700da090c58a8107164a175c165814f02862c845848247064608843a787711b4e175c58c840f0c52354c2dc4243820e2c942eb82cb04861a2c8198b2100da050c584832304421d3c3b8862b081e369c58c43d587aa401c58a43d5a0662c445908107164a067459181991612134417482e30d2a0a5458f83dd163639b40cd8b13162e065c0e48325165a2c2a083c3df1636041c0cd8b27162e0f5458a826f1bf50f7e1ef8b1104ce36ee6dd801b00d10f7e0cd8b171f3601b403481230286006c7448b091fee2c9c78483ea87ab3e6c1ef83d526c9088e80a8b0e8217088c0a78d6f1f1e2c94587825121f22c6c0858d57099a1d0287cc14f1f1e2c947158b1908de0e541fc87f300da098c588410b9f1e2c946b78b0f04a2042c036872504c636e48018b109fdb0f4c58e410b8212042c094812b00062c3453f8e2b025629fc091806d046e1fdc587838b162a098c1378b11164a0b242dc83451fd94086269812f0211401e0cd93549cdb066c58b8199059206740cb8b0916462c2c1928f0b1cda1c946dc9015161e1d9413482a905c539b67bb8e6d099a2c843a08d569f3709bc3b2c38b1629088e0cd8b168017013c192800b1bb21d943a4800f0445002e004800b1f353ede0e4832504461c8c7bb4f9193f629842858a289a9f119c6a74f09899a0b2c7c18f090bae2c946a89021161d3e0e3a585f506460422784c2cb06460882744c03b24a936ee2fc83ec91f30e3458b48e39a8a16323d5c36505251e467168b1c8f1b0e3458644859baa3c221ccc39907ea4d4c58c4399a6621e4c58c826f01520e64231878d07c21df43c88dbb09091e3623a84230f26116c220826f0ba2354403488f9161e006411d822f162117be9988b0c8ae706a487c43d587aa2c448198da716422c6415f823f0ae635445874573864604bc0e29015200e1d3c3c18f8287ab0b3c0838b2707aa17cc1338f33045e08cc79290331626006417f8b0f05762c840328de3052e2c2412584d311c613e40d48eb8820f0f7c0cc8b090bde2c542b98123020e2c4413383df03322c242f78b150ae6048c0838b11029e2c842388da716323e0c3bf85f502120c747c64107858211c49ac85dd064608843a5874f0bea1e0c7db81068bdf0f7c238879304de2c648198b211f061dfc3c085f51b723e3c09185ef16220b2c2ee83230446003c08345ef82120c749b0457380ce1c5c58c83df00762c3c2b98b1104ce01b22b9c2390bde17743c08db90f19144e7c78b1487bf4d9426a936687bb0f745908e2b16320e540a7936308ca35bc58785b904a23a24588826300ca006411785d11f220f821eed36307be4dac9b683dd03322c240ce8b230ae64da4393812f0f56144a9b6d36308ca4db41f243dfa6c611949b583df26db134c9b2536b8efe17d49b4c19d033606645918b17032e2c2478583211c754d9e0ce8b22a6cb0664584536388020ff41fa8a7f164238ac58c536184c63e367c68068a6bf044c199535d85560b8a7dec0731f794d6e0d08b0aa6b3090c11c8241164a2c3c6a88a7ea6af) (q (ReplayFast.packedGroup 6 0x25c0038b11001a17446ee821d04422c4c0e1800f011e2c241928b17033606a45868b231c1211ac2668790811f067c0d38b0b164611ac58e83a30c920a4c21d834d1ca9003638e8093000e2c440478b17001a2c8c0d3819d1612041680e8b0c811f066c0d281a103522c345848f0b1646382423584cd25462c72006c46b1fd9001e0068007161a041c0cc871114fd001e0038243026e0036006871d011e2c5c3c681990286095a048cb0d020e29fa047c00d0e3a024400381a5034201945848f0b1636023c0828b2707e63c32032c1a5034206a45848f0b1fb22c8a006c0070e0200340328a7e801b001c0068b2504ca098458a8b0f03ab028c97e400d800e00340ea8b1504ba2c3c01482c71fea017c586840703322c6c5848603011e2c9a0eac091000e028c73e825925fa2c6420d8407161e2c8458d8ff30c06392c59384eb011e2c22048c0070452024453f825304ba098458a8b25014607543808e7d053e09620eac091000e094c53f825d162a0c740ea4253812229fc0038229063a0034587802904a62c541328b25058e1c0438e812d05010b1e02f8413053f101c58c8d4716350a0658b831d0e3a1e3412bc199032e2c247178b0a84a7024453f8029063a003405180590e02075638e9355025b066c0d281a1161a1dc45844091800e019608383dd1619001e0038199161a015e0d288f8800f00345848007164e01942b9805680cb024412b806481233e340838b0d1e02094a032cf8d000e2c9c5848dbb01222c6a02bcb09001a29fc39d8281014201945908057025a17d4382806100b2106c2028029164a2c6c7c08b0e800f2c2400681d5000e0a7c0958a7e853f2c2408381291619075600c8069161229fc14f8a7f161206b409380651642054c0ea429f82560a06586819b162e0674591819716160034140822f045a001c2e8831d164e38bc23982cd0e4a172c3dc80a306fd0a06586819b162e065c7858b0b0386072c0e98b0f16260a7c1408dcb0ea5019653f800d0142049c0328b27000e072c587802900b21c0438e88f903420fcc128cf0b0209019653f8127014200341f2857300ca000400180291b8a2c3c16082c711f22c543a78b1280cb049c00685730142019402c80091e61019639d804d001a02842b98dd11b6a2c2c16681a1162d015e59084d107c500463a08068801b08dc0088b09034a069c0cc8b1716462c3402b800d05ca08cc1168db100322c3c032814716421d941288575164e2c9423986d91b4e17e458c855916350b9611b8057001a00443458b0880af08dc091805714fe019401d8b0f04a2092c16bc5131649015e3148011846e015c0088a7f0256003202bc237045a006402b812300ca1cec53f4057846e08b400c806900190046008823700ae17cc2fc8b271636024412bc12300d90246238831d072a0f5458b4057845603fc59284e304ae2c52008c2371e05003653f85b9164a0034792862a801b16e45928a7f009a17442f985f90bee2c9c58d8471001a2c240d2819f034e066458b8b0b16462c3416686d900e2028473c87130e322c643a887b90cea1a1c008822d25ee070c5898281052a0b5c1728b14802308ac127832902321214587400d8b722c942f98b270bf22c6c2388a7f002200341f1401194fe08b40e5862a801b2c6c26a8b270ba20c7408487270f0602441f38057001a00446e282c1058e2c549ae8b128b73096c53f4007845e17cc59292a51636001c2dc8a7f080e20ca2dccb2500ca01ac01d916d0b7220da003c22d02262c2400384d507c72c8c0d4819d11f22c32129c4e32661001e116811316122c9418e822f0ba2042439385f50f061c141298a7f080e017c00383e284a708b4089810709c617ba0eaca7f03962c3c014825303aa2c5c0cd81a5034206a45868b091e162c8c05084d100b2079c08241d594fe072c12981d3162607541b8876f161a065c585836110611dbe1b888f884a72c3c129824d164a37ec58a476586e2067c5858765022636c4119822d25ee2c3c2f981d516260d84592835104a223d23b2c065003200ec1178b0f0be62c9412888388e7f066409d8b0c8ab3133c96585590f6e1dfa09ccb211e2204e40cc8b0c8e7704dc58681990e2304ac58446299612066409b8b0c87cb11c4239846d16362c8c9948b1c86ff1fc458a409189aa0f92047c237011e066c5868091024e090e1ee8a7e811f2c5c1218b17046e29fc1bf8071000200240478b0b032e2c3409380590e021c7439d437f94fe04ac53f8b17059a23e45868197033a2c2c591847306fe00a4587825d0b96028c58a437f833a2c8c36c8473032e3c2c58582cd046e013c6da80a3014a2c5458f8265164a0c8439d87250bea1dbc382837f1c16017c589834d0836074c1458b2105c2388a048c1a1161601c41ee8a7f012218a439f87648c5306a4591847303422c2c0388f0b14fe028404892570e222c6a048c2c1012218a22b9c31d045a4bdc11981cb16262c3c03982c70f021cfc2b98a7e8f030c8458b47718fea2c2a3b2c1cb161d172e059807106423712048c61314fe024416382cd05822c4c58b8b1503a6066c0d281a103522c345848b0b1e162c8c093874f161e00a412980591ba21c0418e871d046a38247ec84cd163605442ff8e4b1632172c2dc841310cd1d3e80b83811e291c4603892990e2213340158e4b1631) (ReplayFast.packedGroup 6 0x1e32004c0071622001458f802b00060b240068b1b064a002c3f784cd046e0042001c005163e00ac0068b1b000e2c4403a8071012a2c7458583a3033e06845848b17001613341f5400180ca2c340028b1f0056001c588800300e200040048b0b033e06845848b17024e406c7384003800a2c7c0158013000e2c440018b250492385c1648b17034a068402e8b0916160184380871d1c89000e0328b0d000a2c7c015800d1636001c5888003164e17c46a38b1900b60b2416182bf162e2c4c58a81a900ba1dec5918e77087e15dc703405b800a2c7c0158013000e38645884003800a2c7c0158013001a2c6c0038b1100a21cec1658dd91c2e1c0c11e8e7700b62c3c58c802500060e6c2e283eb1bae13347618dc909d62c22032c005163e00ac0038b11021606640cd8a7f161241ac58b402b814a02a404840138ba2004c53f800d1636001458f800716220fb41f883d300360e6c1d284cd163a116c03380750882048c08a8b0915022c5c0d081a916161504591852b13c5004e2e8800d1636001c588801307da0f4c1cd8b1d163201d401582451c19004e0038b110592086410a8b1700ba023c096400d800e2c440068b09034a2c5c1648005163e066458680a9002629fc2008465012e17740328b26812f091437b4065800a2c7c0068b0903322c340548465033e2c2c0388007162201440d28b1705921e2c3c781a7164615dc0098a7f0802120c21e8d4f0d0e02643db85d10bb21a0c59286d70aae18ec294852b046e2c747068f7d00562c62009c007162201440028b1f001a2c240cc8b0d015211940cf8b0b00e2069458b82c91bb21d243be8013028e0194033831d007a393458c84cd07ea394a009c005163e00345848199161a069c59185771642163c00983fd099e219408a89e880272c84006873f161100360028b1f08ca001c5888051001a2c34054801309aa2c8c0d481a3162e2c2c78582c9064a01c46ec8dc50e92048c0938a7f00cb001c58887f700da2c3c11b90028027001458f800d161a02a42328013162e0684585806502524a62032c00716220afc58a8013162e001458f800d161a11940548e1d14fe001c5888d53161e08ec19183988027001458f800d161a11940548e1d012d00360028b1f08ca001c588810b032e06740cd8a7f16162c8c58b80a509aa1f82002c0071622003459282470206004c58a800514fe001c58880651612069458b929b1aa62c3a032c105000a29fc083810300262c540068b25000e2c4407f832302aa35bc58781c5043e019400d8066820b040c0098b15001a2c940028a7f000e2c446a98b0f2536071458b81a516120c8c10d821f07c20b2c2e8806516362c9c00d83f10d2a1c842484103800a29fc0838b0d000e2c443a585f502062c240948e451616068447c4103834a2c5c002809787aa29fa032c5d10bb20fb458d4013800a103c53f400d800a29fc0838b0d000e2c441ef8b15057e029c0028a7f1aa22c3c0838b0d000e2c440068129161206940cf81a700ca2c5c5858b230e9201c40498f1a801b001c58881031646024c009807100122c2c0cf81a116122c5c0068325012d040e08181a71611040e0d18b0b03522c5c0038b11064a37d404bc723012d024e23780931635025e0038b11000a29fc6a882228027001453f8d51161e001c588805101321c642fa8db900ca004c5844065800e2c440d28b17063e4052009c00514fe35445878007162201440068f0b0342040c58b400d800e396c5884005800e2c440328b17034a068402e8b09161600142fa8e44800b00145928065162e06a4591805d0342066c58680a1001a2c6c0498b0b00e2001c58880510e0a380458780130131024e239846b164e024c58e4013800e2c4416182bf002500360328b1703422c2c038819b161a02840d48b23034a2c24785805d000a2c940038b1108de13547ec8fc724ae17d458a82c30e0a2c4c700800d161d01960328b0903321e32049c3a31fed019639d800716220c94164806504ae2c340508b5880cb001c58887251b7209140038b11064a0014592860f200636dc0518b0f00272c4c58a800d855236f2002c0071622092400680a1161a06640cb819b16122c2c58b83250e76095c73287250bea00146dc8705058e1744636400f8d2a1242006c00d000e2c44124800f16361764203801305922c5c02e8065011f079c030400f8e76003a02ec19b034a2c340938b08801f003c58e8075000e2c44124800d0e8e2c9c02e8b21011e37fc700805916322c3c01280051c960e6c6a386cf09be17442fd86b904223e248a582c3162a3c54589408f80ea001c58887010e061c7478d8b17034a06845848e45161501760038b110492023c591841b00c21c04381871d1e362c5c0d281a116121344128400f8746001c5888249011e184c1e98e2d1aca17440078b190056104c02e87011b7e377458980931ad63c74251816f1e520a4a049c5a70c921822007ce2d07a6114424690ad1e8a169c80f400d800e2c441248093001e2c9c0478b2308de11ac58d8b1d0746003420983d3163211442469269091d00360078b270126023c591846f16360034380846b163a0e8c030805d027200940158b191c5a114470a848c811f001c58881a7035206745848105162d003e0498097000e2c4423983e51646069c0d48e13162d00366df87290e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x197c32c836906ca265c2d089990e2623a4585899b12d20ddc21e8aef12e218b44c986bd161a150c2ad898708ee1fea586c4a301fa14e40cf83d31d9a427a585c56720261b2c74d4b09a4f2156c57ac1970b192bbe2d085c91dc23d72540c66306d2263c3318aef150214648454a8195de13f4540866306d2263c1b6866311aa288c52d89f5036626fe1d884770afe363495844e789ce067c07e492b925626fa577c56915412bb681c8aeb9d3229fa55cca7f01a64af43b54aa1894603f429c819f09f213d41d18d64950310f4251836915022a7e7b98464953749e42ad8d82952f19e47f84a818a2e198c52b4a7f86ee4ada52bc895068a263a525c0c102e5291624c854f09ad27a636086c7138d278e24c8a6b1e8525e68ab8a58921b037c075802291fb043c7fd48f98a0241a2476c6bf21ed230e1ff8aee915b10ac9a04867827e35a242ac5a72629213e28b9310906f1b3c97448338dae471a418c49b261d1c5611c871488d30c0491440ab88d202aa415c56b21e91fd617f912a8fe714dc84c47f1808a365a3f7c0f501f2011c77247e180860e7422a83cc8fb3192474744178d5e4062111c22315da10141fe83f715d5088e111841708221024579441799da105c5744223844633ba3ddc6ad0d6a46223dcc0ed1e7d1ede2bc8da50a591eae08781508f2315343fd418d8a7e063422e478f8782461c2e386b30b4a1324753908e8f1b3bcc899410182022fa23c5c3b51afd091e2499051048d1e0e1ed8d7e8f03146c6c4477f85fa0e0c3bec3310666067c003477b8b3e3af23b8c1bf0b191dbe3668765870e1bba3a9c19b0b151bde37b84c28ea306f4869474f808638923a5ce3f22311d2624f8297235d1d1e0ce85908e870f0488c47418b2a185c2ef42238446341a39fc48f0b1105fe069817e8e770f24394c3cf00861172393c99906762712336c66d14ea19c453c466d8cda19bc539472394ee29f43358a7a8de715ac29e853903421abc379471d8cfa39ea38cc7ab05751c4e319931c8e2310bc99184ab01ee011c01f8f5a8e0f1a0c3264705808e2ae2289c51316522caa37bd15d0b151aae2cf91168d430a240ee468b85e20c4233acfef066918ae0af81af06e6366c74c92fa8c53057c97d46158cf24aea304c2f5183d181617e8eb8859b045c6d582cd17b649f216fc37105bd180617987e48bff159c7b045fd89463aca2fdc4ff1ded17de2c986a11e92193a2f7c1350d663afa2ecc3771bcd172e71386528b73165436186aa8aef12742bac42f264515ce2d0813500ba3d6c02082af010908ce2f982328ab31b0c3d087cf185d155e3fe85538ece1ebc8d583548a834c840b9451380ee2ca45e682a317ad13b600c801d01ed138e0238e4e89c31b24377442788d6109a268c0bb2105133e07684c509071adc24f84a123520c6a238c2f51e0e46c2232d3211c41116e25584a91a85110633c8e72887f47844e344398a923bf220dca050cce250a207c57b20c214b21f9c5491e4e14ba1f1d15714cd023e0478fb107c629ba1f3c9a5067625c21f2c55f02c90f8e2d98fb123810f86010828a87bf10bc72b43dd829a1faa1eac01d002e082a1d2d21b0add0e661d58438872b19e4376437f8936127c947432982260bf4836432587861322172c2f501d20c6a16fc27b06a50b5e28c9334859b011401d815685970bd48d142c985ea167c60f90b0858f0aec1b2907708b90a7e1ce843a852f007c00d80f485030a0446180cb12f10a0606680cf115909662fc83d284af20ac4274097812e2d7c5a6829716ad094e1298b8102662a7a129c12502562a5a128c545148909265258a3114ad091e35786b70665090e1ed85e684472bb42068af48443169c2d08634843f01bc15e829905bd08761618fbc84332a8454d42158c664b9a108c49b2635079e7498f6c828714942624139850e194a09ac42f0ca504b60118d37235d049e042845e8217455c36d41078d6a1ab4198410583f24b5a081cfe9025e04f409a40a990aa0de442d4097812e322c14e8c50812f0a8c14c8c48812b06848ea40938d2a0b9a048c4e109da3682047c9f50c2a27f2032c451091d01863a1870680bb16842e6405b8be2351c7fb863500af0e9c2e6402b8c920a4a009c53b0875004637186b8801b17fc30286b88017180c1f640098bfa1802003c3651fa60d82002c6eb0d5a1932001c325200a31b2000c00b14fe041c5868001164606a447c4001801629fc0008005163e00ac0068b1b000e2c44233800902461fdc0338b0f003600f41f68b190ba2102c0018fb305ad00260058a7f020e2c340048057161100260028b1f08ce002c53f802b001a2c6c0038b110022068458b82c9064a00242e883f107a6133458e80751b9900460038b11001629fc00882bf162a354c58781c51616001458f8107161a15dc233800d16360c8c722823b0e4a1c9c6dc87bb043e17441f883d3099a2c74295855280232c2c0388f0b000a2c7c233802b000e2c441918dc4801700040028b1f0056003458d80071622105c206841916422c645928d471c9639042e885f1099a13ac5918b271612024c39d82cb00164a649ad8b168003001458f800108ce0f8a000c005163e00ac0098065161a000453f8011162e0694584812903422c2c0038b110646391439283911b722c546a98b0f038a08ec10f401180ca) (ReplayFast.packedGroup 6 0x126c6a484c2916b06b4940476586da0da412c876506d2145404e836d06ca22d4428897d12d206bc2e18982916b0d1444788771106217c7a082f102be1e543aa926e8ecb0da484391470d9615843b248b386da0da412c48a385e2057c1aa852f210e0dc42a18f34911f228c44780cd019625f2451c877105a034c428489b8a2a2a6a449c96112d522464b4834510bd203e8da89868fe3492c93744e798ea1f6c648444986e64bea1d1d08913310ba644f865d1129096645883451059083648980ab8686263a04ec569041a02ac2518539013a03f40cf8ecd05d2096419742e9894614e407e819f1d9a0e8c1748f051f5a080c5ed42e9894614e407e819f07a63b32106c09d0da6128c1b6836501fa067c29c8ecd01560cbc12c819707462edc943815d1616139c22483691ebe08a430187f1215a40dc041820d21a60ba42f6c65723850ba64eb898f1446235452d8ab914e1083600c836905d20aec0248045041a05445bd85ec8fe310bc99782ab0d361fc2006c00d06712036244869e8fe3283432e8a148fdf1974382c65514d902ae0d080fc813b2c2c1b483650e0a02741b9843e813b0da48a380ab06760d941b4836d0892139c04e870509fa128c28c89a9138e22e48ce90a12152034c576815d0a763afc2a189c32266195c3de89bd1a7204140c840ab81560da44af40ab86d2266c14a836506d20db404e870506e60bcc27e87ef0a32261c406880f116206cc3c6854301fa0574937876b0eda1d9c3e188050ee615fc83f8393067e02aa3c6c78d20611fbe1b4834110a11f9e08285ec8e0b47ac4b4409d86d20d9404e8891013a0cec22483690fce1c1454d89728e0b0da4382919c8fcf1f9c1b4899b013a11241b487770ae2139c251836d06d21fc48ac853b0a8640c440187c3226622c204ec36912be0d944d087e7138e0d941b4836d0892139c3f3809d0fde1ddc456857107120ddc1a188ef117226bc0fc8105036622d41f6915f0caa309c4e281991f563dfa3f7c7770e0a42f44ad4705915a156e2ad84f2813b139c22484a306da0da41b2809d0e0a1fbc449889b137a195c45989b712b6228c4ce842f1d663afc8eb91e70a8605744b3926e91670d941b4836d09ce1fbc4498449013a1c144de8657094622cc4cb85691d6522ce251895d116e22cc2178eb31d7e0ddc8f3854302ba29fc4b3c76d100a06424aed0a9134222d606984a315da057475f89c29137156c867489386d2224c44d86570676263a44dc3690676265a449c7ef0e0a0d941b484a31d7e1fc4448c33b12d11fc60ae88ad06fa37943b688051b22150c27947ef86d246943f3c4a30ace404c365819f09e91c161b484490eed0276393865d0caa1c1404e89a7067625d204ec7e7085e26ec04e47e7894614e429f8e6f0a8605743f3895d135a22d44cf8ab913691f9e81887fd0ece379419d89668e0b2c2c8c989908bdb17b444986571135139e54084e7153d17b632e86551121139e456836909ce2c548a344e786da22b4251836916322c5c7b8932306da0da44568b19162e2c343f384e70a2a1b4c251842f0bda1c14180832500451c161b284a30da6139c21788ad0e0a0f743f780230fe2020c2308b1104e20b842484b1184ca40dc15d45ed8d720cd42f690b68fdf1b4c05c91f7066a17b46be47e789463b6458887ef08ca02e43f34b0d86d20db44568b19162e128c58684c31db22c443f7846507a640941148b1a961b0da41b688ad16321b4c2738b1b04522c3258dc8ad162e1b4c251833506024c8c8168325222600e413a4b198da6128c3fa82ff1b420fb419a84e716212a7e1b4844915022a7a588ced909461b4c42784f7016a1fba54fc4a3156a145c54f4a8195020efc5888b158a2e15a42794b1195020f041b4844915692a06251836d06d23b94264851715021ab42728b109503128c2648ee50a2e139c540859f161b15a47af4a8186da0da4822930088932a042248b0d246a461c58a8b17921a3cfa58aca8108922c3421e918706d2128c23284350b424c747b84b0d86d22a0422484a3161a13249398f3f078e16fc9369146961b0da41b68a81089210f42518465161a145c14b9147086a1684822926c9627298c0d988dc9623411498580f4961b128c1b48a810892197c26183c70b7e0efc93687270c664282279c4a301fa067c2794aa18d6213da224c449161a13f41b48aa10ab64562586c4491502197c32c843d162228ac27e89fd0a162c345314b1189fa2a842ad8f9106d2156c2d0871323d92c362ad873e8893197c2248a2b0892197c1b289df08922c34540865f0cc6196421e84a306da0da414a89fd030e23741d885a101a64ac458587610f2a1c9c1a1908914fa077c69c875523ee3d8c17f92d706ee0174991925d14ea390c78c802524a11d660fc911c889f3dbc29c4449950219641b484491452168438991e288932c34540865906ca11244ee85a10e262c42224cb13161a2a0432c836d0892236c4fd80d307621d840ef911d20c51126540911906da168472c8a9700ba1c4c0ef82b9055a4b1433486912136034c34587610eb21d7c224844f076234e439a8b53030627dc4ff83511e312c4e540843d094635cc8b2932325a60e7421a90b11d2a0f4c589476189721d843454b1389460da47b890a10ad23b3a588c34311e92c3e1b491e286231d841884b0d9502)) (q (ReplayFast.packedGroup 6 0x261c0d984430f7e0dd42be444392d222c44c1815f130e06cc39887af0db245a4063897d10a602ca1bac47f12e10d5e1b4800b0a8602744c189870a92266c36586ef06e20db445881b306ae1dcc1c982cf0dd60dd433c89970cae263c1dc838721410ee61b681f90c661d6487292350d450dd61b4800b0a8602744c189870a92266c36586ef06e20db445881b306ae1dcc1c987bf13321a3c32e865f0afe263c4bb84fd042245621abc36906ca25a41b688b102be1d9c3d7835506ae1aa413d85310846190c4cb8e571c9202e64cc80b38cba263a001c00b013a0da43678003130e260c05c85430a92266c7b480b30dd502e61b48365000625a44ae809d1306057c005898706da02e41ba88510aa61efc8a8913286eb260c0af898703660dd44be915911650dd679f8961018e257c36c8e99089102e64b486cf06e20ddc4cd8da30dda02ce4cc867d0c05000e1b280b323d60d94059800306d2258444840b38006027405983452146258444140b392ba002c059800301720bc41b4815f1fae2bb419d872f0eaa0d541a2837106ea42848d281051b4626f432e872686eb126c3fa88b706d2421c7b882df1b461f9a05cc33b137225848da40038166002c04e895d06d20d941ba872b0006293450f915b217a429c0af81050452296c8f4837112ce27c2001c72b06ca0da404e800b12ba0db405983750686000c36783b92146243c08b810504520cd452780b917f219749a18a5487730bc40af8fd70e661cbc3ae87990f5a1d5434583551d220dc41dc90a9171a478a1dcc4971e8245a474584b70a16151c32184430b7600d41dc437591220d14441888d10ee057c7eb849715da1cbc3d687551145000e059800b06da02744ae85d1099a0da41b2812306861cac1ba8a4d143e456c85e90a702be045c430810504522de45c38a5b13e2000c4b3c3b5256e256e75b84b686eb1cac1a180b3013a0dd48518a1d121e041452789ef076a142c32e876112b629521bac95d03661cac178834301660a540af8fd712e61ccc39784970eba1e643d687550d1612dc29883551d2200d42dd864306ea359a395c34306ca0a5447a810513ae19746ae865705c218c434d867713b902ce005836d013a25741b48365018e034c0658967036625ac059888f0e560bc44b9c3690bea478c08b810504520cbc511837106aa1d9c3b9865d0cae0e4c5158a29059e18c47a3496b92ba002c06380d30196259c0d9836d013a17441b48365052a3cfc0e0888310be057c8a38343061e3dc40068bf1020a08a4156889517e62fd432b87da92cf287c79f888c92bb0da41b6895d11620d0c3678259114a041411488d50cba23749a1863103ee489a4b1c2b105721734771865292c3126c3fa88b692bb0da41b688b106da42924adc1df268522de24d8f3f0a2e213c48688b58736130a163c2c70d3922ce8b490612265224e1128022910b066c98c400d82e6030c00f800c90c3292c0d08eb8801b1b4c525819f034647740d0800d07d9216e3318ab490a7126c2649273078e214c25785f490a7126c5ed8f651e0a3a941a881a30fe30fb48ee42df8cfa3dec16f932e8ecb0ebc02e45f5a28e3cfc854400b86da0da400580c71e8a0b5c4474339945a034c46f400b8bea0ce400584fd0ac202741b683690676266c4c188b102be37943b5876d0e6a201436c88b520611c660fc82e10b9e48d474990e50d473a0438c40b392d202cc45d45f586d217d41b2836d013a002c4d084fd0ac246941bb87650a86257c45c89b302be1a8c53f476589fa162c0d68765018e3d143dac95f1172034c854476592be1c2c45c815f15d6366a2b0c6cb0ac21bbc0cd8f388e5b1ed43d9876d10061fc2351c76b0eda1ecc40286a30a5d112e2b1844a8beb002c27e85630be91cae0af8a1d01a6260a36cc9831b3622c2301c655132d17d62c5811f03364d422e1c37702be366c3978d390eaa1fc22aac01f003603ea1a8c6b50d660474062433986d20d9416b8890858b0fb47d5428182be125c12bcf6b25f5002e16b800a82c3034c6c940b381a6273a04dc1ed03ee008a038cd732695005604d8f3680170db41b4876500163d14999883101ea02d40ce88b68017158c1b4836d01f215544598765013a13341b28d830b12162c0cc819b02c20a04038800b17c22d1402780b326064b1c15882b91d0217d466c8c8f18aa33240e3801480170d943b285551b0616241b6858b0332066c1b4809d116605841408d5925ca13e407c86d701520c7436983391b52002c1628d27177e05ec5ba92c70562346c3268c9d0c8a095a162c09d099a0db436c8bc117da05ec057933d16ee1c7c96382b10e56347464f83511ef10a066ac92e509f21b5c6098c0b0db202a460a86d3067236a400541618b16066407c8161178a04945c741618b16066427c819b01f213340b0815f05020ddc5d341618b862e9c5c182c5016605841bc872c8b87032c0668962858b2efc5c186d90a562f045dc90771ada35ac2168b9f07da0b142e886031f6e2e722aac8b30eca15c404e84cd06da0da41b285c30ac6360c2c5819903364c649728853019622dc07c8b8f174e2e0c5df89e106e6057c7bb8fcd0aa9214e442886102be302c764885a8b87158c4598765013a0da41b28d830b1606b40cc819b26324b946ac898510a625ac2e1815f12fe302c7b28892916f) (q (ReplayFast.packedGroup 6 0x426a0c1c36506da22ec1b488b10b2e0b7c46d88df265e0ddc96e400d86da0da4458909b06da003446081830cbe23741dc86630e2623522bec65f11b90ee62d083b888430a142d7928483070db446d800d219102762cb859911aa041446c400d813a0da41b682590a3622c41a188a5067622e41eb88dd0306236c00684c30996127c250890d01360a147c3418386da060c88243d7891206f42c843578d7e1b7436f8eed0cd2153c46d88cb085e39ea0c1c09d06da0da4458834304b2229428d81f902ff4c6c3598ebc813b0db41b48357013a4cfc0bf81f91d7a3f3c2d1890d04b105fe1b68369217502761b688d506d222c41b288bb05e2000c464809d02fe232c24c85b90cba23640c188dc82ff0db446a836d02fe0d5a04ec36d11aa0d5c468836911620d9445d82f1000623243b683d711ba060c46c88bf0b2a0f64465849d08424adc0ae8ebf0139108646a88bb06e20dcc1bb88b911be1b341ca809c87b3141424c85451c090f5e1b6800a85bf0da41b688b106ca22ec17885930b2e236c16f867d0c9e3eec45c435786da23041ab83b98cc623521abc36d1182197c46e83570b420dd632c88da86af0db41b488b10e26426a163c3011c3509fe32e88dc830b19a4541418386da0da4458909b06da23441b288bb0006232431882e1216a1a7c45f88df08ea141435f83770f210606082909a82ff15dc04ec65711b5016614285af03b900361e0800b8cba2352001c36d06d2000c1ab800d0016231c19d82591e5622e2005c09d06da003446584970016234402c879d02fe23740c181850301060e006836d02fe237432e88d506ae07e484d417f86da00340bf88d500b21e740c14185875e40fc259418386da003404e88cb001623441ab903f1fca0ebc3ac909a82ff01643ce809d06da003446584970016234488388be80b302741b6800d1196125c1ab836511760bc400188d900b205fc46a85950fd21b140c188b882ff0164321835706da003484d405986ae0db400688dd00b2426a067c63b1d2501661b6800d000623641b288bb1006474c46f86cb0cba235432a88db0b421dac1ab817f019e032406a800b11a2201c404809d119608dc0fc931d030222fc81f8613075e11fc7f293130f361e5c1eb83d90f121efc2108d9f0afe028402c83710e02390c6da827f0de905fe04e836d001a232c24b836511760d5c1b4817f0ebe1a2c19d834304b2077c45c88a5030a0b1c46e865d0cbe195446a88c111b60f141de85a117b647dc44991a2858f0d941b6800d11760d5c178800311b20b840c1857d11a906161b2836d001a22ec1ab82f1000623640c088dd0eb223540c1c5950cae1fa446d86bd11be0e1c22041818cba195446a805d11b505fe1b6809d001a232c3ce8f41001a0db4005903f11a10036005809d06ae000c1b2800d13aa29340af8345217a22343698f2b143e456c069817f0ed21dac3cc87350f6612dc0c18e8b075e111403b842308be281a0bfc15f256e29fc1b8838d14ce1bbc6cd854322f21cba068c7350f3a366c7a081ad09fa0552006c09d06ae034487f809d01a227bc04e836501a2274c1ab800d01a606cc285818502fe06044df8a0482ff03440bf418583be07e43b083b5149d0606006850b013a03440d983570302295423f865d0afe293c3df805d0f2e0ebc9584181801a142c068835701a606cc04e82e11d2a293c1da92b10f3e1e5c39b87bf030a15fc03b8475058d05fe04e8a530cae19545278a5505c20ee2068c17f06ae00340d9836502be03443cb87bf0676268436989c90a163b6c354838713c103461b2817f02be00341ab80d301a105fe1ab834506ca02741ab81b3001a034c0bf87330f321cbc3d68755067606041b88375087e17d47a091691e7a13f42a190d5114117d64e98aed14b10dd61b2809d06ae06cc00680d302fe1cdc39987990e5e1eb43aa818106e21f1c36586ef0a8645a4899850b13dd060695b89d301a347c47a0400d83660db404e8357000613341b48365052a003450e89cf144e057c1a2887721520c7408b886106ea4adc3b5876d0ece1cd43e188050ee63f5c0c08393018e034404f89e70aa628b44428bc302aa4cf427e871f23023f2a2a9c6bd0a921b7a1bac36506e248ac98c8a2c801b1a8c1b6809d06ae000c1b483650db200341a2837502be1c2a1bac49b036617d40638aed0676271c42c89a50d96145c06f84c302e6351c27b819910ce0dd2006c6d90366002c1b6809d06ae000c1b28f2b038200341a28883113221a40af85530936031c26483af1d860d5c266830f17e20acc0fc8bf7222a0e2c2ca86170b7a1f1495b455382be3f5c576872f11421d542a992b68db30d5c001836906ca0cec4488f2b13411aa60d991331db6150c37789e08d47000c1b48b0f1ee23cac8504351801a0d42321c2e103f215f674a83b88a8f1654221c3b51e9d0dd65fe8aa5080a2ffa1abc00b013a0da41b6800306ca22c44c3898312d206cc0af835706ea266422189970a8e1cc43d786d922d2031c4be88532205154e1b893188a8f0da41b2836d013a002c1ab83751332000c4c989691162261c0d9898302be110c4cb87fd2202266c3df857d08ea19644bb93191cfe01dc746838712bd110e4c189870886154c3b987bf0ffa0e4c2be82cf08ea1a74334867914a2266a221c37106ee11044cd43759162) (ReplayFast.packedGroup 6 0x37cc4fb87b10b2a416a636cb9f18da21a44fa866319162792649c56510690e961d28f68991715943a84b878cf22e1a63dc485063531b6091914518cf27d41b48bf6971f19e434c4b8d971e2e32624c6810dd930fe24d91b2986b03b47604c3383361bc2617c1a31d35307e0d0809c825b3a9c0964095812a1bba60ac71704e90dfe359837e960347bc073851b037e132c2c8858b0086115c0d18b0097ff033486b4bf58cca2fd25fec66313c92fde3328932909709ac34e4287850e2e32066c0d3019a212a5c0cb810ca52fd61b2893297e30bf41c18eb897db199432e893097d315747594bdf8aba4bd48e5853c8de719e421786f287bf19e421781db07bd2f6633c8e1f0dd61abc0d0853a97af19e42ae8b2b1c3e2f5635781a125e92f462ae873e916715144594bcd8d6a0be45e5c28b25812f165e28084979312242c88e7f1c4a15f45e2c01b08752f0e24485651785046e2d3811a978716340cd8e1e97733adc97d4b9f93ea2e7632e89fc971f076c0c992fe971b395c36c92c0800b19e4002864d03521ab41ca4b878d9a3dec5c1c1a90dd52e060c986b896f300748c64b4596f21abc5a24b79885e1684329835f1d7d2dde0d48eb296bf0d7c29f4b57811a3d4c020805c968b0d9c2d08b450ae52d4e2178b4d834214f25a2c135078a0a241ae8960876f279c1db89f49677257496a8022965f389c35c4b2d836621923a9c55d0ea52cae2ae86ea965307bc8d485ad12c11b662d684328b2f1b642cb4b278cfa3d9a592c55d0b151ca63948d7896470eec2614b21845646e258fc30907cd2c761fd8c7a9637166482e47238e462f2c5e84aa18d6e2a8258cc5431fc12c561fd8c32961f1a043754b0d8a5210ca580cf2303292be61bc85fa95db0c8c63348cf919e2f7a55dc23f15752bae24a8f4e849b09345644ab982be454a30ccab90c3229a431289f68c33187c30c89f4957323fc48986171229230e4618b0119ee342a552c6a919d12a8e97f8652918734844618af8953f0f047e84a9b829e369c2654a8f8b4a072c2e44a81870e4c6252cc3830729294628c8f9c937726ec59d4a35a2ae47f24dfc65d145526ee547817d02ee2cba313c54f1e85188e31189fd0c4e2462311d0092016188c47f49b78caa27ea12fc03b04be01a2188d2b101a60c424dad23312e126b66868d1f07fe34924d3c4d512e5267e35c85338a66064a4c2c15f233113de36984f71f561adc4ba42dd85aa0b744aa497f9a6e13224bacda9192525ce4d8833f121525ae0bc88a4898f24342634967871a0e445ec49618d72257625584a9004522ee4de833f1225228e4e2837313bd02c6452833f117100b604f802d01610ea61d48f069127271419f891885b7246416d88e6910b04fc6e7486181762fe2429c591033a1622404c4bf1ab51d4e3a986ee900f2fe49a585cc8fcf07e496b85a121011f8e44f834513311f1e52183db14e90a0e5318a4309fe28aa0e4c1c905860a0a3e2caa3160d1dce095812515251d7e5be813315391cd6171869a8e6705c4398c4ab01891cbe51a8a5c8e5716b42d7890c8e470c8c61f404f809e01445ea470180724c9a37ac16d0ad203f206bc94b0cba2552058c0b102f6035a374c19d0ddd0af652588ad242901ce03982bd1bb11b664f8850710d11aa633687228d4712242be468f850e4b122cbc87d13da144451c457d88ba3fac22c43b985be2834333894a85bf1994331893a8307467c006c94b0cb629b2005c36d117e0db42be88d905be235400583b9118200344638003119214041da868f0b2e236c8f38677085e060c46591710ed11a3e1b682df11aa003446383b500062324280857d11b2002c24a836911620d9445d82f11e9e1afc85a88de8afb0db416f88d50006232400688c7092a0da4458836511760bc436185950df61e5482a88be85bf0da41b688b105be002a169c69325890606858862d05661a7a005c36d0006232400586c311b223741b488b10cba0602005c36d0006232400688c711ba22fc28083b91182002c468865d08fe23542be868f075e35dc75886550f2e237c46d87bf0af215144658a830cfa0b4a347c36d11ba002c32e88d50afa0ee446085cd05724b7a2fac5011aee4afc20e42d386da000c46483651176237400688c7117e1404468847f11b2186c1ed85f5100e197446a851d07720a541f88d0f19a6341c32a863b0dd2066c00788db03f2343461a8cb90b42258c62e854b014e0b4c7da8b708beb0dc41b983771172237c3668f7b0dde19a42a183578ab21ef42bc400b86da0d9445d800b06e20dcc1bb88b911be1b3404ec5650ddd002e1b6800d118e002c46580031192237445f85010772230424a836911620d9445d82f1013a17d47f28f4f0f2a19542c98d390eaa236c1ab8e4311be09ec99545f586da22fc00688c706d222c41da81818302235204ec36d001a231c00588cb11ba22fc00188c911b2197446a809d075e42042bec5a10caa236a04ec3db0c3614047f28d7f26261e7c2a184750d1e4422005c36d11ba002c1b683b911820da4458857d0b2617d446d809d213517d682388ad026a0a1401184ab02da3afa2bec36d0006232400688c7117e14041dc88c1092a0da4458836511760bc437d87e30f2a1f542be88db1dd215ca2bec8dd20ba060446c43b986da15f41b683691162198c46a82df8c86)))) (q (q (ReplayFast.packedGroup 6 0x11c7344ad7808e0f3a564cac9047e091456b4ac995920954635431f97a60c8c18f8be097a72f4c6394f6787e20eb258eca290762284a561ca41209a28a20f5cb1d1585018600f801b01ed017e02f806103d530f62cc866b1d052b1e12a824f048a30f2561cac715860fd45624c83848a2c7658e840d080231e258ecb1d19052bce56883f515a5230e57988c296ff04cc0958b7e9ebf3efc7dc4509907214244854f4792160f6c48a4f43948629542a78a7c84a30944288850510f9094644685091471092612882489e731ad41d649cd9206109448747cf8f9e1e5249ec9cd04fa24f20d8c8a114ce06c446f4a6590fa28e40d888c8946f23544eb89bd0502293a518c4771429092651b8a650a9e0922128ca3104a2092279bc36914213cd630d84791e630ec42fa4f2787b617d2792cea517b63d92791cfcf078249cc8a1804112fe4cfc0424ee9893a3ba41ce853e9e4322b45ed4f1d9ff248f278dc6cd045219ec31892229e233f3c75e80df01d63a92785c1fd1dba3b42784cf0925512cf60768b3c9e13080c4bf4f078a2e397a77ec5191df93c0e2cc867123213c060af8d80831f3aec0c78ea69dfb06fc75d4ef7893243b26b0d33f1ac24c6a711c3c1263645846b04a9b8a36132c77b8a9b1c453bee3198dcd0d4610ec0de855f21a53bde28d81bd02b5085610a81fd0d6a3dfa59ec3c116aa37dc59e84c89ddb37346a18dca9dd312749224ee78b3e312a771ca910b9d3b361df92149afb3f3c75e80ef01c23a92300c5990c012ffe319911b253a1a8c6e680230dea10ea455cd7d01ed03360668bff1155248e32d865912453ade7c283609d5707f488e4e19834e06642c6484d8b3243b240ec84d10392d5675e8e191f9d1e3e3c78b5492630c1449847198c661c62162c59f0589291635f8a449d331ac474c4b218b562c82753c48908c129462b18a5090130e7c4044e9f803e491a6e6c5a31b9937de24f91ae9b6b1b4c9134715809a36d210fc09f043d00be017871488cb128c2324b1b84ca37da466c2f5230522be3618b1a904f425441381b51199207640e88ae99fb00fc8a14b0799fa344c1fd8b069d37335c57283fb19992c4601f8039162209c274cc6b7162e4bd2495c6b91baa12fc8e8487b9256199443d40818102012a2b0c5190ac13a2e35b91af05f233b419292149d13157483381ba9cfb127c67646078cd2181a15ac55d1d3d022615a80889c63048497984a109892fce3648752945f15144f1472f945e1cba598c1a7034a1bba544c56d1c6105ae182838502d60d82387c70f16622a245f94733860a1cca73dc2791fe609da73cc15f22cd2d5624483c1101a118443a85ce889f1ab42274b3d8942350a58bc55d1d351bde2b186f695e72cf47d78ae908162bca4fcc51709362c8c58b41439a6e050a498c16b16a924be49789f90cb624c2497c6550cc224ba73bc0bd06dd39ce34d90171ce50d6617983589ce7392c3054e7192ba05b429f4c8b9ff2322a227c6b30aba113c5954e6f870e4d7a6fac4691be939b62198e489cd3476c07b4e65817e0cca72dc59f1f2e0e6c89b4e558d6a19d2729c5671ebd393625388889c2f0efc70b4e459a6e130a3c0c4a11c5d059e3c0912c81b72f6c011810f01b6059a71fcd3911d938ee4ae85389beb37d4717c1ff03e2008a715cd371c2916260a585889c47369c0ad4e1d8a9e35fa70cc5a30b4a33b2083c6ad0d6a1acc33a81a5020d385e2cf83c71ad938564868cbc9c27157c2c64e0d837a05420c0c80d0912060489882b31d2506062448180982716848fb4beb843221e4013cb7516062fac0138c129c1708bc1974e09823a19d2083c5a5045e041a703c11307020cba701c659238538060878ea49bff476c0ab48898da64872414c829035e06cc4444dfb832e05526fac39b0b8d2476333891c9bcb4a2c0624db98d6a36e26f1c6130b9e17241e38ea49bbb0f04773931a9b731ab46dc4dd980463a946e6c3bd0b8d372e2e783bd1d5537260cd81589b8308bc6dec19b065d36ee6e981569b730cd4547822e9b63461c1e08a9f0b8e16944864da98a2e0842162c5a30589369654791a29afb35f48ed409d8d9a0e1c04e4da38d0a43326cfcd7d23ed36461bb8d908af70e342bd4d9b86ee365e2a68d9183663bd2105c0210036082a524c49b09f51cbe3978a489b1316bc3274d8382a2369c2644d6f893a1ae26b6cd37247935ae95587fc9ad31b449014ced81e633b26b3cd61098a130c1dd890c9ac3127c69b890d0786132a2d4c5ab0b5135660d1853e8b531acc2d4890d09891df617e877c9aaf3bec0aa4d4f8912349e39d93089a4306f40ac4d1d9062347268fd0cf033a3aea68ec3cd1cbd342e91391e900c609d40cd804502a133de11486d1193904b6073812c99df044c19740b7816e05ca676c0e300451cc618092a682cf059c3984ce986ee33662a68ef49167057c4594c9f83f60b9264ec2f52405322e268911698db12948d94c67816e03da2abc37d02c615240af855687cf319c1f344cf8a36133a37bc49b0ded2fd628a8e5e8def145437b4bed81da3d524f9d2f7239924b65f6892d13e50d6613e8358973f3ca414845eb9cd217aa1acc4250932057c1ac8530874b27d45fa89f5173e272463689f118ce25c417886650cae198c49989fb13ca0db437988bf000627bc4f683a50932) (ReplayFast.packedGroup 6 0x17e1b48a1117c21024279836307120da41b5886d00ca16cc749805d078a0ef45e78cc70246037401181c3129232941918967061208dc62a805f15c2358c137888080bf00a402f432386d62f84652831509e60d8c1b4840910da019402e83c5018e2f3c66380dd0b42252427e8d55241e1c1c211842f064619844994ca589e62f841b18369081221b4032805d078a0ef41b58e93179e331c06e8023129216cc21e83891e7632944b3d15f19a240046b1826f12cd32960e1823718aa3d7c37e826f16ca01fc6524f5f89222dfa79dc4f308122f841b1836910da019402e83c506d6331c06e8949029a33461738270929334cc367432387122c4c1918948998f1684625c4ed1415019620484f306c60e241b4836b07ce18d40478bcf198e03740748e2718961a0c5728e9b00ca1932663c5270a1a338a5f0c40909e60d8c1c480ed16aa03cc0718635250634cc367867f154b2f3c55246cf9c4e313a204c4f306c60da41b592d708121b3c508838925ae0f9c5e785a717c2312e37e92df07c22b5a5f0c51d1f1612441738f5f16fd1b3e1b1838906d20dac07681c10a4a08fc979887b184e2f840948f8d264a10bc4a3440986c60c54279838906d20dac6258bcf14221b3c96b84e307ce169c35c84a5094602dc2048cc701d22e2c11382e704e21bf496f4cc7838214342768e690e0200fc7d88f3a8813169c36792d709c6149c493814d0236222c007886e87fb42ac2048cc707fa3312204c3f708123342279c369227613cc18d82f90d6a0d8c1b489351f9b3a4c3178a0a9e2f08d44248cdf80c609c2638c19f034e3c5a279c36909e644ea625c315189603cc0718ff889e70c542798c1b1d2618bc2d0805d0daa24aa60dc369126913ce24583630712306460d84f310da31c42d0805d008e0f2c1ce870698e30f9c31a83c919b521b61e983ed074e1c1a279cc1b18320d8c1b4836b01da03cc43685a100ba0efc260806707122e5c27981a7025621c4333884690db0704245838907ce18d40478cdf18563e444364c1b86d24b5c49a4c1986c62f3a5eec12517b92bb663889ca955709a414c49678646259c1c88aec86472f1c1918c188ee70e2c1c68aab183a0fec60d475f8ee61d7a7d9cc8d18a60a745b0431f863e2d2c492489d913a195c44a416982d212a4218853e98e326a449d8fc91425175e40090408bab175c2ea8c709e731adc79c4cdb9f66336c662840b19a13ece66b8fb319bd3ed67da8c8f14dd3f2e0fe805c9f8f16b41f0c3e112ad3ef62d692189f4b09b44454aff88de087a20ccaff08323e9457b460b943e3ef450e8549145909de305809304ed3f162808a229f7f10c41d64fbd943e231c516878d135d2b965728cdf0802335a571cae319aa100466e486f90de09e2647c65d0cc62852552c635011e2a92443c51d1f1615bc1f18ce09097212c4438a2291b3185c42588d8963b01e45b048d996c2283c4a7807911b1253611a8274927b11fc75848979992323c58e884b127a221e1d883b51419212e1d983b5140111f6696847c9093017492e8aa2908b212c34c48418cca209c443894d112d20fe424883f108a3bc44204fbb90b22284416878d11193e460d78f909f730d044e24fb796663e427dac65f0cba283214ccc9119520a645b44fb387ea333266dc3ff07f2331a54ec2e70c6a39ea09eccc915c2104c671412f87123e045e7812b825e2f840958ae0825f04bc09e8a9c96ff336c570840119a5094e3b9825316fe2a727b9cf7326493ebe1c481c11f5e3ec65708137184d3ebe1a0843e9f47211c32d889c98db31b45704f779eee04dc0948a9c9eef2f1c0958aac85ef0bdc90a83e11eed3cee79d882c9f3b18c493885a723ce19dc9064f9b8a22296c3318a069f2f497490c4f95871208fc2928219015302a47c64f91868222e27c7cae107f6334a0dbc28b24e2193c11a81b704e13e362b7887919c13e262f9864e9f0f0a2c173864f04f209c42f986829f07193c6a082709f03227432c88709ef310c49924a37946e288a7bbc6b512ae48527b6ca610a9a29027b5c8ad0045282e1458c4e92f310c499142819456271446e8a550502277a4abc42d0ca525363978ef49293271c4d789b320e226e249cc667141d24d649c86610cbe197449a4939927225243338a0a9273198c3328938908719843328a6e87c7455c1f18979107b1514523483b92ae19744a6481b9076206c41e88451086155c4244d1d8a2a2fd41cd8d1c8c43252c31089549ebf09e42fc82708e3749fc473423d847a1c6a641c9cd122d31b666d840d19912c165828fbf1f8a3d7a445cc6d11160fec2068cd098db331c56d840119892e2e2d387de95a32a1c38d83fb166a0004568817917151f7e3ef8c6d00452e5e7be870695bf10342008cac95a32e5c1fd8b98918711641e988c28203122c08041078b3e041a080c86913da2694080847d93fa279423e89f093e719dc8f389f324e126ee33b811a8e1f0fac582423d937608f4387488b95ba0fd456f486f8be609c2436c86f111611e443647f9a5ee08cc96245978ff22562128c87d1106153c450423f84a2165a0f5c1eb047e320c5698ad507ea2b42437c47708fe21ba639c05d24ba3922635cd2d142a28ac8e78a62989f1a0c3274c439c5a17c475a4abf9c4e193a126c24d1f462afc1208c4e849b31ac1268c4297a7)) (q (ReplayFast.packedGroup 6 0x17c11081290e2e3d141b483631f3a18c41b5824903fa0c4c73983e70012347c718825382563e02004cf450c6212ec725800904ee3864129919f112909267a28f9d05320c6c35182fb02421d7c7c0422180be0d8c0158bcf0712016c1b186311a960f9c5fa836906d60c5418c80f325e64a0c03380851a823a9c097812b005e12f41248698825f211c44a887107663eca02fc36306d200ac7ce805f03fa060a02fc05f02520dac1b1838906d200ac7ce8bcf0906070414c831b05f63a2c2a08f531f6e3e8a094c36900560d8c7ce8631062a0c6402380e3098230540338227004630fc1dd92f3025d017e02d802b0c620c5418c80e301e64a0c113805f187e1492092c125026204a45be4125972a04945e340af82fa20b202fc0f31c8900ae02f802b06d20f9c0fe8221125d017e015836907ce07f402e892e805700ac1b1851f03fa10042f4851f062607ec0fe83190056017c1b1836906d621b404f80ae85ef101417b8f8e815f0e2443d8635011e01be0378baa813f393c41d83c880df335c2798ccd1d3602141fb825f04d22da43fb8ce318ea32a4037809f0246051c2c082bf17c6339c05784d51fbd100633f84008bd3017c28f831900560da40f781fb03fa34dc65e87f7153910166628adb080a3322029ccc5199e314c5b08c0918de308c02987ec8a3f0da428f822114210c8e1e38ecc84430da41b183230b42088418d82f91f99088619185a100561c1c02383230b420884015805f06d20dac1b1839d079611442f48d630b2216340a6852309ca2f4a2f4c5a10bd21a0c32781d319a117a62d08a0a86470884015836906c60f242f4831b1f8e2b5a110c02b00be0c8c110863507820f1c1df9215063612fc35c86d511362e5a191c02b0bd20c6c07980ed06464a0c4a686831a66362228fc369142200ac1b18fcb0c6a023c2f4831b10da147a2f4c36906c61ad417c8a0a8a3f0e245e78ccd19ae3a6c1fb83dd19c500ae0158f3689e3067c7db44e7833e069c7fe4411a6ae104471685230a062dfa208d35716120a7a191c0ed0fd50a6618d8e8b205d016e24184c8805f04ac2c38f768057017c2b8836307120da41b585a70fc20f9c28f802f063207bc0fd831315262e2c716887b126a10f41f091a9079e021402d8123053200ac5b08ba1037a3944611429984be0434706402b86c60e2402f87e107ce147c017831303de07ec5c58369152638b41b5887b0b4e24d41f083cf00b6021431f85d1046e0c8c1368269239a00ac0de829907f224b214cc29909cd0c8e1b1838900be1f841f3851f005e0c4c0f781fb17160da45498e2d10f6169c18c893507c20f3c279805b235209dc19180bf1c190c8e2d385e91ae2193a17bc41107ee2b7202dc5230a06259c3fb8f8e805f1f8428f836300be169c1b4836b005e0c6c35b86b105f20bec5518aa505ee10bc525805b00c63e1a054d2310b19016e2d38bcf00b602a46a0864f064600f443743238b4e350432785f307ce0e247c38c8d199a1bf49b08b490c4102a6054803d19a102a65e785a70c7e17441c482371f0e31bc37e828b0fb5016e1f38bcf0b4e0e241d78f870dfa118402d8d4104ce193c78680a909e2140c18fcce307f2334a054c5870151016e5e7838900b502a659988d5076a231a02dc5a70516193c173805b0a46140c090831e80b70b9c139856300b613ec0cc80a8805f1f8428f836300be0f9c2d3838906d20dac5e78aa5087a0f8456b832301ba03a4011822705ce09c437e8d63029a117c94a82d71c5a24b41fb8c5316c231bc0178ca0925b30941c88ca28647169c3f5892d1a820c8a552c7e118351f6e7d987db1919259e291850319911f860fe92d88a3f017c2d3836307120da41f3851f1e8a120c264896703de0c4c43d8a9325a638b43f092b308a22b643278009154a210c3104aa58b4e18fc2e882370c9e17a45728aab09cd2a4e2d3924c92cf147c24184c900be3d141b185a706d20c6c35882f905f62a8c92e8e2d007a046c437c2e710dd147e1b1805f099e0da418a831901e6147c11384cf125925264de8341112924b617388a78fd609c228fc5a71a6e0924204c28b0c9d092600485e92505017e1b4805f03fa09244a342e993ae09f44a542498812017c18981fb03fa0da41b1851f04920ba4727883b879e1ab41f042e9925a21ec4368389092213ca124c36306d2017c0f784090a3e07ec0fe831906d637dc8d4887b1a6e13141c48635011e2eac174851704921cbe2178e70849315bc1248ce685d3070417481311855147e18981fb03fa07bc1b1838906d22e2c2d39219085e15bc28f8f8b0a3a21ec1248ce08a3f15bc716836303fa0f9c0fd81ef06320e241b4897f08a221ec1248ae319ba335413683ff19cd0926124865d0cc21cbc41d44098812017a279cfa519b510261b481fd1269017e02f8f3688030e24552405f86d60da4279805f06360bdc20083630d6a0be47c344018dfa00f496f432385ce21bc32740a99666235432e8665114d01965d18ba508022a4a02fc3630712102402f8be100ca19fc7c5851d0d522f3c672406597c2017c279836307120da41b5806501ba03a471380a90dfa358c0a692df07c2008c56b911b04de070e7c58880815313cc204836306d60da402f8be100ca03a406e894919a101960e092f30a3e3f9c38880650fd60862032c3890151) (q (ReplayFast.packedGroup 6 0x1bf40158319179e03a418a805b087a0e2406c809f1eb602dc0298881207619949094053824a0ff4131869500a6048418f412587fa099c13786911102014c090d15f07ee233a057c36906c600ac7ce8b910305017e18c802b015e017c319911b1299017e057836306d200ac0078319179e002407480dd062a0e241f3818301b2027c17b805f0a3902be1b1802b001e0c645e7800901d2037418a805b071218c413a82271ed6322c443405b86d200ac02d81290771016e1b5800f001200ac1b1838906d20c64074808d015e0f241f3805b029a048443d8a0901b212341fe412187ce0f241c48f9d051e2f3c42588971f66484a057c6332521016e02d8369001e0d8c1c483c907ce21ec05782f7141203661e983ed018b00847de40af86c60da4007887b07ce0f2400480e901ba0c6418a802b07121474504805f9c4e249c017888b1d361a4434b8f8280b700ac1b183691f3a2e44504400f8012133c00480ed001e016c015805f06c60dac745831b04da354c34f845103de0da437e83c31bee10f479f84af02460e245e78483235213140568e71029e15bc1f18ba9185203645b3405f801203b40078df709063a2c262831b2352017c0a28065832e031202fc10d02a100b60b680c4801f00ac00480ed02523cfc1b48363001e38f49598a091f3a1b5463d86b506263e5c01e81b6801f03b402d4009801200ac0078129024200b41b4836b00be122403286fd007a4c1a032c02b001e04a4090805f09120d8c1b4800907ce21ec016838900ca1d3c22e839d079e00640fd831b0d6a06dc20840659d76434c2b1852280bf0d8c1b480090056003c094887b024200b41c4836b0382149c286805f174e309c098882d02fa05dc5b28c0b00860af404f4009805a00ac007812902420f0c6fb800906d20dac0328f4509121b5424192150d720c6c0e885b1108a191c3514065805a1c5c1b183690056003c09483e7005a21ec1b581c102420e2424184c509fa14940958125015e13ac7408065026604c4556412b912a3eec2a1812f1d66467a094c1fd1efe1ad418d4121805a0024090871702520f248b281fd129904a6016802b001204ac09087171c7a25349598313090a003c0948f450da904ae0fe928d012104a601681210e2e38f4959800f18320dac0e08369005a3d4c00483630712253405781fb25a63e8c7139218824300b4007800900560d8c1c4836906d618cc71e92b3079221ec24181291e8a1b5463d87171e8a04843af84c51ea61ad40958583032e3ff47c0813b9efa2a8a095c6b50ebe20b459981a30a8216349ab828b24ed04a6007802d005618cc1b1836910f60dac7a98389038202bc015800f005a18cc1e48483098a149427e836306d200249598e3d06d63e8c7dd854302520c6c0fd8e271f2d04a635886b515463e5c1e98c71149102be2788124805b00ac755802c805f00bc56d8407198900be20983f915b900b61b1836b06d200ac004800f005e04a41f3802d015e122423086fd118502be1f3887b071204ec37e812b11b2212c5d080af112a06645ee412b90f60e240958ccc805b0d8c1b48009005e21ec1b5802b001e04a41c4830902761bf4136826f1d4e04ac5d080af16c2314c650819703320a8c6048bdd005904ee1f3887b071204ec244930907a6222a09dc87b071204ac5d08adb011604cc0578b61105a05ec0cb8c088257212c1f340af96c22e846118131015d04a61f383890382149c5e7850d174e33246138131104e20b41da817702fa21cc42e8e8d10ad00be02d800f86d600bc01580090632011c04880670056002418c802f008e02440078315098204a468f8e3c8253038c02386f70daa375401140918c66446c890400f805e0dac007806780c22b5a007c02f008e019c01784c107ce0c6400483690122253413c8c15004234cc0eb83ed082a003c0954091805e13041b183e706d60704004838906d221ec0488e3525e608fc7ca8b7f1ee61144992409186d60d8c1b48009005e0f9c18c802b012238f409486910d2e09c469981d70257193c0c1412987ce21ec25f84c10252351c1c4812b112a13e40d1812f1d7e2272094c38910f607040cf81a701fa351c5bf8129112a04be332881a825304ec6f740918982038c0238ced24ba0eec7de8fa31f363eba017c7eb06c60c64015911d06d600bc276806100120e241b4887b063244741f3894d07da222c34b9338805f038c0488bf50242002436a836306d600ac18c911d07ce03cc1c4836902522f3c033802f031e094a017cbf507e212f44458b9f09120214017812e825303cc033800901222fd436a836300560c6488e83e701e6038c18a838906d221ec09484c305ee127c1f64129897a2cba048c02b063204a41b581c101e6447418a800906c64a0c033894d03ae0e2411083e7179e04f42928091099a249c7bb8e9b1132185c88a4129805604a418c911d04930da40c141298fd600ac1b18bcf04420c6488e83e701e6038c18a800907120da47138128844313f472f823e825304a455f864d1a820f4c1388697111504a6348888b18da249c1f8400980560d8c1c4836906d63e745e7800900be04a41248717044109260fe81fb07920f3c1ce86a284433e7496b83e707921044351412986c60da40158f9d0c62352c0c1405f979e0e2429381c10a1a3e8c7c88c2680130d8c0158bcf0712) (ReplayFast.packedGroup 6 0x15740bb426384be098c5a5483b8d9a0ccc0d386ee8203040436cc3692275040608082f506d22f341b484f5025d18ae7e581d79cda0e74724417790763bfa080c177068204040eb863510ad075e0fe8fcb24920c6a080c369077205dc1b481fd1d2a0fc47e584bd0636130497981b50382206c11f848b020234b46838c3914ca0f6c414417786d221bc0bb84ed00c210044138c1a82ef21bc07180f303ae21bc18c886f01c603cc71383690c5619e496081770c9918ae43780c706d218ac439931f01c603cc71386350db22534941808f04c634cc04b46d980421b64699928290e721bc1b480c703fa3a5425e84f50c5521be1b4831b03fa0ee242fc61714bd16e659a8b930001014e4d78a1d1436289c51189cf00a646dc179876d0b7121761f88b0490af148c04783a50792140c4258cfa825f04bc49248458a462c92421c005027a05dc35692c09077160c8334827a3a23f2a40dcfb9113d1fb60d081a30de102be7e580af0fd74594145462b9252211c49288a90c56250a140c8a305011b6621986528ca3193c36c86508fc3068c37744f58cce198450a44d18046134405a84f482cb15ac0b243a781ba0b2c11283a68fb736cc8a14611a50a008a129c04723b60f8411282e704a512f60fe8ec11f96011c1b184bd01da03748b28610897b0bd40fe8ec11f96168449586cd1d2a0dac92484bd172d1d7e74a857d19261242027c6e30dca013c2c647578646453a3a2cdd51fb5191e35b86b115460e7474c84328c43011c2d091651ae61344424413b8d960c6c35b8b0b027518461458c728c171b4c17a8023044a36722f4c0dd074d16260428ea68a3f043c70d819702a2097c6f243a78da60bd464f8ecb022e06a44ba84d100460e9c27d44659ec642dc232433592ba101208fc33504c2097440681fb05ea07bc08f897489e7046420b8de4866b07ec0f782f50da625d419a85ad023a46a2278c3e1021e1cc494592a089cb203428e811302ad104617a8ecb022e104406e84a7268d120e4ae8fbe81271b4c17a836b06c63b042768c9d0516120c04984ed0da61394323897517a600fc23044838c9e120c244811f81b2149c08f8faa89d715bc5f544e588ba116401f8e4e89ab03cc0718e271ec9024e3f58092897b3b04257c49d12f233b4112840509ce0cba256c6930c9d120e34e82650d3111be2029286889306a419744139b66027c23043e19c4e0f840114411993e0bd416582251c4e25d2049c691012609e2204c1a919dd101e2c4858c8533389c14c86af264610c4011822519de10160d081a90a75100e01184310b95094676086cd0cf20d8c17a8c9f01da037455f82511a824bfc01091a3068212b20edc1db1cad100609e86ad17950ff633c8a8887f300241fbc67915b24b0435683d397060e521d9c3df17ae19e4246884486a32b6496043418ad62f6218fcdfd21c10af631a8278854702ec444429992c209de112920284df389c12886b90042356a129c335200209c2128ce2700463dd490c422786a247da110cec101da03cc1f08ced044a18d4941421d87763dd409341d78d9a074671386b92406089469b41b78b4e18420dacb250ea606be357819725e906ae6a0932c825711240958d3482ef0a2c0108432829f065c24781ba823738b408d413f8cf21b2c54b8b8c827b19e45c641338aba2fa45a990f2825f0d04423412b84f605742f74125835e06d44684121a17229b2088d0b9259d04365578c2d081a2c5206bc9fb13ca10944f740af8b420774639406f885e1c1a029ca29127e273c7e489ae809f161c0d54033914220b442f888304a2057c900402b9086035a007cc6b109633d2004c00900560854015800900a6003c1b1838906d20dac1f3887b015e048437e806300b60f24019810d06c600ac004805307ce0dac1b4800f02421bf4031805b00660f2443d8389015e04441f88cdb0daa1a1c11b81250632354c12f8d71009e01bc4258cc508063322027c3c919b61bf40a392c9009e23644258a0d11aa2c744a5412580c604941398d33046a007417c8da10b960c6c299814d10690496031836906c61a54092405b89121184970857c80670484137826704da0da41b586fd02220d8c0158009001e014c43d83e70d0e0e2411b83c91096016c5b08c5318de32845d081c5057e0a8c01987570e890496092831b0d6a0be42044125862a03740a68d630b16389c4cf864c8243003c015800900a602bc08886d506c60e241f3836910f60484244818306d20d8c06c888b024a017c0fd8313013d049618a84e282430da41dc411180120b5c029410d9096003446c8ccc815f0d8c1b4802b00cb3e740c1405b829a358c75d858b10960f240d18b6119923c7c4648501118d00be0178e9a809f335c6488b691952013c57f8ce680a700ac1b480530252060c1b1836b06d200ac0078053025221ec1f3805b00120e2411b8f9d01b2017c0f781fb0626027c042845f1eb610b4011806504da354c12f869b0fb2191c08680af02aa0674929831f199102be1f3838909fa14740a784a72472139430580af11aa275c4de8a71149e155c52d40af876a33346508ccb191a33146118c6f0c2e029c237821c80cb0bdc28e8111094e0194904405f86361ad417c82fb07c2008c03181b680a70024015821506d2060c007836307ce02bc004805f029a358c09f836906d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda47bf8eab0c664a746d180851f16147410a86b3063a08dc07b8c670e2e070405a846f09d50406071811906d20cda071c0e30632038c019800f0232016c004836905ea3a5408080dd01d20a641f08021082611d42448ad71f1614742b783e319f204bc2dd8c62820300cc08c8e9500b6038c0638369001e1c4408081c10a423e2c2b783e3187606c41c681251066210441f41018a46019c0c740e38066003c08c805b00120da476081ef03f603641f080e309e20974130825f09c9038e2918d1f0e5e070429185030ade0f8c5df8d0d187620a4532813107b621a2019c05b0066040407980e3001e0024369836905ea087412841018066016c00486d305ea3b0419a8ab303de089c63d40338066003c09d82488067016c00483690232003c17a834101c603cc07683b307c2389c0e881ef044a077435d928304f600cc4538db30d2e1184260885302010d0602d80091d8207bc0fd8d37001e0da417a83410a3e0f821a0c05b00123b040f781fb1a6e1314007836902320bd41f08525057a13ca17dd27513fd0af612e8261101904661b481191421094e0238cfc844317a4004413b83fa2d5208cc05b00120bd41b4822108221b4c08c8253068204ec35982bd03f60bea15ec05b00120da4007822102321b4c2088253068204ec35984bd05ea0bec01c82e705790bee36980f7016a0ccc0d4886d23b9094e17a84d48233002436982f51d8207bc0fd89750d660464713422186d200ac02d82fb0442003c00482f506d207f47e585a107e2312c12986af07f215d47c5851d018e15bc1f18d0d0db2133e3e389fc87f304ec173870704e211440a688528443003c004836901c603cc71383e103de2d5411042fb80b60024760836903fa00aa08cc1192691016e1b4805b01230bd41c3883a80bf1b34737405b85f6016c1fe805f0121016e04882fb001e016c1ef805e866f04a40c1405b81220bec02d805f842a060a02dc05f00b63e2c048833701d2003c17d8bcd042a158420984750cca24a4454894112862ae44a2433785f604a41fc8182825f275c46a8a4f14762ae452d405f8122003c59e82fb01da060c00783f700bd016e048800f05f612242678215025e157474c81bb080e0c6c0fd833700b504be244812f0aca101a097c3f9025e4c245e28ea6825f08542678489025e0e7422e86fd0e9e02a2097c43b0e75024617d8091129219940974091801e07f494e809085f70da417d4561949e28ec3af854514b50bee31586110ac20bea1d0c97500460f8485b83a1024d15861c38eca85f71844585862b0c220bec01580dd01d2031c3dc8561062a07f475285cd212e0ebc24986d91456256c31446d98cc224a445489332426250c40d894485f70bec01546118c561b640078745115a1fac01580ed01ba327c36682f5001e07f475285cd04a60a3c30847458db21b3431587eb01ba03b401582f503fa1d142d08a108e8b1d142e647eb8db20bd4768802a8c5323744ef88a3138a18a452a475f8fd628da36cc02b0c56003c0fe8b3d0db21d7c508484981ba03a40da855d02963a942c685cd08a2209e9918e9d0a791d7e099842f0a3a1d7a40dc15f08fe3baa36cc62b001e2cf436c4757a21a12da36ccf371f960ebc3ab866111ba290c4ef88a31456271452a86d913f91d5e4928929115224cc49f894112860dcc36ccd7702be2ee217dc00f1da23c2c17cc2f905f60ef41e280228c5700ac30586cd001e12f450846219b4208d225ec1fd16aa3f2c2d083bd078a39a425e831a8c17206c330812e897b1ad490a83c50b9912be057828e87a7148c68f400f86d60d8c00743b78d5e10121d9c4af00110cd600482f51ec6128c76081ef03fa0cd485b9322866b002476081fb03de1b4c17a8b29023a0cd4764439f9436289c1ed89e68683327400442518c160022080c3e30ade0704080417d8cc6285a007c00f0db105de42583b6820308fc0928c3a801f003c0048369020104fe82c8a7082770894505400f86d2003c09d813f227504ee49b800f02ee24d436581fd0b423f2c310813a82ef003c49a85a10eae3f2a080c4bd0771003e1b4800e80a7212c4378053221a12dc3ca87550cc62bb2007d13b06d2003a057c67907a5003e080817d0c5602bc04e800f07660942007c4bd01da003a057c62b068218ac080817d01ba03b4074814f001e07f42d08fcb104e45941cf823510921ac4057414f8aba2f440a7853b0d5e05da315c10102fa03b431583b88fd7275c1b989bc84ff023c31a8b6f04fe30440bc8c310296052442e462b9f961fac31542e985d229b2437ca0d14da275c46a89bd149e252c1ac8a3a82fb1b641b4817d1d8221cc1d9817d020202741b484bd10de003a439c36902fa1b3409e8c2f020212f44378c9f011a0f241d28635011e212c13f8baf182205ec5b7486f993e1b3417a886f10e635ba437c2f510dd215e241802282fb05f443d885707f2003a440ca3f144e13fc52f400f87920e947c5851d0916003a0bec10110ae0fe443d836902fa0e921fcc369179a0fe418d417d90960f2431a808f01162ebc5b7827f02fa06f4618427f84fe235243dc85706d204040fe85a11d2a3f2c76891651ae61adc35882e71e2d215e1b48857077121be1b4831b03de07ec437828b170221ce35985ad1e9521be35786ad09924acc92e924c90af3f2c1918ed082ef) (ReplayFast.packedGroup 6 0x1adc1f484fa86833d14418849b0a2a0a5c44480f48647351c3bc42f99b72172216ec1170a320b1216dc26702ad0b4e33c92c485470ebc6954011885e2a0c09a82850046257429f8eb30182004214cc5650b1a438c42940158fba0052140c2851cd90716201925d12ba2d7a03fc1c500fd09fe25d851522a909be115800e84af122420342538d22351475a425185160b4a124c33f138d08e671689ba84630df40af8256844f0b7416d422184aa0e445544215960a1a4411141fda1a62f7a0fdc3b11afd07261178b791b4106d67528960812313b4117400d812200320d8c6390d35063e6db8ddf0391062628b8ec6829f20e44858507122104ee452890300f2239a098cc41158a08e4569400d86c60032094ca0d149e1094536412581ba03a4011411b867e2692044c041011102a619f89c0801b0dac006409fa1724b42006c00d00120da4054400d813e0ff40064119a5ee4cba04fc3690012224c004835080cf108c724400d86d2003485a8a11001a1b2403384af24e1019e006867d0d92046403380090c79019e08d8eb4801b0da40064033806626c436189c080671b143638a3e801b00340198182801b00cc0068bcd0055013e0af890e806700340198313009d014e7698f22809f1ad417c85cc806700341898033001a1ad435b8009009e014c2e6809f22824c8a029c6b506461732027c009179a033a019c03306260032019c00d22761ad4323805c801b0024027803300a6019c1ef800c80cf00cc1dc4053805600ce029804f001200cc05483df053100ce00481ab00ce00cc15140678b42019a058c2310ff22a3a033c42f026a486431d907880c3063c47286671201013e027800900c2014c03381b0813f04c4113406780c20024033809f01530a8c110865b188d027e004867903b604ec02e8451237d019e02980610152002442182270632085405840618056014c054860b01d203740d58f371f8e09bc6a180090c763b7a029c0a9001203b48f2404f83f602a4004804f0aba06d4033805300c2101c0a0814d09120f9c30c863907e20f244258b0717ce269c67840538012014a033c0a9009e06d40fd800900ce027c30e863705d615740a0814d07ce053c45683f115ae25cc58387c50312095416d409f80ce07ec004863703fa02a2033c009009e014e5f691e4809f02a418c804f0152049407681fb018e00241f3863900a6122486686a3080e19e4371918e80a7210c029404f83f6251c054812501d20214054812501d20374076800903f624d41378fc707de027c1f3863705d602dc0348b050282052c0278abf25ee2fec4898907076a09fa030c06100ce18e409441fd80c2019c094cdcf025107ee054812503f60c6442481fd049212246d98e7e84933cdc0fec0a903f60c640048e930c76122433c91be83f744ec05481fb17ae076c7be831900b907ee05483190012033a0d8c253036102a6004831b015200ac1fb800d8546003419f81d18cca24920d8c2a3026302c44b9825103a102a6054831b024a00240fa8205036207ec28e8f8b1b76067c0fe895d0a7609240ce8130849300dc712815a83fb3e2c004835912e602c40e8c1d1067e26844dc88b3136507ee0d8831b03ea00240928b3d24e6432c1f781fb24be0a0412481fc83f716845e541b181520c6c092800903562cf419a81fb036200ce019833f066f198449241fb86a207ea128c1d1067e13fc4dc40a98636049400480a9041600ac19b848904a23a240d781ba84a312241288bc90876146c6934337863602a4015800904160cdc2ae8bd7086a209a19bc0a9005609440c140a9863604940048205066e0d0424486a301520e842ae845b25b606ea1d0c13b087502a6244839d1d4e00dc71280a88683002454d83410aba116c227853b0a72067c77081971aa205421a0c34122750d66004813b122e245448588ef11ce23d448385990d860bcc7e4910d1c710a0614088a4844f089c473434183ea100219bc31b06820cda1a8c66103f90d0600482eb204618ec6e98aca866f002419ac1ef1231076e33c81da853319e414c92c48547245c32d88e685332b6489c828a8503245c47388f5120623fc7a3827d00f22d42129c63905c64b0a128c0090cf2210c31c90cc8493196c1104227921e245c452890b11de23d41ac890284430cfc4e1421d921e241c4528f0111e9085689c925b046207f40e88215067e26944d489b11366270c1d885011cf108564ed89a113a6272c4ee8217084a01e40458b4e83fb311c47341fb94aa0a048a68a6283df198447341d1935e0cfc48341b1885e3d720d5c4f51276197c4aa418f8cc2197c47041438d3a21d478a846100922afa09dc5a106a104c659c80b0825f07d410281428253148c281870f07cd049600491e4801f044c8704009801233dc0074009801e00241b490b5172200aa08fc565164d04660d58854820304341c880e395aa2b7c579409388fe3c9a007c363001d016e4ca86572079003e1b5800e8067255432d8a78801f003c02d800906d20bd408c803301c6024c080811f03de07ec6cf83a0823f002436982f5001e3b0464e822508ca0884455806104a504060048369001e07f47bf929d17fe04a42d183a701ee149c151409380b6002407186d3006604641b4800f082212f408f809281c7040418c80e306d2060c02d80090202038c019800f0232)) (q (ReplayFast.packedGroup 6 0xe1c017410185c209e41c383f11ef61a44080412d882610840258147064e0eec79580df01d604b4202836507e51016170849d00123dac0f6822504e2219c20244218826012c0a383270efe0eee795872b04e6127c3bc4327882604b4647804b028e044406f80eb04e6127c1dd86cd072a2cbc193875887773cac06383651ef20f8c3318a071182285c50289cb0366170a158c47d14c628c44fe427381be03ac486809b17b610820a3c04b082608a41f4814704e60b8431892650b5109ce0258147082616cc0c4c05b0776136421684fb0562117a0a3c413009603ac06f8ff907d208a43688c8f05c218c4424928f0c1a499445a404b8826012c0a38df7107e1d641128828828f104c0a3804b05c21fd408841478096104c2d98c8f1bee016c41f808397b61cec414404b8826213c6fb804b028e3b5c26491430942020c43d8022828f104c1b284cf0096213c2098273031204b40a383f38cae298453d89fb11b6290452983f313b9051e6fb83c317b6104c170812d0b663b6427e8147108616c46b786bb0cae21d45308a7b11b636444ee414787861e440a3826d0eb5051e24e8271028e1016202832e8097213c6fb8413099e09cc0c482e100960f0c5ed85770ade0f8c39d80231a6e1db416388ab065a065c61043f38366141424c815f07e5213e20984cf04e606241b2800b0cc6280c5038a1713ca272c80785051b3509ce17086d1045218c43988273013637dc92044cf899e1dfe2d9805a899f104c64784cf00951cee0f68420809737dc26486b70942026c025842112fd133e2098c8f0b6637dc79f84d90c6a023c1f783c317b61cec2b783e31a261974267473b893a01bc356887289b31b4411487310136012c4248f1c882704b42098893097f1b34004836f07060e543bf43bb81d60eec25f8bdb11fa21b2209c5b30306136407582df025a225c79588a307c61cac4278413121a34dc3bc441385fa00242d984130e76108c33288a9128a24cc4a08943036614148ca44d98b66060c16f88971e56228c1f1884f115a22cc2498d37044a311420b837101fe19944a28959126613644a048b385be213c45682fd1bee04b444b8f2b11460f8c26484c509fa22cc3568e27021e0ccc1b88665115225144ac81b310663bd2459c0090b6622cc97682251c0d22ce17e84131262008a456c3250d5e0ca2427c12d109d22ae087928b058d229e0d48ffc9147127416f85b3113b15d40c144d98a0a136244dc2fb14ed225e2d986d10452224c3188f9f0305224e2d9802a909f00241b743e98d42213c1f4890c91131b3452c813c910f280c1ed8a0e8313126c28b832303111d164cd8987130217644b4412d86da16cc09686cd233e02bc015412d81ce16cc1dc8df71b1619944a08009233e00ac48f894512b224cc096854d07de253c2ca83db0e8a15bc4a18bb3061a0f6242fc85f13e1220e4ea92b7130d21ee1128113082d21ce43986b890eb3db453d48738b5e1db2437ce671d8121b611490e090bb011410743518da63fe411583508db3146468f46a78f921e5c25984b90d4e3ea2350c2ff0d4116ae0898dba86ff19a43a0416982d21b6211cc23923cd04b60738df70da208a4318837f251e1cc42d5812c90ab18c47cf4849822634fa00ac24f002916a627986d10b51210e11281ed04e5055e6d38156906320c46da822b116d16a62d491370456359a420ce11182120fe0fb804a8fe306a43f8483b9d5a145c0d4819d23d2097c97848298602008a02fc2ff00bd00be3b9802e8097018c02543018602017a413cf2100bd206e1d491e68ff3198c757444b8a32045c69f844a8feb12345c447eb84521d623f3c1131b920cba3efc1131c191f760de87c78812434a3e2c51b09e61f140cd8113045243840ac806317b51f161148deb188a0bfc70a47478912146c3a390ce8f230894133849d115a3dac486810f0f21012e04180eb0786012a3c8c2c7032e05423bcc3bb085a3d9a3b6cd370ebe0c0408780df1a760b1a3afcd3700462cbc1dd842d07e23ce23adc1ed013624340878dbd02a10abe27d83bb085a0abc22f4759870e33ba3a7c51b1a6e0ab465e84c301be3df42e544b18f2e1d6c3e485bd20ea0c3425887e484ef0bfc13b44af8d5e1acc2574745885e12748ef473b841e073471b416982d23f1a257c4af25811cbe0af8f3c8bbb335c2ee8c748d8f04ac541876d0cd21b1a394c595255d1c46244909321991c3e244867720be49c2383c489085e35e422e8043056217bc0b685ca8db310bc39446a3885e1a8a305c3030c150fe635983f88d8f201483f46a1844a468a323c00306dd18ae33c8dc68c53347442746118d9a19f411481b6822316cc088460b8b5e1a822f4c01f1c99059e6c581668b5b00244664561801249ea28fc7590fcd141e26689e889f716b44ab44f3893e2c8a278c045162113b62d0896289d71b2c72944e58d7e1e4226ac49d1dca1fd470b4359a1620b9c1ac44c7a4ba38ea25ec3db16e111be366877e88cb3b9476b890d0a4911860b88ee88767145c1d9444f8936145c26343419e560d02209c2250d4110468c18f70880f1ab470083f68803045c28c815687f3064c3264131988204c455e43f78d6639521f3c49b077e22241e383bf1e490ece24d884f07da0e9e1df84c28743476c403437d82b64d3c0a843598c5e2d021a8c7df0046) (ReplayFast.packedGroup 6 0xf0c8a286170cc607dc3838ab480cb002401784a104ee0404017849f013a00242258009210e0d141e18891031a44bc2a7849900ca45143318ab509120dfc12c885302be13f4297895123e90dfe004836d0cca104a0c6c009093a01943318ab5091210bc383818d06dd09de004802f0cca0d942094101801200bc22582770202002401783fd00c909de08086cd001200bc13b849f07863f9c1a2804b228a0ed41bf4101805e127c13b84b100120f0c025880f068a3f9c080914484ef00bc13b84b1801212863328003082509de004802f093e1284366827710b603be1a283c3228a0f6c292823f101e03bc27981c104b20fbc7d044a1801200bc24f9087101e0d142a683c3228a08fc292866307b62ad427983ef0cae343421085770add0d164c0834510f90f0e44c8345132503be27991f3078603bc265449f805e00240be842d0897195c210d085132d104e4238345123d05f6004802f00cb19743f1404ba37a21da017c04b013a01941b2817d00ca0bf4017800904ce0e0475c4267882607dc33289330c2e253a0fbc2610cca24cc4a0894f076a125480790550b2a099a0bec06506ca225a043c66312ed0196025809d00ca07dc170804b010e00bc210817d0c26203434d866900062ff430b844a82fb0194001802f0096019404381f7084200242d9817d12e227244ff89f713da27ac1bb82f10b2a198c24a89e50fca1c443fe8f4882fb00bc0258065010e07dc21080090b6605f438886690fba084e10983b50cae112c2ca849f0d4a17843e887c90f2e16f482a830b1301127e23e8a47148220cc38392431d0911f62808326889728fc53b89db06ee403c7a8905482fb0ed40be86631066280c50789771396125428085952415108600485b3145a289c4be89cf06ee1af42ca82f10cc6280424487110cd23c643fe86570fca28a43838a51248507de0fb809d009507de5ce8065010e07dc0048003076a108424a900f1aee19743ca899913be1ca453a44218cba290a0fbc02f137d021e032804b005e00242d986d104521cc42109343022207dc1e48177022606f419781a106da021c07d85b9001510863f584211739112632e8998884316cc02d802f009626fc1da822908961b440db86690cba277c5218a7d06ee35dc35f8f5080cb012c04e800900ca0986332891e80cb00bc025889300ca104c2d98261083b1b641dc4169891205a2130cbf704c219944a04261892a403c3329055129e24a4394879480cb16cc032411184521f72080c3b504c102966b588ec8097029454080a50006012c0528405020204441da8bf682232fdc224849f0c2e165408b86d3001216cc28586650306247c4ac86a70d7a1ff420e82fd1d720dc42a986df0222250a20ec92901b20bc41bb8f4f16321b7a202c1170da608a43188d0a820300bc05280030825029601780090b663e2c0528101076a0e944b889f113da27fc35f85b70b7616d42024101805e012c250802f08fa104a052c02f00963e2c28e85b308420b8425884cf014a0e94366810106fe195c0578a4086ff0f6c3618d751afe1e6c2a187d506fe1baa080c6cd0cae02bc53940a5805e012c21084b10b6614747c582e1099e00241e685950202261c4f8885f1472299c3538495201e0f6c3c287a30fa2107c20e84db0e821794052867316b10406025802f084212c47c5810113da27fc6ba87950f2e34e43df8278820300bc0258421096216cc28e8f8b05c2133c1e685950012185c32b866304c2280c4c08a4714821a9c41987bf06da232495891330f361e742a191570f9a3acc249810084c3185c2ca8495201e35d416f879b0f3a09844cd43cd9f16297c4fb8a3f14ee23e46ba88030f2e1efc1e644cf824608dc2e886d1045218c45c2873100c63fe43068dd7022631f46588be5065e0afc72381a1181d12c623e84a1945a1b3432b80af145111f650f8a1b1f16153435f836d118e06cc77a836524551086017804b1f1616cc210847d0d9a3c6c1d284490c2e00242d986650306247c4a086790d4e0f6c36186eb0f46150c95a447da33e10b423e849f8cca251223ec44917ee19944a082df12b11126332894e885b1b441148854884300bc209c665127d101625883f38f7e1ff413c43cd947e220413c8a7681030394040404b809600bc32e91c914550c9e24a86c31e9d0b7e28586bd07b615346bf42798a9a15ec6f342678f361e74130c7cd0201051e2178aa2820316f418587e88097197401785b3009618d4047802b00060402088c5431ec1040653a8a6313fa28ac285851d148633ec1ed8e351a1d012e531802f145616cc015805b000608a436889fd148618440db8d7714fa19a471f8794805f00bc0808747005e040404e851b0b6618a416f836505c2012c1148835028e150c133869b0cd205f441986e10ffe198c3e589e5141e221c3a0404b85c216cc088812d197a128402541118a3616cc7b982e104e207b40fb874f022105264f286671265051e0898d20825b2c0428d80090292219c224858a820300bc4498c8f013a20fc28d84f317b6359c39d86a1044a07b42d9836d00121f1433f86a9011e18d41f78d171a5209d443d8cbd10ce195c5f784d31481026e0a4848f0b21012e28d8cbd0996127c04d8cdf079900be02584130b66051c1938f2b08420b8409683a50eb208946b3814d0982052c080826107e2))) (q (q (ReplayFast.packedGroup 6 0x13f4288850d01aa199c4384101805e422c319911b017a421c89785490826199c32d8ab50842040494e8dcd085a149c44780f9004617a42b78bbe85a336a416841018b4203541e08ebd0a4a45840ff8c1302010d5e77284d507cd0d4e0228ee282ff05fc11b866124090b661f882e719710b462d083c11e2245840ff8d3712fe1de4486417f82fe19844a241ef8c5e0d6411481ff1b6905fe0bf81ee853b18bc2cf8dcd251d0a6e215812684771954514417f85361b3411d829d08fe08ec343866103562844209894f02fe186c168894118262fc43508fc7004638bc1e2805c85a30f6c168866906ae150c2a28943085e3acc75084ab127e17d42548e2f0ec90b462d08eb51506108c89e8942853708ec14d82a58da20a76317859f06b208a46fa860c853708ec23f86870cc206ac5088959129e05fc2d0822700de15244a1423b8d0e00aa0bfc4fd24260356279817f0f024c6a01bcc4d049e08ec5698c69006e3ccc5ad829d190d032617886c3092a0a9416882d907160a6c1a987690eba1e943e9868b1f4e166c2ce80c901aa152c37c44838cd210262d08a8287a3142c109432d865a35fa109c54d04250ede2a68226865b1e94172c3af0f5e1f043db42798f7638d42e342399b9a3a4c2ba84ab1c5d089e2bc8ef320dd084e47c8fa70417200c3d287c104f1078e00b801f023a129c3f88bb683bb0bf40e5c5c70b9201244ba41b18b4e35047c44135841e4bb488840b785e211f203dc3bd078a2f6a027c3c709760efc91d402f8396132c16b81e306d200bc0f1919f0da2224c1b18238805f078c1b485b30306078c02784cb039600bc03d83631b5e16cc6b880b70082012475383b8816f16cc1ea820b1c4e172c0de80b7026a0ee205bc7c7086501ee01781e3001a013c6d785b307aa18dc17584cf159600ec7ff86ce809f078c006802f0b660da4027821305c61a140d8404f8996078c760836905ca30d41b1836b039600bc2d9807b065a077402783b719dd013e05b828b0042013c113931f07a206f431c861902ee2dbc6188c1105c62fec4b542278812095a027c61d0c6e089c1758bfb180e229402788f483bb16cc01781e30396132c03d832d05ca3b0406e8e2706d230d41b1836b05ea194c0ee92a324ba008c1f08483016e102409181bd0b1618e430c817705c605045fd8c9518fe21045f3432d83c6132c1728ec101ba0da461a836b0396003401785b31e660cb41178abf00421a0c0de86390c322b5c2588177268912c66d98ea680f73b0406e836905ca30d41b582f5001a2cbc65b8e27024615c4799822f157e194c0108b790d0610bc29b83d1037a12c498f81770c7216ec1718c1116de30c404b807a8427187410944d3869221da109c637044e0bac10944cb83c60da426541cb83c60da40e5435194f628a4520849f14c10cae1a48870839716cc19581cb06a2078c309836309a6060a225c44b11cd0d4601781cb0b6618620e5c1e3005e16cc2658351041616c476582cb0396097c09282668b63078c195836b001a16cc1b185b10da216d22d8c665115225144ac894112520ddc0d988330a9a3bd4282893286a3078c265836b001a00bc2d983631d8230d417280dd0b62045c76582cb05c635040d48db306a23d842dc8639012d16e6454894512b224fc49485d1128516c60f184cb186a3b04063800d0cca16a64a289591282127c49f452f8cb6245a287c9111236241c24f890a899700bc26584cf8cca239a265c66508970d24423414f9032244448d844b029e242c67488f4889324641a4889e8657078c1b48892842719fc1094267865649aa109c6a91985078e2d8809d03c508261b288f483c700bc3fc81e3005e23a44b88625041225f426585b104ce195c4cb84490b66122438787110cd206f42c8858d06ca1464109840884130824224c1e30891099e13081e38a1e0db401787f9099616c428781e316023bf41b3802f0cae099c26791c283c700bc287836d03c5143e2dc802f213616c426585b30b5214bc8f186631d5e122432b91c30e0e1c3c87f8639101a06f42c8858d09fa150c15b850f02c114be2d482098b6200bc26587470ff1078e0f185b304120bac11386230a5d16ee0bb83c918b112c630986190da249c425891e68b6300bc2d885c30b7a0db42de83650b7517461bb85490e5e057c39645bb805e429c2dd91fd0ba2000c2de45d192d20ddc45881b313021d142fd87fd12fa1ebc32b86631be6265c4bb8577130516ee01785b10b76170e5c385ec8b7716f41b685bd06ca00bc2f6802f213647f42de90a70b76170c001922c8b870d0c47a890706ee40322ddc02f23fa429c3318eaf0c8e00bc84d922d068623d42dd87fd0f5e37cc2bb890e8b7b16e413045bb8bb223d22dcc02f0cca0d0c47345b791b6034c51445b58472060a2d8c4490b5300bc32e90888af724fc06988a88a5f18f462844d38da249c46a08f9e899f1b4411c44cb805e3dc21a3c987068e2232258ce2d0c95128637f8794893f3bc41c68d9488971af435f890886ff2aa412a8c1684ef09dc5638abb156d09de125823b049e2b020fbc8330dbd063617f873a82fb3c844b04101a23e0f82032c7cb115d00be01784b102020274004802f089600bc0049087093e0f0c1a28065009605f4897854f0d86451428183db0f1505f6017810100120194025817d093e) (ReplayFast.packedGroup 6 0x1042131c8e70a5e051e2d08146830b241c48d802f1226242c33388f90cb6240c4018917090623b2090c17f123202040178913017a239c3338903078215cc072c65b238500b604080e5005a04840c280bd00961014062c0c503c6098c89d404b8a1a149c02542638c66446c94e8f6a818b18cc88d8e950b42304c72c81ff1ec649b496982fd01890616072812102fe1f8c0f78a110b4201bc0d5412181ca05fc0c2863302421b4488c81c98452396a090c0e502fe061405e81c90a3a3e2c0258263024244ec319911b253a3734011810f07021a14944869a824318cc13c80bd0a3a3e2c11c8e59075e01c449c812107b62ec419c82df0523199c50042638c6609e488d80bd05360a4479681130a3a3e2c131922124b229da131c51d1f16153414e8475135a10540d486fd04c60cba14ec54d09ca48ac32d8f9314e50a6e3198239191107262bd85a8830b29f452181ab145623e440188ed09062842016c08101ca00b41ab8517030a18cc946918722361bd4011418582fe1f8a016c08101ca03bc0d5802d0201059e4a081218cce280a016c49d0c66446c94691870046043c5ed890d005904062098667156903be24e80d5078214948b08ed702ce1194075829a81cb00bc07284fd0a0a144481d8ed9147622541f48f2a81cb00bc0bf8a6f14e203bc511908b020228ec0c184a301ca0bf475c8b77077103960178a71080a427409f80d91d9e150c77a83b90366039446a4101893e0c3424a86bf11f2200c3f488ed0b260ee40c2818281df127444e83b8810305fc04088e9123e266408080ef0a0a0476540898081df00bc4c790b50c66260c0778a8112fa264c4c0851d04f2151416840ef805e263c85a89930d9a18cc88d8983251a461c69b8bdb0d722a042d08981132e151436183db13c625dc25880ee8203260c017898f020213f48ac851108562142080c02f131e02f445881b3133618cc76d87bf0f2e04044be865b1fca265c1d78e58820300bc4c780bd116206cc4cd8edb0f7a34e42a4863322364a348c38d3700462f6c0808c13023a265c4369101132504064cd802f131e26041058f05132502060bf802f0202020448c8913216a3dc4090850b0a0a0a744834121810204040bf8919121e00bc48990b51ee2048454081c885cb034c7a08d851fad072636681c90eb1048648a88e702420a761d9890a8243151424c8d990f461e943d787c11a5e199c2bc8423120611d46bd4081820205fc090808105ca0cb414e8301225d0cb65408f8a85cb040404082e512862e1c8dd43018c66446c258841a85cb04040bf812101020a745408633216a147413c832d05ca0c044a0432d970e439a180c65b170e2902172c54505a2253c5c3865b14e50b4636183db1f2635fc2058d0e84fb0f0c209834504f20d9c1ed889105160b4c64c827d0841012e02581c104b203e481a429d8c66446c85a86cd251a461c69b802317b61ae42c985a115020c041e1834508de0f641788890810305fc0908a550fc6020427e850b1456388c0d5408185a228ac172829d17e21a8414581ab0d42284460984fb07c238bc03183c501010a76521854522ee2854191829d14e90c8e2a284970d8636641ed832d0f450b965158b1311ba410c7a0879f0f2e1cdc3df8fd725de277c5f88a4285a325543338a1505a22842090c02f149e29bc84582e50a0a40ec51d86a113f2222409042e5805e0c8c5118a81092e3c6c51d8a690a8a1b0c7d383db22ee1e8c3d28d7f05ca2832191c02f211612fc1b38d8b13ae3c6c51d82f114d2151424c8d9907b21e8c2c985990f5e29b430a8d2e820305fc01781011232239c489890f123602f44528f710646152489986670f7e240c3cb83e7120e034c7a043e7878236a488c890b04162452191c50b0a0a241c4858161907642c41d9410182fe04041f3816109fa142c28284190c6610ac7c5811703de0b142f48f7f0b8e38bc2528322885718cc88d928d230e008c69b890d021e37ec16344199456290c0f783b282c310ac319911b02c225643338a17253a37342588bdb0046043c436865b14ee29ec60983ed07c615bc28e82fb1a190586319911b02c2250c20d865b253a37342588a53004610b40878c1307c612ea0b0c633223602f42a4841902c21d2c89d8c891d2a16845ab8e5905fa07fc4ba8ee11a8e15bc28e8d1b1a1a2dd4223888682c3152420c8633223602f494e8dcd17b6008c087886d09762edc609837121ce058432d88db14e606cc35e8ef482c31524454894f12a606cc0b086bd0c8210e225dc6330ade147413c8833097637c423a87fb06e24a1c197825f1efd1066319911b251a461c69b890d0962008c163913b021e3a542168c1307da15bc0d0832f04be123420c921e897715bc28e8279135912c66e6890d153d10ae53e895514aa10ac27a8a1106ce168416889df145612c452186a103de282a258c8f910061762215c95516263b6c3df84f514221e5c16890431e8228aa168c5a105a218bc94f43e7805e293c1f38505207628ec35089f907710f9e0178a710a9205fc53783e711aa0ee40c1842d14d2082c51d836701cb362c350802f14e2427409f81e31f8e3bd401181ad00c603941be420ba3ea1ea410543e7805e29c42a4913303061f043de842d0f4a34e4534909d23ea1b7c51d83710c0a04fa080c17f005e1f8c209908b0202)) (q (ReplayFast.packedGroup 6 0xb742f481cb00c606fc978809b02a9018e45b81170a32201c2008063004613dc1cd85cd04da171a0e5c6a1116e14640e5930d25e206fc40341cb80c6008c6e683bd02cf09b42e641018a2a0842045c165005a022c04e80ab02ca022c080802d017a072c0e781670193032448f416782ce02f40e581dd037a078c89d80bd0c66168472c8ee1075e01c475a866904f2082c6bb87950cce34e449c8a171182221c78c80d3071a2e62105c66713c9078e80781dd0c66446c499894f127614041ed83b11afe44ec2a185971d2a322472c90af03fe07120eec291127d073e77d8e95037a0af43e341cb87a60002045c165054a0234045809d005905fe1d78d7e811705a4080802d02ca05fc52189fd14ea28ac53e900f07b6125428081cb037e06ac50883f101163d0c6bf84d7075e1ea472c805d100609b4135877303ed022e1f8808b0cfe1aa461b839105ce32fa0e5ca431456140424a8a75208612d40d58a110f2a022c3d08f431f4d05fe0bf8661129d05fe0bf8661128105fe330817e830b11e42fa417f926624fc28083db039606ac4ac866f1266186c1ed893f0a0205fc0df83f1011606120e5c9591286165c5228ded20dd06164ac866f07b619fc4a98c37115e0e342eb417f927e12542bd84b514221e5404585970ab1000655a841304b203e4447800082030594016817f0c664a343c7911b230e38ac080417f805a05940b4851b01aa06aa0b4c7e30cc2104a0b2c02d005e05944c7802f211610740154165805e00b40b2817f131e00bc51d908b005606140b4809d14e105a64fa83db0d86288c28081c9149e0ee40b48182839312542a78a451afe1e8c1d781770f5e469c9844121805e04820bfc02d02ca00bc4c78b0121150596017802d0056263c51d88d513ea422c0b28a2302fe06165348111077105fe28080d3092a12d43ca87a11b32150c3a883b882cb00bc4c7908b005a1d1c1dc41478a46223c28180f9028d022e2d0806e800301e4045800082c31aa453e89ff1336291c53b8a2d13c229ec44d900f0c36125417885991d05051e354867f178104de5a181371515023648f8661133100b6046802d1369023601689f1011a05840a380e5005a0594499408d805a25c40b0802d126645140468b8702cb196c4fd408d805e27d431989ed017a27fc45f816507e6199c3cb89e5011a415c4f3416589fa10ac7c54161805a24cc33089fc828f00b401789f482430dc4814813e81cb18cc88d85a103ba039208ec63322364a746ec40e58c66446c74a8c13249e4b4c72c40d183fe0392062c5a1189d02366d8852501a900b601690a7005a05fc531802f14b602344a286332236059486f408d805a05fc531808d214e0474068802f018a296a08ec02f14b6446431690b10092039448881cf040e36941a340e5845220dc5ed90c51c5d0346853802f14b602f44a286332236203c0b080d105fa072c2d090de81a323444c38a1f01a6045c5268a6713aa078c1bb815f1106196c3b58a6101a21684403408d805a05fc531802f14b602ac04690a7128a00bc52d86330cb6199c5308239140d02ae36891190c5a0724090408d805a28e40bf8a6314be0f6c853856f07c600bc52d80bd0c6609e4407808d0a3a3e2c686408d8c66446c4688945251a12c40468a0700f22dca016c17f005a08dc055811d04c6247c4cc8147152e03920a3c02d04c604740bf8999216a264c055891f046e26041f8850507b63dc416a81470a3a0b8c65c403785c600da0a3c6cd046e12747f78758823b02ac016823702fe00bc131898f13320614251811d015600b4131817f1332061425186d3123e00bc4c782371ee2045c33a866705fa25dc0a380e4830b247c017898f017a22c44cd82371302141435f854d0242264c30f80db036644cc8e18ef50f820dc43d282470aea414a090c6d1223218b48588e5b00924baa06dc6bf01b5047631690b1039e3c1206dd101100243a2055c02d046e05fc06d80ab04c626644c190b513260474077c5050a8a12646cc87a30f4a1ebc3e08d2f0af2448c211847512ee0c8c6bd91e2815700bc05540db805a08dc06d80ef017a098c48f89831162266c2a4812112fa456424b917712ee082c3698f71022e06142e881b307ee25a4207865b05fa42cc21191c32306074c329420ba2b2266c4c18549123e08dc2b7851d05aa0b8c66041218242266c4c180bd1162260428286bf0366082c21c89930cd244643168b211c2d098e1a1802c83df17a42e6880702ad061688c90b1078a01ec2e28da5040d04860b08f7081df00bc055802c8103034c04040db82fe00b411b83a281033aa4397402d82fe00bc040802d131e23a44cc8633123e199c4bb823921b103263338976805b020401680c902fe246447386671206196c37991c281932a0406480ef1e363e2c28e81210c66446c0b2818504fa036c8638ec523bd036e319911b253a373406d4185819203bc366804b06520dba0b2c6cd072a0b4c1c1828a82432e1c0c140ef893a059425f40c982fe00bc53780c90fc607bc2ff40c982fe03bc5088a430a3a28ac2858955102a204c0178a6f0d9a16843088a7507e20f6c090836713be142c1ed80c905b1048682183a1176103be0bf80ef0ace3ab43f140ef82fe00bc53780ef035500b6040802f005a239c4898121030a1b4c25186671206098c17e913f1e0a) (q (ReplayFast.packedGroup 6 0x1d543d0841f0486136c3078e4305863712041c00100ca147c1d785a101a2041436b80831436260451f865f1406042c1b289d123a61ff43cb84b701a60db44644083800201940fc851f01a2041411b831d0106197c0c789e50a0228020c7c20b0dae3a4c30983af0b42042c1b2818e841727dc2808a26831f18fc14a818f0a0225c44e491d30ffa1e5c25b80d306da22fa0c7c66f10660e7c4be89cf2456474c3fe87ff0ece1f2c721818f0bcd020e000804b00ca03440828123046e0c7432f820b12ee27945008a0f092a020c1b289ca8417041441986d70a3e0ebc2d0812302160d9410589f7144e264c4ed8d7706ee0bc43ca86fb1a721d5496e85f68417147c1b283af046e0c741058d750f2a34e483785430a9e06fc4f789d30106260a105c97d13ce020c4e7410b80de490a068c04b00020044032802d805a061c0c685a1208a018a008c10b1486042c068851d1f160004032804b13da004432f8a028023082c52381cb0d9a07e40c685a10a3e3a4c823807b077a004435c80231ab602fc16d8416841728e423f8105147e089c2a19157037e072e32a8a40837f06342d08eb3208e2572085c0d10a3a3e2c0008065020a042c24582b1037e28545158a6314ea27f48e783db1c6a341a0dfc51d05623e2c245810507e2341c0df865f110d06fe32f89e4821706fc08580d10a3a3e2c0008065020a07e4515899914c629d44fe8a7d092a1b0c1ed820b14f2166411485cd0f76072c62e422987b60ebc71a847d06163172105c10514ea27f451585a10a3e411c1de8011064629520f7c3db115e3174187899683c716848238010837f042c068800100ca04140fc804b037e06240e7c51d1f1605942e685930f7626dc36183db0476195462e8495132e072e187830b1e9905961d789b70c36059432a8a6082cb0f6c0b2823a837f147408281f9031a168428f8e93208e0ebc1de86130046043c0df86cd23b60b6c39841bf945a27fc533889b02cb11fc2fa410b81a200040328105021628ac5318a7507a227f2085c6d700020194082810b0cfe03440fc866d02ca062632a8a7282cb3e2c28e8c6502ca17343dd8d11073e0f6c4b889f1061e127a0b2c51d1f160ebc71a8d11073e0f6c05289f082170004032851f075e0414068810b13ee289c49e8a5e82170004032851f075e04141f885a10dae0344337806f0dae15bc419851d1f16455c0858d0d0ffa4aac1cf40d1800201940fc804b1e220594000804b00ca03440fc8f110562122c082818914c629d44fe8a7d07b614140c3810507e2341c0fc851f009e3a4a0c4c0d10096000403281f91e2206240c3404f8d9a16fc0274189831a168428f9045077e34dc5ed86b90d9a05a632f8a1681a3000403281f900963c4406881659406048632f8a4281a3012c000806503f23c44158829501a2298c4fe850509ca0ddc6ae40d18002019402581f91e22061c025800100ca07e478882b1020a06342d0851f208a0efc69b802304e6043c1638dfb09fa034432f8a0e81a30edc32f8a0680cb01947da409b8a8a3e4a032c09b00960194091823701a2048402d802f14761fac53886bf0da208a44fa8fc5036e044c3348d3f065e15d41b886dd0ffa1e5c4c788d51446490c06984b4824300bc4fa8a3b1f8a02740178a7114de29a451d89f500020d94017831d131e288c4eb849501050346000804b00ca146c6b3818d00b5026e1b6800081070f6c337861b0d7e474c1bb87fd0ffe1d9c3d287cb14fe390c26d8e0f04850196000836d005e27d452d8a3b14de11fc041851d00ca034404d86110fdd034623f85050dae048427240658a0a18d4047806507b60fc46874083805e034453880830c22016a041c02f01a229c4000804b0e0a1b3441f818d0106007c3af40d1805e28ec52d80010096034426c81891bed034601789f50a9a00bc025800108fe1c140478635107e06341dd876d1bee124408980231a46068c950409b94ba235c51e8991144a11fc7f140659442234c7f1898880970344000836d0096026c000914500ca02740828147020a0f0c3f190870cde1684037836504b20d144488f0f225d04de73286b880cb012c3f18001020a0f0c0fc83c11f9e3af428f85cf0d6a1ab409b837100ca027484341378efa04da032d0410ffe0d140328420826f0cc41998265016a13c407a404b80020db402580d1956a197c3f1404b8136149411f80d501f20704407888f009620745cd409b805e295a045c3db03f5018e28d8e2b1a6e0e9a016c51b01a90006016809d0116018c00080bd013502ae07383c10851022e016809d00c600040168f71240a03440558519059a42c404540e5a162045c7718fad078a01ec8d1822b0bf213da055c0d100c602ac000809a81a300b400080631ee203443698519022e0b341d983f703dd0346000802d1ee24814068809b01ca4814829922f23fa20cc85d8ebb21a626d427e851b0a86478c09b91f90db504de24a87fd0ffe1e5c3d284b51f4e21fa072c48920a503460168001037a3dc204dd205011719841d140418b4244e486085cd003e3e5a00bc085002e01046e540799072229448a890311fe0f6c03c813680c70004017820c8003059404580010c5e03441ac4001805a02740b2809b0c66446c04580e5005a02f41a08da30002146416e85e900c5026e0168165011605a43508519022e) (ReplayFast.packedGroup 6 0x7404e805f003a00444da922f00b2478c28092110d860f6c017820d000247f404180db1d5e0ec46bf8dad0be9036e4da83db0d86478c28090d30a863e9c3d387d521d2470c276817f1d4d020e0b481bd0039017e008816900b2478c90889b5245e0f6c017820d00020e8c31d861b005a48d41d7805f23fa1b340c681851d5d017e30d8501009d016600e81690022146c0de858b034e355a027c66f092a0f6c3618d750bea1e6c3ca84810f121f5469c87a1083e090c820906b09b500b62e785c70406101a00ec00106da00040018011005a016491790a7047200748f1804f0da242d488c862d0b3e47f41d7854d0d7e02943038d7e809f00740088239136a48bc7b89211009e017c008922f136a08e400e92110106013e8f190a7042647f200ec02d00b2000400e90b12232167c0f9820304490076008802d047226d491790a7000248441ed801d0d9a036c01085a503e648d417f8065267e0fbc027892b1ade2ec462e917d061e03ba06dc011003a020e7b8822f0eb10076008802d242208e44da90a7000247f4041801d03e64cfc6f180da8107004401690a7245e47f42a692110d8626d41ed82391ee200040418d611d5e11dc89187fb0f820dc43d284dd01fe382a041c001005a01540088239136a3dc485391fd0106461c6d8890d025a080c011810f028b05146c1412da4223dc417c80db021e378a041c02d0022429c4da8239242247f43098001025a036c2e285c104063abc23b80551ee205140cc820b2386020c2a6922e8417008c11c90a707e2215c1d6917d084644f4917419981be043c0a8825f1155036e757922f0a9a448c06d87c123861e1c151805c825b47f44da8f711e220f041018f0901be243415791c301063dac51a408381b648ba02cc001005a020c17f81f3002204b4115805904160e8a027c04f0a3904b60418001005a48d4008863a8227092c11040fb80e2055a041c001000600b4041859f0da205a40088001043e08ec85389b5047208fc07d8eaf091604b408991cf23c5044e2aa811302ad03ee368859f208e098c77187590da2097c12380fb1b7606641be4263877a008c08791db02ad08fe008823f04b33abc32f83a2847f004401680830da208ec10f859f02d2000411f8fad0b8e396c6e6825f0222091e0878dfe847f429c1d189b508fe08e411f83af1dc6082c1d78c430ae615bc51a8d0d07f63544581423fa3fa48bc75891e28477087c28e4239936a429c282922e843f020c0b480110746087c113c65f1d5d08961df8d6c843f00b4000805500221dec1e084c9121a0abc105c6552385020e00080030002004401681690106147411787e71b4e374c77141ed88fe3e4a0e4c3db262506fe6dd85cc828b05146e0418f8572117a0c6c3bd078a042a041c0550c76020c8c38023121a0b1c08781971b05062626183bf121905a60088f7081a31acc2d180d0825b00b41d0848b0002004409682031dc600f41588bbb18c22bf4187824f11d104b601183cb021e36ec7714111a46a008c1018dca8217008c117873081a31b4c5ed8e090045020e10183c71dc501962d281f30b99015635990451a6d012e2a48d8f1e8100b6017820d002300040018010804b3b6c6c68f40802300440008643004a0274008802f131e295c000802513ea28ec538804b14da00b45118fc5013e125435f802f13ea0b841b68111101a2354534861301a643a43e784b4805b0b84017802d044a07b443d8271025a32f2025c02f002228ec35f898f14ae000401289f510220b843438237031a10b453483db005a288c7e281c9092a293c38383f1141a212c1e4916f1afe32b43ca83650aa20e2c1c887550016275c72180d3043e3d5a016c51b16020d946b388d520b2275c7b98985149d009600080110c8600b404f802d005e0044000802514e20b843fa402d805e004451d800114b6009453890b514d21b0c3668a57131e0b841b680af13ea235453683db0b3200b45118fe301a611d477c869f0d3a1e6c309866921dd00b601790b514d21b340578a6d0b3220fc1b289d705e20f644138a4e804b00bc0008a3b13ea00bc52d854d0d7e141436b802f14b60db446a81b31dea0d9409f4011809600040088065020a07e40418999005a009402a8a7514f216645218a2b13fa1b5c336867f092a0f6c361810b0b9a173c3dd861301a1042e1ed83af1c6a042c23e4025804a015604e8a7c804b07e474986130a3e0ebc08283f1031a290c4fe8a2b0a02125453a83db0d86048c11b831d0dae35fc6ba85f50a863d0c3cd8795037e1e243d08a151ae6107c26d847b089a131c02a80ff004a011c0218dd102a2065c59b40d182163a0a056c99705e22772041c31d046e012c0918065000207e4082801101a2020c0568655013a29ea056c1cb0dae19fc3368833015a17342e785930f76184c4db818904760f6c24a8c5f1d060c2c30140ad8cda20cc1d780ad0caa2b0a085c30b18bd02b64db81890c360f6c11d84951aea17d43cd879509021e243ea8d390f42107c121904109b60dec3a6408380220344041810b015a0274523410b813a4a5a056c0830002012c008806501a202b404e8168815b07e474986130a3e0ebc2d0818d020a048c11b831d208e0ef41b28023015a027453b86c3145a27fc4cd8817113627840858d751afe17d43cd879508ce1a2424087890faa))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec291858b1fce2ce4416401d806e00040178009005a1b4417a806101da138c00e822b063d00760178001001200dc007802d01ba03a42388ff901da00341b580c701ca1b4417a812512c234f440d83a9261200bc1b18369051e0072007c0370002009c007804185ea09ba007c001006e1b44020800f004e0bd40928dd50632017e0048ee2804f000417a8037001e35a4020822b0b3e1b4478291db1cfa005c1b5800906a603da00bc36b17a5003e000800d002e000417a8037001e005c01b86d10082000417a831b0b3e0d8c0fa836904be099c09b8d4318f60ea42e38f5d004e24da00bc041002e00dc00082f50b3e1b4490186b9063608140fa8d3706d2148c07d80271dda04dc0cd81a90b15009e17a831b040a0d8c1b5859f06d21b442e281b100d60ea409340178002010417a831b006e167c36886b908b615bc10281f51a6e3f9c290920304be0dac1b4831d01f6017c77680bf0186040c43c80171a4a036c013405f85ea0c6c102836306d6167c1b486d10b8a06c403583a900be1162035c2f506361ae422d820506d60da4032c085228501060008369005e0004004805900c2244c4a582eb006e0bd431e862300ca0104870406581d20dac0048dc306c635046d9809680c30004006800105ea016401b800f0002016417a831b04be0dac3ef802f00120da44a5836300c901660178001001200b201bc00106d600da020c885159500de030800106320184000805906d201ac1b18009006e020c07480412275020e08392490b9900de1b4931f001230d4083844b0b9a130471a807906920b54434887d11320f6c01b407991fe2454485813b0a1212f2035c00100b20d8c03080c7001a0da40048b5500d603a406e8ea51dda17341d78e350c7601e424488530c76095c2a18489018e13f40a0808301de03fc3ca84b881ff34e43d080ff148e29dc7d389fe81ff20cc37086df0cd20dc41bb869d065e2c6c8ff40ef873e24fc16a8036810723fc483891b122a242c1ed88331afd01e671a83af0b52143c28e8f8b05aa01e425c83cd0f2a1e7c32d87a10eea1cdc1a8808314ce237c17d9073054e3172041c083147223244e881b32525020e24f849513e227546cc83db06ee150c1f18b5319a501e65138a2d143e286c463922b0d7a365a035cb55018e00341b48009020e173403583c50a4601e443780b51a3e143c0e084d304322234450849f10f9018602c800105ea0c6c0fa8205010601841b48363001a002407780ff07e2018c38d81dd021e2bbc89d410fa196184c2e2913b04a2052408786671396285c44382d506ee2d6c65182a11fba321a087c941129e24ec1ed83b116da11342fa410b93ce2b4446340ff85ea0c6c10281f506d2002411785890b8a063477686af115503be041806100b2000417a831b03ea0814031836906c6002431d80ef15de24da077c05900020bd403080090c760c6c0fa82051b9a3bb408586af1b5e22aa030c08300020da403080ef1a3e03ee0008009089649fc333832a81df0da400480798896198422440618a46020c00082f500b20c6c10281f506d200244bf85c5078238d403082f500120c6c11790cb1e26112c171869f1596161c03c890a80c33c4c1758061045e2b2a041c0ef0002020c17a831b001216aa077c00100b2020c28e82f5063608140fa80091a6e49cc2628145021e350a041c00100b2020c7f3852105ea0c6c0fa8363001a0da40048f13045e053c1718ac881b7096c581408385ea04bc18d405f824e122a02cc00106d200bc06d8a23000200345388a3b00be020c06380e500b20d8c09f80ef0a0227d2077c495018e12d43ca83b91a72095c2a181f681cb00bc5388a3b1446127c52d4083805e0004004894b00be003417a83630636020c1ea88d514e228ec4eb86670306283424486a30286293c3348f0e81b7017c000800d00b200241b18c3501da0da40418747235a10a2041c02f1296019648988d514e228ec09f8a5b05aa379c0d98f9880bf00041b4802a80b30024017802d92260d2444a401d91aa275c527812905d2057c6014011a09e12da000c00106da01640168001005e00740b48011041a017c032862d002205a400e8059000200bc106802d00be0962032c1170a32167c41880fb0b8d017e08b85190b3e1b44080904701ca07cc6dd855509a206a45db4059805e00740b48011041a00b42cf89b5000248bc02c90b52162446431691fd03e6080c0c080631d5e478c80f8ec522de479c3ca932323861eb4313917c80b3007404e8011245e26d401683a300b2478c28091fd00be089c0178169002208342cf80010b8e0ebc7d68203246a1afc3688dcd00f604444b0810f22fa0ccc2a78fe506e2128202fc01102d20e8c016922f00b2197c7578083005e08342cf8001208e017c0178011041a00b42cf8001136a0e8c02c91e30a0247f432f8eaf208e1b440328a911ba6063c21180db02fa45f206dc01d02d2153c6c980c70fbd017e2cf83bd00f648f4137895d1ab601a43d5802280b300bc00e8169002208342cf80010a3613548228d6100c63abc01082811c0500b6017801d02d20044106802d0a32045c16e83410bd2201c0ab81be805b00440b49211136a0004017820d245e0f6c361805923c6140424a805f0c26187c01690bb11d20ebc06992b10f2a1e8426d80ff05f2077c3b0820880bf) (ReplayFast.packedGroup 6 0x17341b28003075e3af4309836d0e32002411b843d0b66051c027807f005e06f441a858d09fa11d40a2407f9a6601fc587838880ff1bbc33f807e809f04140fc82bb1a6609c41b285cd077a3af411b843d0b66013c017855d0cfe0e2403fcbcf0d52315c6558b6b00fe31da027c003075e184c004819d0aca069c0a78809009d053e00183af0c2600247948701009f055427e804e828f03ec08281f9000217340018ebd0c26002435786d5037a000c1d78c930aca424427e847508a214e40a2d2cd022e42a409781c90e1503f61ed812e81f700040fc8ebd0b9a000c28e8f8b020a38d41b687190922002439392cd022e04bc8ce83db08fe341a07bc869111e03ec54c40bb9f164d2c05d932301ee35745158a5513320b9453140f7815205940e5407b8b22070a025c5b7132d00568218998802704140fc8013002a3ad475e836d0e320024025800300021c9c96681cf025d012e00980151d6a07e42e687931d7a0db438c81050012000c15b845d009606742c081a70aca05640a3404b8006012c00a81f90b9a0ebc75e861306da1c6408280090de201ec41a806e80f713f4000804f8e4e4b3408b90a9234a013c097404b802a07e42e68793077a0ebc75e861306da1c64082800907da06840d2819b03520004054804b0b1a11d4001811721523c9c097404b8012494c03d851d0a4e03f4544804b02a101ee00480f68097031c3938117215246948ce870b08fe012a00ac01306da1c64082868105563922009c26503f217343c983bd075e3af4823861306da1c64082800908a2000c1558013189e193c00a807b028a1b8c39392cd022e01bc854812f07b617d423f919d037a163203dc793033606940d4858d00f505163c986e90dde42440d3807b8a3a03da00ac38717b641f2009c36d0e32041434081f90b9a000c08283bd002a030c00986f10ad60a7a009c6af0dce0684009401583f20aac1b2836d0e32041400480151706312200ac5cd077a411c00a8389034a489200ac0030b9a115475e904706da10f414a814500f6051c3548bcf0246315c5b5801515cd051600185cd0d724524198895d0fe620243548bcf00162eb4606817b16d502a600092cd0152002448a41439dde058a033c27b00ce14c2054c0010151050600088ba81b7002406d413f8be636ba09bc001215104be0008981067626c203ec397088a109c346807c825b006498241298a5215ba03cc24d00f1045e08b8971024b000458f411780022694004833f11fd044e08b811312dd045e000833b1345044e000800911f60cfc4d140fb9f862ec2070c69305524b12044d07b086603ec34f907b011214dc07081132232167c024923d202e10d433b91cc822703ec08986991ede3b82089c08902de038404480e901f61a643428f152226044c0b6840282270acc0fa8e768223000485040e181f617247b78698811303840448ffd1dc1038683d85a10869022629a853303ce03ec34c8f6f05661f642e3839d00920444084819d01120b8c1b78e2f032a03847704111856600241714109a2960d82081c825104620bc052882081ff03ec34f86991ede171c2e48f7d0092040c2af80fe820714d457a40ff856614ec17181f112b903ee07480ff0b42396474980fb1efa0e74246901f093a3ff40b781030dee042493880c2821f116c91c4109a572041e78a869a82071ae46af80c125a503fe21a9357226903ee72c8f7d0abe123207bc15900dd03a60748e1f01ee39642b58f7c81ef03a4319839501e3003436690a081df18cc6a88da70b9903a621a839d0756171c073c63301cb000400690a081bb0da417140db80024792068c0f101ce01ba061c0010da902fe69c8552812f10cc0024091801201ba041c35f051501be000914680c30d9c56c4059839a083c0048ffe806f01bc4dc8037138a1bcc4e3842f23ce270403089bd00b202442ba406183a200dc4e280610de6271c45c806f13720d94001843f136206cc2fd8577135d018601b89c506ce01841b683de80c300dc4e2817500160184492406f806e27143838083124a0d9c1ef8060806f01bc01b83368123127425189af1362153427f88ed014a200c1d787c31d4635e2041c42f09121c1c2be406f8cba26f2035c5a70c5a27ca030c665017a26f202fc3691249016633486710812270a01bc68706d2428401789c30d0e00da020c1e503c2257c00488ee806f19544e2402f8a3e0ef408285a103c601ba016c5f107e1009e47588f0803b19f40db40179eea10d2007c3c10b9d000600e800f0da6000417a91a1004e0b242cf8ee723ee1824760805f008e005c0208022804f003c00082f5003a468402c8ecb059608ac092831b04be099a00ec00f099a000417a800906120c7400e8369004e00b4091836b0b5a158416b8ecb05961ee408b80dd0b4a074c1b18f6302e6173400685b905c6066c6d98da7150a144c08491650e3e1c9421e870d0ec60d2c089824f06fe2d1c60080a11cd500b6000800f0da63274000800f003a009c004836b0122009c36982f50012126c7b280f31b420342013c2f500120c6c0fa820501a225d200ec00f00020024017805906d616b42b082cb03a63b041b4894b05c636cc31c8619012d003e01b86d1003a167c00082f5001e42c488c804903ea25841b48f05090a385c40480bf08d204dc061836b04be066c0d48267010a)) (q (ReplayFast.packedGroup 6 0x37409cc633021f0da408840c3914a03dc09840c181ba030434881250b19030606e863301b2498406585a1258a3ad434e81391c3e03041298433032617341568dab0626030c35c40c18b4203649628eb50272387c93080dd0c663ccc06583f1195e03042e281cd055a37e442b895d021e14ec8ec86d4818303fc2d08caf21823ff40cf92c50b9a037406c92611d6a04e470f86331e66053c59d80c10289053e2d085cd258a3ccc0ec8145865e09fa09cc1a11fba17347be839d1ffa0f2a07fc0ff024b06f403740ff81ba16442c5855f0d223ad496285a104a610cc2e682ad1ae20d8c86140dd81b216847499261019603fc3298f5d20f20d7406e86b92586030a06ecd371d89036606e811501b203fe2d08e930b8e03fc80f8fdd03ae046e0d088a6822b18cc08840e19efe044206ec00901b9036675a86931d26168432982a905c6479c75a85a10d263a4c32982a91aa63c5434a8009019616842e38e351d2601241d790790cf2036420a84fd000201bc0318d7321524694966812f038a20cc1ed8e1d0e1503660008125123a1dda065c11501963ad434a8a5100dd032e06c811b022a032c2d084331efa430c83d80e10b99045606c80cb022a046c8878432823705bc93c4115a4c2000406c80cb0b423ad409c86f702361a4474985c71d8a485c0248e7b0ac61c8438b81151a91046e06590e50221036631580bd0c8e032e0a280091ba618ac00483630196051410085a10c120364927838901fe1714083811b004e0bdc47f411b8c560d8c0a282010b421824065924f01b20e2407f85c5020e0e245e782f70235051608385a10b9a1724429869104a632bc2ad41078a3201ba081c1072589032e933926080b302a448583db11fd004e1b183670222004c1b18365020610bc0a28b4500b2032c889814e82070d940818182829f41946f0845e8207040c857811c82070d9400981f1051a18cc6e6801303fe452c08e81710205004e1b28013168a017c7bf929d0d6a1ab42d2828d036a05c408190ae828f45ac1b04013802643440a2c16f0bdd010602089bc820706a41b040fd82a201ba03dc51b00dd017e1b1811080270d94009842f0305004e1b3835d06be14f4710853f0d5e1274254801308ba117c244819d075e138c1e78019007a017c33481a70ad63e2c28e8b3902a62a34081401386ca0d9c1af853d1c4214fc25483eb095612741b186fd269a02142be8019008612240ce805f034e15ac28e821502a62a34089886510c6004c435807b1b29017e29f86b315063e1201bc0fd000221644af805f137a0da44928b5d00020da400689c706c626841b588b9179e249433389a9167a00dc4d789b30ba2057c4dc919905ae26c202fc00112be199402f40fd824601ba06dc037136501be06d806e81f7000439340f791920f6c45f40cd801a29f2065c0210036083a05dc4251a0502de00089ab06760cfc4bd8009120902b62228e50812335642b7407f8a52351203ec17900f901ee596881e80ef0c5c5fc404b89d2137c2f54033951e08b2009c0cd10c622f4065896c801f0024037803503f2004c2e78105263a164c0078e9306da1c64004803309fa000c71a83af052a02a408b8077025e0ebc09b83db0d86186c27e84951afe12cc2fa85430f3611d43c487d50b1a107c457814b00962ef203bcd5d1456266452182f1064d00ce001931d0b2607e400785cf020a002401980770152045c30d812f0a0228aa03bc00303f23a4c00781050b9e4c742c980331c6a1ab4004800315860d940548117025e1b0c1ed8501145625f44e7866b05e2345c741867f0ea6490a019c0031c6a002401980030152045c30d8a2b133208a4521403583f2004c2e78105000638d41d7931d0b26003c1b6871900120a5428e8f8b006602a408b861b025e357451580b7133100ce00180091a1e00cc08b402f80022532009c01306da1c6401785a1020a1a02017c36500261684356802f03f2024478881050152164c1b6871900121bac2a18003022e00d400090a90e4e04bc28084950cd602b470240358026168c08286ad005e1bac1f6854306ca16842d2829303f20244788800906da02a42df85930c261c6411b82950b66000c08b803319e6317c64d8035038e07a439e8dbf00ee177c2f186c51faa086a03bc7d70f5204bc0278a290caa28aa027c5011f4d00ce07e80a8805f0d940fc80911e2200241b681050152004c2d085930c261c643548003022e0584419802f0dba1ffc3e580fd0bbd00be0008bce802707e42e6802f1d7a13b403b8105000638d41d7836d0e32004c01990e30a3900ce00180090066000408b90a90a0204ba019c1ad00160d940018009015200043938117215204bc01984951eae01fc3e881ee802707e42e6801300160414017845708aa3af4276800306da1c640048295009e38a407b859100f602ec0d2815481ef000c1d784fd0a3a16342a180a90002045c854812f00661e0a027c1f90b9a002c08280a9005e115c22a8ebd09da000c1d7836d0e32002414a804f269602ec8ed858d0b221aec2a184fd0002045c8548783025d013e004804f024601ba027c1f90b9a041401784571d7a000c1b6804f0b1a23dc2c8407f8f2e12cc51489af0c02273a027ce3500123e2c28e815b01ed00be08281f900260aec0008d330b9a09c438b810503f2004c15d800101f6) (q (ReplayFast.packedGroup 6 0xe942c380a902ee00c48758617209500c66668cb3071e30c2017c9fb07b6290200fc01f0c66043a00fc01f01fe00c4017855f0a7100be83d802e80631274762402f81fe017c21a40299c5e044200fc05f01fe44ec017805f0c5a02a40148659003e27ec1ed8003148100a6014802f0c5a02a4319861301fe017c4818a1300620c2401b86711e06200483f4031808603fc0178a01140a125c31680a90052017c50986710b3218cc48186bd0c2625dc00089a9042e0bbc7424029805e18cc014802d92360004124402981ce00ba00fc029005a00bc31680430c6600e409283f100ae0fb46e385c1003e129405e803100de056c0ac807709dd00c60258003062636aa016c02f00e20494348802d020e163a014c02f00e203fc02f8029086e01a43488d191bb6118c6844029805e18b40218633007203fc02f80310d261a4401480d7190601340f5862d0c6604fc89c822e809b17148b2822f026100a60928039005e00c4349806d01fe017c21b869100de048c31686330d0e15c465a8af119fe01640398ceb1902171412082bf18b6202c0148714806301c4092858d005e18b402186330c2601c407f805f08ea43f434b8031009a32d406b8c8300a23ccc1228c6880a332fc65d8c870c8a284c5298a290a560ec42fa931300f23012026c03100be43f4017863300e203fc02680511a010136018804d024a00e4017869700da017c87e8475008603fc31680a900de048c31986130ae2014468282c100e632041208907101623fc48b8903076217d404c86711cc501ce0268f33192e01cc38181d51b5e316a028c255190500c60928039005e1a5c036805f21fa11d40378123008618b4319861300e203fc2b88ab115ee2bec5788ad3058201d406b807b139a19145678f3302622b142e2805115d21ce40ba803080f72bdc5098a53145214ac1d885f5154e4c4c03cca33033e13f427c406d80da2ac40538ad280db028c0508c1c80d301a423584731a0901a6680846d1a29016699b840d090d00c685f8a8b006202b403e8a95154e011418c8fc0808701c4092807b0b1500be037810f00be03fc01786ad0b9207e489d403b8e161ddc2129048805f00bc07f803b0a363b1402186b902220c4c2e44043807603fc28d8ec5005e171c00485c9007a0f2c02181f9075e077c27e86b905da03fc02f810d01920c4409b404380e20d9c05e876f060d00be01d851b007201c407f805f0b4a167c017929100861dc41b680bd06d61bac1038e75000239ea021c039024a01a4021805880d300ec07f86b50a3600bc730859f0a321eec02f83990b2600ec063851b01fe146427e805f0152490c0348309026e0c2425a879521da000408886431246270a034c03b0a3603fc054929100be48fc01d851b0a3203fc02f8319132e260c4bb897d130210941d883db19d5016601d851b01fe00bc94886b51cc2167c28c87bb00be0e6401c8125015248fc85f8ad10216236c46588c101ee10941d88cea80930bbc23e402f805e458c03c85ce8087067c0a8402f8b4600ec28d80ff024a4744021802f017a307c0ca402f8076167c07f80490152010c2d1851b23a214643dd805f0732169401c812502a2067c017822f00b2229446d88cb118222fc07b861f017500f693185c8807701c4092858a807301c407f812500da00e401d85c90b9e1ad4356803d1cc2146c2c5403b807601a40fc814480733544319806901de00e435a831b022901b6084863300d904263fb87170b9d01c62b280bd021e052408486332236017c07f8643051a002409281a30352069c1b783610d6a01c42e34109821e18cc88d805f0c860a34004928d230e068c0d4810906dd01c6038815500dd0526087858100be1594319911b0d3e0b841468009017a44c40d181a92162446412e8e4106de2b341b0410f821e051607f805f227504361ba88c081ff04942449091017a0494244805f01fe0434042857d0036384c21d410d801e043a07fc1250912017c7098e7e804f0004013405787da351c02b40d9801e0442065c6bd0d86291a061c5a30b99030632c808380021dda02fc1250b42017c24490d30106030400482e1224a18cc94e9317077a2e3c0d480bd034615f41b7864902110306041805f09124244171805f0b42060415584ac8107017c244869d0106030422e842f0c92108c2d085cd077a0f141d78ebd101a2e2405e90d30b2243946d381a90346042427e821d04ee000411940c180be168404185cd1d7a12245c480bd08aa13b42be408380be20342448b89017a171475382b91bc1017e060805f03fe01e6102811080bf03fc060801901b2498406585a107e23dfc2e6822f007a010c1e3805f171202f404181bd0a06148c03c40838196036493085a107e203047bf8019045e02a42e6803d00be2e2405e80c30086011c02c81a30b19017e06085a10b9a010c023803d01b2498405480191efe08bc2e480ff01960fc43488253258a017c0418bd70179020e061808300b1017e2d085cd0b92094c06080471efe03fc2c2819b1c3e02f402f819725c60c6c1b74059847a016454340ff8b4203761b487130221030606080dd0c6601a2060c0c1028a0522071c33f006d030607f80dd018216042c1814f01b2498406583f10b8a038c08681a9071e222a0a7c0dd01b2030431992610b4217340a2855f03ae3ccc13b871a828b) (ReplayFast.packedGroup 6 0x38e36480a9006a030c08a80e30d9a26f432b89c2822b16542cc8a6c81c7011c17780c30d96490c36480a923361e7407183d9143a415452740e3874a030e01a811701371b2c28e9243008e03c436480a901d21b3435d86ad0136038c3198f7f224a0fc408783af1fe612cc3ca879d0f42030c08a89b1109a290208ac3db1b32343c64285450ba6466c4d940c3947226e452680c314c1026e921861b013628e44dc8a6107b60bbc61e409b839611fc32a8a290136294a071ca7914c627145218a550b320bbc1ec403581e21b2405480e90d961ab401a80e30a3a0fc40848a4314aa27f4531810787b61ab42a280ff0846041c68641098e260112071c0350d96011c36480a90d9a038c53189c5148629bc52a82ef0b2a0f644fe40e381c61b2c92180470d9202a407486cd0d761ab433c92c10a3a0e943268d3308464a8c08d83db022a321468889b90212296a08dc9b114760bbc2a3411587b603fc6c38c85149e26cc084c5db076a0bbc7a740e3808e1b2405486cd0d9602dc50d89af143a288c177859501670f641d240358d961b240748035016e1a1c28e89e7073e0fc423f84911a0d00d6365800d006a04ba049c6cb021900d601a80e90d9202a407180b30cc2250a01ac65d01e2024c01a8a5a81271b24054865d01e2042452781170a3e186c04941098d9202a407480b38a8a07b408b4047801a011c07d80b3001a011c07d897d0d96260402680f10d9202a43568109263a07e430985cd12e2024e1d780928213011c006808c808f00340848115008e263a08ac00d04c20426006897d01e203a43568713131e262c36480a9001a1ab4389898f0b2a1b2c4c084950d9a257c35d86791d2e25a417984430749036e06d89c281f319e4022868f008a04e408440e98d963e2a073c51b1efa130a063c1671cb1030e2cc8ef6803b1b2400e402d8222007c004800d123623bc1bc802d017a04e447380c3121e0d8c1c488f50cb6245c2d086c7240e04ec5ab848d16c5030e00488a5001a246c488855706c623d2016c36900121cd4334800d005a01ec00f8001006e23bc48880ad11ce0de483f880510061dd43e18393059e1a7c23a857f0cce13f491b8ddd12050266496838b071a307204bc6430221022628e8f110a4901862ea85dc808f003402290da8077068c1b04029807600a485a8061008e0efc06140618076126c014800d1abe01847438dab25f2113c0374061a16a18cc8c38047a63215b40d289d8807700ec023801f01ce490201dc03b0c660b8a01dc047008a461c21a9325008e007c24686990cf60114054800d247e000401d4047808e1d0c1e08045001a2acc06390fb1c66117a023c3c10052007c023845908be0184264912d1b650186359929f0d22015e5c186ec808f00341e08045003e040c1b7912d093a43ea014c00d022a0114356929f00521b2436680a90d96007c006923f00770134097803b01fe016a014c6ad230e17242e3929f008a0034014846101310116023800d255a430c02283c1012e4ab408d80e8808b011c00692ad21860b4c2d091250b9a37e4022911308660c9435780ae808f16840068047224a0442023c679151219e400692ad21860b4c2d0813100ae011c09980610b8a37e4717886101f23f049618125016a3afc134815903360222099ce950221015e00692ad2186039433c92ad0b4218cc74a9125262e049402b8e2f08a21ccc0d280888263007c28e4125a24a351498b4123801a04da087c009026d035606a801f0c6636c429240678eaa1eb40af80671d210436184812e821701540c484c4806f0cfc1a18036821319e402b41078dc6193204fc09f003e061a081d0c3007103fe2a28d3109321b0c1ed850514d503be32e80fa81c7003402640c980d2263a063c4e709d502ee0fc8110815b22940d989108157180c07d40a78d82141c52340a583361ba2032cd61015613cc02983c101d63b9403240a38aca0286833909081333a7c1b7409589fe029203ec0130e92014c1e087da80f7003405e407987b6341a03bc001117101d600090a2807300e421a4033846600ca039c00112e501c600091a480db000485e40698002412a02fc0012021016e000870a80b300048e2405782063a4a026c0012339012e07d83090012038c48c404380862594000804a8087002447980010085012e19d899c80870cfc4ce403186ee29f200bc00d006215745938f69002e0274850810500b5005e4158017001a0dba00bc0170d6e0f9200bc04300621b2415a855d0096005c2298094802f012c018855d164e1b2400b404b80621b242ae8c1f0a79010e018855d09c22d342ae8031164e2fcc037814b03764d5c021859f0b8e18bc0724043806215745938f6900b500c602b804b037600c4021848e806301340378f55001a012c0dd855d17ae434c018404d80960134099855d17b23bfa02bc55d16562f54378404d8096157402690d300ae1abc97a805903421bc202cc04b0086013202bc68116550136026804b00ae2c5c5ef4057964a15743578539001a10d4028c2970a361552026c04d0d5e062c97a404d8aba1bbc0d0855d0a7a012c0268b0f085e3bfa026c55d17ae07f2025c19b0aba06bc37740438aba04cc8698680808301044924039802610ea018cbdf161600c40cb88448063157441a855d17be06843788f690d2a1a4404e801f0792)))) (q (q (ReplayFast.packedGroup 6 0x18cc0164007800202bc00b8013000e0ee200bc01700020e1405740198cca045200bc007002e008470f80190ddd00860d1805b000202bc00390b5002e003401080f90cf20e540738441028e1abc356802f051202a432681350846069c08b808b0b2a00e40148723137203fc4d84039809a03fc4c04029811601040f282ef128a0f644a04021822603c2003c001013900160028001015d00161b28017000a2e3c0038019805e00a40c14007800a2e3c00c86b501ca1a7c00382690b92060a003c0a501ca42d400380190d6e1884182830306ce09d40108b3101f90086006885d00522fe200cc005171e00641468057070a00ea00cc0e52236003400c80f70115006600c8005171e0d9c04280210072117202bc3850ddd001e0028b8f08dd00160008005216a039c02b823506060e143f0800680af001407380f106ca005c0178029021500161b280d1000a0e1434a80570de21ac40d1836105c6033c7478274819f0e1434a86f100ae1ac40d1836105c6005c01780290d5e00140068289026a09d2002c385002e034434a80570de21abc017856b0052060c0028d4509920f7406740d1a58604640c180e522360474146816a819f1abc261802e815f027408980f10cf2005c00681db095e0ff4057802f06de033c3f68f2f01a213140ca81b90a49033e04e811301e212bc00b912d006a02ba04ec11301e20274072801705c24b0c5c48119015e1abc35686cb005e4b0406782ad021a130a08cc0170919044e089800d0cb6045604c891e82270394321810a821b149426184c9029a09c204ec0e5013a022c073810682130bc417789a081cf42d469992c10b5e08d204ed0b50c66446c11a4045806e23a200bc01f0116041c33c810d003e022c022809d023e02a42ca836d001a18ac084801700b625dc5018287118226a424c89cb05de465c0af83730ed20d52022c679002e01145e180e7072a04f41ad865081cf005c073410d891215946199090808b00d4022801f0771042e32b808a8213007c331808a81cf0fe4356864d01ce01ba083c65701e103de331808281e300044e180370676245c004899681d3185c08b40e381f6023406bc6610131033e2288ed48193127402d40c38cee0b8c6f440b98a8602de2fe805a81670fbc71691e6814714e402d409b86da022c3328099800243c2049c8c525f5023e28081168117050400480c8810f088c08b407d802e016a031c02100c501e614b927280eb310c1f84069951e08d2019c0330231019e28d810a80a70d94081807d0782014c075812680b7016c0048037121d01461da8116809f0c848c2404986d2025a022c489014500f63848d2f143100d6017800d006a00f44bb8045131e007c32f80fa808b00d40068087007b00d4022802f1786003405c801f001a0444006800f011900d601a8045009e01741d7802f002e00f400f86cb24861b24054812300a20db41b2804901a612dc3ca80671396197c4ef406780ce01d2028c03d006a00bc00f81aa809f00bc01a801f007a03940fc81aa8093232446e88c101ee3cd445f403d80de00bc01a8045003e005c36486ad001a0124067863b1cb200f4027864f1c921b8c0de88e2809f0ab46fc4049805e00d402481bd0dca003c36486cb07e2007c05482e7022e024c1ed8098809300bc01a8045002e1ab43278eb5009235142e68fdd0aca1bc2024c6cb021a00bc0de8045006a3ad4211802f002e1b2405481230b1a150c024804f022d01263d187af0e1201d201ac02f0d96014401a8489053100d601780170d961b2402280510d5a19e432692a30d9a4b046998035248602a409183a502ee0f241ed8c791aee33cc2ed879521da012433189a880a300ac36581230d9202a41d28d4d011e00d401783f100f20f6c006836d0016034c5da805115ae33c41da806880f314048bf4049937a012451d40458d9a1b240548045022a00bc00b86cb2486048c03c808b0016034c82583a5002e0ed43ab86570f2a43b44e1408b808a060a03cc00d13190116022802f003e011e00680fa808b198402286550d9a00344e1899712a6003c19e8916808b027c017c045005e01e4294804701e21b2405480e90d9a1b2c35d86ad135e26c406d84950b3219544e2801313420bc47a783af224a195c4de407981e21b3402289a900f2197c4e240798d9a26a433189bd0d5a1c4c084913a808b0cec02340358d960034097402f808e03c436480a901d21b3436586bb0d5a490c01a802f1436280c089811b0cb229040848120805f00d436480a901d21b3435d802f135e26e44d989a90a8a022c4d2402f806a00bc02286631409011636480a9005e16542d98079008e0bbc059402f80f200d4365924301d200bc50e8a231402151436480a90d961aec4f3839f01fe366451784230f4a28a495687c1205628aa017c079006a03c436480a90d5a00bc5278117140a11dc1ed8f310c26186c98e8a55008a026a017c04700f2151417780350d96490c36480a901d21aec05b80c30b32284c4fd802f03f5030e2a283d901ae397205bc0790d9202a407486cb0a3a0fc4083811680f3011c01a86cb248603c436480a901d21aec35680b7140e030c2ca859914b62984084851d07e227c424582b100f1030e177910b1e9d00d636580470d9202a407486cd0d7600d4061812501c6296c32b8a60824b490c50d811b0225) (ReplayFast.packedGroup 6 0xd944e7804301622684002808b00a227845e781430cae03c400380b90f19008e002805f00550056008804680270d8c08a400786ca27444f089cf008606cc0178038800b008c00080130076001402980f10cb60262002c013004a00c40028389179e00ec0848015003e00dc01a803d0b423f1c1f680a9005a3dfc3199125021e077c927806900c20ebc00384231e321ff43d78f5900d900f67ce806a806b03c486e865b006900ee018800f001201da01ac93f125225142e888a88063004402540238006004a00ac015003b0dac007401586da0c2402080e280270054078865b003a008c00980970229004e002807b00020da4492893f128225144ac801315f1008e00a80f10cb6004402f8954803b0054078865b0022007c01f8954802b00442d08063012228ac5218495003a008c01a85cd00b6042c2a780150cd2409c3fe87af0a5a108c22f803b249d00560088063012228ac521801d0046016c085854f0b421934211803d0022018c0488a2b14860074011805b0216153c35f87b310061b7c3d88799092a005404784b4802b004401889df06ce0d8c00a405b801a018c04880e2806b004403180911456290c00e8023075e023c6ba87950f5a016c211807f007a42342a18a7d006a028202dc0110122290c1d78a2b011e35d43ca8d3900c600740118eb50cd2409c06680e28047168403e80ab00ea042c75a8653011e0ebc1de83c50d7e19a46ba87951a721b6c36e85430146019401182890062277a00ec0110122290c51580630b42298c141801d01563ad4329866904f601d41d783bd078a35d404a879514fa03343aa871d001e02a436180bd1afe150c02d80a302ba019474880230512277a03ac0ab0b42194c2e6845f15b200ee1b38de0803b00ec008809114c6290c2a282831456168428e809d075e171c2e680750c76040c3de857908ea033c043808504be007201dc01101220a0c51585a10a3a02741d785c7007601d42488086813b298c52185451aea1e54081812081231684002801f1f16147403b80090c66449408e8dcd021e0ebc059804d012202740424091803e0014055806501210276073812922ea031c692408581ce04a4686407780020342031c5a101ba017e008803f86d203ea008c68700220db41b580e2802319840088099007d014e03180e4807f1a1c007800900a50046008803986d2003a008c03f00220c2408c40118cba022c1b283090caa03c401c8077092e0004038805f00422f3c082851f01a602a41d7801080ef168482380ab0ca60a14042809d0a8201dc0114085814a02bc0328022807f0c2432e808b01b200fa03cc541015d01760458005001a03ba023c005008d015e4b4800123d500fe002800d023500961b3803f00020174012833b003e02d2012c001010a2494012866713510096019803f0612000402e80850f6a22e44dc81b3000a271c08880b5135e04748af84a7004a036c03c863f00ae02ba05ac9250cca022a042c33b007d017602e811f007d017606b803e80a700dc19a403f86c6003a019c00301fa00cc00c808a806700cc28b806e80673b0c0378f07077e037c0198e2f01da0442019c033007e01bc28b80ed058a038201fc03f1e2201ba01fc033007e01bc28b80ed1e0e2a8408883bf25ae0fb201fc03301fe01bc28b8f07077e037c075803f030e126c773917b058a359427c8647022e021201fc0ed00dd00ce079836701e602d4000849b00a603ac78383bf007e1684011914b0c160a248a786ab00663dfc062403f81e203cc02980ed007e0302029c0b5033e06941b1812d01ea0f1c02e8edd1d6d00fe07980b516aa0f040808ebd1afa01747528053007e124489340f3800603cc004806f1b160dba079c0ff01e6048c77383150c8d03ce07980eb1ee1048e00080b51d4a1724068863a824302a436180bd1afd047e18480fa823703ec08cc65f0105005e00b8082822f008c1448b0d0ca5044e0008924814b01dc05280ae82071eb469c85a714c6290c08184230c9a1c7433488ed14f9043601b891b001201c2085c9590cc229f2081ca631a62290a07fcd8b00dd03f63dc806e8123024405140f981921312074c0a901d2022a073d129107a299a072c0ab015e068c05140d1806e00b202dc0ab00b5033e1fa8116818f0ffc08b40bd87b6045a058c50b022d016e29e805a815f14fc02d40ab885e016a052c43100b502760b6805a811b157c02d40858ad2016a03cc17100b501de254805a80cb12ac02d40638946016a00dc01b00f1015e1b28102808b146c032401b8036018a019c033016100ee2d080c680534cfc014806e801f00ec07d865d0116197c4bb808d001e011201dc005133602740528077123e1994333808b12ee007c0268057010a1e3401d4085822e013427e91590a0a08444c0407780ee25dc331808480ef00144cd809d014a02ac383836500ed02ae002899b013a029402680570002257c81887fd0ece0d944b4812b00ed0276078809d0155029645880a506da0232052c0a501161994005891e814b001405e88b080ef01dc02d409d8cb6195c48f8085812e022a03bc17512d20ddc4c286471301015e2a185490a9a016c2fe89808083001405e403b8002257a01cc309026d00be0698d948053146c6b34021867601da00bc0091205004e0d988a8800f237c6538310800b00dc0008005000e)) (q (ReplayFast.packedGroup 4 0xc019890b130a2292008c003019202bc005c0ab020d001e24c899b12d222c44af854f0461000e0088003006e001402580490116198c00b4005806e00143338016800b00dc47380090229000e011800f0026002c003834d002a00045e78003000a022c32b80f1009a04dc02c836d00a200849588081201a1e5406d812f1a722cfc05b402386d2002a009c0150219002e001800700460054002808b0cae03c4332893f12b2484c4a280510016479c05485950d7a004c0128aeb1e9e250424980b7015e150c0ae8001069a2484492809303210096179811280271af424b85491fca3d3c8c58795069e02fa005c42322e602aa001c007069a008c00a80050116195c0788665000624fc4ac8fc71a9e108c055800b09fa347a005c497011601441a6865701e2199400580a90b2a1af46c08f4f02be0bc4007836b1151002e7ce80c280070014045865701e2008c003870f00060da4054800f05e2004c09b859500a2002a009c4fd07ae140a005c327025d001e0118015000a022c32b80f1000e002c3878365000602a40748711139e27442ca80cb017a19a4028808f1aea1f3c2ef400b800a022c33280131251001e00a800501161994003893f12b2484c494894500a200944a084951aea15343ca80011a721e84492804f1bcd001e000800b002a) (q (ReplayFast.packedGroup 3 0x40028029000d002600080070006002404f8007800a0da400280010092046c0028001000600cc99f836900aa4c6c05d8088800b001400680068013011403740058002000c002803301c60354088400786d60022000c001003a026c000c05d0012022c000805706ca0062000c00300660174004812f00e200041a68bcf0016001c4c280208017000402e834d179e0024038808b001e000c064806f197a037c03c805d0012022c00580f6801f000c019812f009a379c3fe87670cc6003c04192b702ba0042004c00300660004053806f006e00241b180ed00e6246c47a80270026032407c91fb09fa02b466c89108027) (ReplayFast.packedGroup 1 0x28369000a0db400580030002001400485a1000e007c00d806f0a36019c1428653161a023439f400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33522 : (runProg 6 (evenMask 217) (s33522,get4 s33522 0) p33522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h79 h94 h96 h100 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s33522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R (R Z5715 u60 60) u124 124),Z908,Z908⟩,⟨Z1825,Z7309,Z1825,Z1825⟩,Z2657⟩,⟨⟨Z291,Z4876,Z291,Z291⟩,⟨Z1044,Z6715,Z1044,Z1044⟩,⟨Z2049,Z7612,Z2049,Z2049⟩,(R (R Z2874 u87 87) u103 103)⟩,⟨⟨Z503,Z5145,Z503,Z503⟩,⟨(R u121 Z1277 121),Z6876,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z7820,Z2244,Z2244⟩,Z3351⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5388 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u79 Z1591 79),Z7048,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2485,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z5774,Z942,Z942⟩,⟨Z1844,Z7441,Z1844,Z1844⟩,Z2678⟩,⟨⟨(R u7 Z339 7),(R (R Z4903 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u54 Z1086 54),Z6760,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2119 121),Z7697,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z543 u67 67),Z5208,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1347 28),Z6897,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2291 u124 124),Z7844,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3425⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5429 u60 60) u124 124),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1695 65),Z7137,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2538 121),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R (R Z5812 u60 60) u124 124),Z976,Z976⟩,⟨Z1928,Z7494,Z1928,Z1928⟩,(R u54 Z2722 54)⟩,⟨⟨(R u65 Z430 65),(R (R Z5010 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),Z6807,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z7727,Z2177,Z2177⟩,(R u57 Z3031 57)⟩,⟨⟨Z576,(R (R Z5283 u60 60) u124 124),Z576,Z576⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6938,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2347 u125 125),Z3491⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5501 u60 60) u124 124),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1755,Z7169,Z1755,Z1755⟩,Z2590,Z3760⟩⟩,⟨⟨⟨Z166,Z4825,Z166,Z166⟩,⟨Z1000,(R (R Z5848 u60 60) u124 124),Z1000,Z1000⟩,⟨(R (R Z1976 u110 110) u118 118),Z7557,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z473,Z5062,Z473,Z473⟩,⟨Z1221,Z6852,Z1221,Z1221⟩,⟨Z2219,Z7791,Z2219,Z2219⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z625 u15 15),Z5326,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1499 u125 125),Z7001,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2433,Z3570⟩,⟨⟨Z877,(R (R Z5586 u60 60) u124 124),Z877,Z877⟩,⟨Z1788,Z7261,Z1788,Z1788⟩,Z2635,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4115 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z912,Z5739,Z912,Z912⟩,⟨Z1829,Z7362,Z1829,Z1829⟩,Z2661⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4884,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1067,Z6720,Z1067,Z1067⟩,⟨Z2070,Z7639,Z2070,Z2070⟩,(R u54 Z2881 54)⟩,⟨⟨(R Z518 u15 15),Z5160,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1288,Z6884,Z1288,Z1288⟩,⟨Z2251,Z7824,Z2251,Z2251⟩,Z3359⟩,⟨⟨Z683,Z5403,Z683,Z683⟩,⟨(R (R Z1601 u87 87) u96 96),Z7059,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R (R Z2501 u110 110) u128 128),Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z952,(R (R Z5784 u60 60) u124 124),Z952,Z952⟩,⟨Z1894,Z7458,Z1894,Z1894⟩,(R Z2690 u60 60)⟩,⟨⟨(R u7 Z343 7),(R (R Z4935 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z6779,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7703,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z552 28),(R (R Z5233 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1381,Z6903,Z1381,Z1381⟩,⟨Z2295,Z7851,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5462 u60 60) u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1703 65),Z7142,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2547 121),Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5817,Z980,Z980⟩,⟨(R u54 Z1936 54),Z7510,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2761⟩,⟨⟨Z450,(R (R Z5027 u60 60) u124 124),Z450,Z450⟩,⟨(R u7 Z1146 7),Z6814,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7772,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3055 121)⟩,⟨⟨Z583,Z5300,Z583,Z583⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6950,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2404,Z3501⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5530 u60 60) u100 100) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z7198,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2608 u118 118) u122 122),Z3776⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z4847 u60 60) u100 100) u124 124),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1008,(R (R Z5855 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u7 Z1987 7),Z7581,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825⟩,⟨⟨Z480,(R (R Z5086 u60 60) u124 124),Z480,Z480⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z6856,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2223,Z7796,Z2223,Z2223⟩,Z3257⟩,⟨⟨Z635,(R (R Z5338 u60 60) u124 124),Z635,Z635⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7007,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u79 Z2440 79),Z3593⟩,⟨⟨Z887,(R Z5673 u100 100),Z887,Z887⟩,⟨Z1805,Z7283,Z1805,Z1805⟩,Z2640,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4685 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z5747,Z916,Z916⟩,⟨Z1833,Z7375,Z1833,Z1833⟩,Z2665⟩,⟨⟨(R u7 Z305 7),Z4890,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1074 u69 69),Z6733,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7658,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z2910⟩,⟨⟨Z523,(R (R Z5176 u60 60) u124 124),Z523,Z523⟩,⟨(R (R Z1313 u30 30) u58 58),Z6888,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2260,Z7829,Z2260,Z2260⟩,Z3382⟩,⟨⟨(R u94 Z692 94),Z5407,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7068,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2506 u110 110) u128 128),Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u67 67),Z5793,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1914,Z7466,Z1914,Z1914⟩,Z2699⟩,⟨⟨(R u1 Z392 1),(R (R Z4950 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1110 94),Z6786,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2145,Z7708,Z2145,Z2145⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z558 28),(R Z5255 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1389 u92 92),Z6919,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2320 u46 46) u61 61),Z3452⟩,⟨⟨Z771,(R (R Z5479 u60 60) u124 124),Z771,Z771⟩,⟨Z1723,Z7154,Z1723,Z1723⟩,Z2556,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4797 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5830 u60 60) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1951,Z7520,Z1951,Z1951⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z457,(R (R Z5040 u60 60) u124 124),Z457,Z457⟩,⟨(R u32 Z1184 32),Z6831,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2196,Z7777,Z2196,Z2196⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z593 u92 92),Z5307,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,Z6975,Z1461,Z1461⟩,Z2418,Z3519⟩,⟨⟨(R u65 Z847 65),(R (R Z5557 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z7206,Z1763,Z1763⟩,Z2613,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4857 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5862 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),Z7598,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2836⟩,⟨⟨Z485,Z5101,Z485,Z485⟩,⟨(R u57 Z1242 57),Z6863,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z7801,Z2236,Z2236⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z644,(R (R (R Z5361 u60 60) u100 100) u124 124),Z644,Z644⟩,⟨Z1553,Z7018,Z1553,Z1553⟩,Z2454,Z3613⟩,⟨⟨Z894,(R (R (R Z5691 u60 60) u100 100) u124 124),Z894,Z894⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7293,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2645,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5758,Z935,Z935⟩,⟨Z1837,Z7414,Z1837,Z1837⟩,Z2670⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4896 u60 60) u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1079,Z6744,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z7669,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨(R u79 Z531 79),(R (R Z5190 u60 60) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u94 Z1331 94),Z6893,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2275,Z7834,Z2275,Z2275⟩,Z3388⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5415 u60 60) u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1672 1),Z7075,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2518 57),Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4766 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R (R Z5800 u60 60) u124 124),Z971,Z971⟩,⟨(R Z1922 u69 69),Z7479,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u65 Z421 65),(R (R Z4964 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1119 94),Z6794,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7714,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z564,Z5265,Z564,Z564⟩,⟨Z1393,Z6928,Z1393,Z1393⟩,(R (R Z2342 u110 110) u125 125),Z3469⟩,⟨⟨(R u79 Z785 79),(R (R Z5492 u60 60) u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1735,Z7159,Z1735,Z1735⟩,Z2576,Z3756⟩⟩,⟨⟨⟨Z162,(R (R Z4811 u60 60) u124 124),Z162,Z162⟩,⟨Z989,(R (R Z5837 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1971 u110 110) u118 118),Z7544,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z462,(R (R Z5049 u60 60) u124 124),Z462,Z462⟩,⟨(R u32 Z1196 32),Z6837,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2212,Z7783,Z2212,Z2212⟩,Z3231⟩,⟨⟨(R Z597 u92 92),(R (R Z5312 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6983,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2426 u15 15),Z3563⟩,⟨⟨(R u65 Z854 65),Z5576,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z7239,Z1771,Z1771⟩,Z2623,Z3799⟩⟩,⟨⟨⟨Z267,Z4868,Z267,Z267⟩,⟨(R Z1022 u92 92),(R (R Z5869 u60 60) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2042,Z7605,Z2042,Z2042⟩,Z2853⟩,⟨⟨Z489,(R Z5127 u100 100),Z489,Z489⟩,⟨(R u121 Z1270 121),Z6867,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z7812,Z2240,Z2240⟩,Z3319⟩,⟨⟨Z654,Z5374,Z654,Z654⟩,⟨(R u32 Z1560 32),Z7037,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2475 u46 46) u64 64),Z3635⟩,⟨⟨Z903,(R Z5702 u100 100),Z903,Z903⟩,⟨Z1821,Z7298,Z1821,Z1821⟩,Z2649,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R Z5723 u60 60) u124 124),Z909,Z909⟩,⟨Z1826,Z7337,Z1826,Z1826⟩,Z2658⟩,⟨⟨Z292,(R (R Z4881 u60 60) u124 124),Z292,Z292⟩,⟨Z1046,Z6716,Z1046,Z1046⟩,⟨Z2052,Z7613,Z2052,Z2052⟩,(R (R Z2876 u87 87) u103 103)⟩,⟨⟨(R Z514 u15 15),(R (R Z5146 u60 60) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1279 121),Z6878,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,Z7821,Z2246,Z2246⟩,Z3353⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5395 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1592,Z7049,Z1592,Z1592⟩,Z2487,Z3651⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4742,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z943,(R (R Z5777 u60 60) u124 124),Z943,Z943⟩,⟨Z1871,Z7453,Z1871,Z1871⟩,Z2679⟩,⟨⟨(R u7 Z340 7),Z4914,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z6762,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z7698,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z546,Z5211,Z546,Z546⟩,⟨(R u28 Z1349 28),Z6898,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7846,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3427⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5445 u100 100),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1698 65),Z7138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2541 121),Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,(R (R Z5814 u60 60) u124 124),Z977,Z977⟩,⟨(R u54 Z1930 54),Z7497,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u54 Z2729 54)⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z6810,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7732,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨Z577,(R (R Z5290 u60 60) u124 124),Z577,Z577⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6939,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2401,Z3495⟩,⟨⟨Z811,(R (R Z5504 u60 60) u124 124),Z811,Z811⟩,⟨Z1756,Z7173,Z1756,Z1756⟩,Z2596,Z3762⟩⟩,⟨⟨⟨Z181,(R Z4839 u100 100),Z181,Z181⟩,⟨Z1002,(R (R Z5850 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u7 Z1981 7),Z7561,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z476,Z5064,Z476,Z476⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z6853,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2220,Z7792,Z2220,Z2220⟩,Z3254⟩,⟨⟨(R u79 Z626 79),Z5330,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7004,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u79 Z2434 79),Z3586⟩,⟨⟨Z879,(R Z5655 u100 100),Z879,Z879⟩,⟨Z1789,Z7263,Z1789,Z1789⟩,Z2636,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4183 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,Z5740,Z913,Z913⟩,⟨Z1830,Z7366,Z1830,Z1830⟩,Z2662⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4886,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6724,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2077 u100 100) u103 103),Z7641,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z2885⟩,⟨⟨(R Z519 u15 15),(R (R Z5163 u60 60) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 Z1290 28),Z6885,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2253,Z7825,Z2253,Z2253⟩,Z3372⟩,⟨⟨(R u94 Z684 94),Z5404,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7060,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2503 u110 110) u128 128),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4747,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5786 u60 60) u124 124),Z958,Z958⟩,⟨Z1902,Z7459,Z1902,Z1902⟩,(R Z2691 u60 60)⟩,⟨⟨(R u7 Z344 7),(R Z4940 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1104 94),Z6782,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2128 121),Z7704,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u28 Z554 28),Z5234,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,Z6905,Z1384,Z1384⟩,Z2310,Z3443⟩,⟨⟨(R u79 Z754 79),Z5466,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1704 65),Z7143,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2548 121),Z3732⟩⟩,⟨⟨⟨Z87,(R Z4787 u100 100),Z87,Z87⟩,⟨(R u28 Z981 28),Z5820,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,Z7513,Z1937,Z1937⟩,Z2764⟩,⟨⟨Z452,(R (R Z5034 u60 60) u124 124),Z452,Z452⟩,⟨(R u7 Z1148 7),Z6816,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7773,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z3056 121)⟩,⟨⟨Z585,(R (R Z5301 u60 60) u124 124),Z585,Z585⟩,⟨(R (R u28 Z1418 28) u60 60),Z6955,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2406,Z3503⟩,⟨⟨(R u65 Z840 65),(R (R Z5540 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),Z7202,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2610 u122 122),Z3778⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4848 u100 100),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1009,Z5857,Z1009,Z1009⟩,⟨(R u7 Z1992 7),Z7584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2826⟩,⟨⟨Z481,Z5088,Z481,Z481⟩,⟨(R (R Z1234 u72 72) u96 96),Z6858,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2224,Z7797,Z2224,Z2224⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u79 Z637 79),Z5339,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7008,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u79 Z2443 79),Z3595⟩,⟨⟨Z888,(R Z5675 u100 100),Z888,Z888⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z7287,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2642,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4721 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5748 u60 60) u124 124),Z917,Z917⟩,⟨Z1834,Z7392,Z1834,Z1834⟩,Z2666⟩,⟨⟨(R u7 Z306 7),Z4891,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6739,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2083,Z7659,Z2083,Z2083⟩,Z2911⟩,⟨⟨(R u79 Z525 79),(R (R Z5181 u60 60) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u94 Z1319 94),Z6889,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2267 u60 60),Z7830,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3384⟩,⟨⟨(R u94 Z695 94),(R (R Z5410 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7069,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2507,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4756 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z968 u67 67) u87 87),(R (R Z5794 u60 60) u124 124),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7469,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2705⟩,⟨⟨(R u1 Z398 1),Z4952,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1113 94),Z6788,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7710,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1390 u92 92),Z6923,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2332,Z3454⟩,⟨⟨(R u32 Z774 32),(R (R Z5486 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1724,Z7155,Z1724,Z1724⟩,Z2560,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4798,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R Z5833 u60 60) u124 124),Z986,Z986⟩,⟨Z1954,Z7531,Z1954,Z1954⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨(R u32 Z1191 32),Z6832,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,Z7778,Z2198,Z2198⟩,(R u121 Z3060 121)⟩,⟨⟨Z594,(R (R Z5308 u60 60) u124 124),Z594,Z594⟩,⟨(R (R Z1469 u30 30) u61 61),Z6977,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2423 u15 15),Z3521⟩,⟨⟨(R u65 Z849 65),(R (R Z5564 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z7223,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2617,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5864 u60 60) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1997 7),Z7601,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2843⟩,⟨⟨Z486,Z5108,Z486,Z486⟩,⟨(R u57 Z1248 57),Z6864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z7802,Z2237,Z2237⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z650 u69 69),Z5366,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 Z1554 32),Z7019,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2459,Z3615⟩,⟨⟨Z897,(R Z5695 u100 100),Z897,Z897⟩,⟨(R (R Z1817 u67 67) u103 103),Z7294,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2646,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4734,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R (R Z5759 u60 60) u124 124),Z938,Z938⟩,⟨Z1838,Z7436,Z1838,Z1838⟩,Z2672⟩,⟨⟨(R u7 Z335 7),Z4898,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1080 54),Z6749,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2112 121),Z7672,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨(R u79 Z532 79),(R (R Z5192 u60 60) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6894,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2281,Z7837,Z2281,Z2281⟩,Z3415⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5417 u60 60) u124 124),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1689 65),Z7078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2521 57),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4769,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),(R (R Z5805 u60 60) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7483,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z4977 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),Z6795,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2164,Z7715,Z2164,Z2164⟩,Z3018⟩,⟨⟨(R u28 Z565 28),(R (R Z5266 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6932,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2344 u110 110) u125 125),Z3470⟩,⟨⟨(R u79 Z788 79),Z5495,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1743,Z7163,Z1743,Z1743⟩,(R u54 Z2579 54),Z3757⟩⟩,⟨⟨⟨Z163,Z4812,Z163,Z163⟩,⟨(R u28 Z990 28),(R (R Z5841 u60 60) u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1973 u118 118),Z7546,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨Z467,(R (R Z5052 u60 60) u124 124),Z467,Z467⟩,⟨(R u32 Z1197 32),Z6848,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2213,Z7787,Z2213,Z2213⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z598 u92 92),Z5320,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u94 Z1475 94),Z6985,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2428,Z3564⟩,⟨⟨(R u65 Z856 65),(R (R Z5579 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z7246,Z1773,Z1773⟩,Z2626,Z3800⟩⟩,⟨⟨⟨Z268,Z4869,Z268,Z268⟩,⟨Z1023,(R (R Z5871 u60 60) u124 124),Z1023,Z1023⟩,⟨Z2043,Z7607,Z2043,Z2043⟩,Z2856⟩,⟨⟨Z491,(R Z5129 u100 100),Z491,Z491⟩,⟨(R u121 Z1271 121),Z6868,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z7813,Z2241,Z2241⟩,Z3323⟩,⟨⟨Z657,Z5375,Z657,Z657⟩,⟨(R u32 Z1562 32),Z7038,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R (R Z2477 u46 46) u64 64),Z3642⟩,⟨⟨Z904,(R (R (R Z5703 u60 60) u100 100) u124 124),Z904,Z904⟩,⟨Z1822,Z7299,Z1822,Z1822⟩,Z2651,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,(R (R Z5730 u60 60) u124 124),Z910,Z910⟩,⟨Z1827,Z7346,Z1827,Z1827⟩,Z2659⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4882,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1056,Z6717,Z1056,Z1056⟩,⟨Z2053,Z7614,Z2053,Z2053⟩,(R (R Z2877 u87 87) u103 103)⟩,⟨⟨(R Z515 u15 15),Z5150,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1280 121),Z6879,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z7822,Z2247,Z2247⟩,Z3355⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5396,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),Z7054,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2489,Z3653⟩⟩,⟨⟨⟨Z35,Z4744,Z35,Z35⟩,⟨Z945,Z5778,Z945,Z945⟩,⟨Z1879,Z7454,Z1879,Z1879⟩,Z2682⟩,⟨⟨(R u7 Z341 7),(R (R Z4919 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u54 Z1089 54),Z6764,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2123 121),Z7701,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 Z549 28),(R (R Z5220 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,Z6899,Z1358,Z1358⟩,⟨(R (R Z2293 u100 100) u124 124),Z7849,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3428⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1700 65),Z7140,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2542 121),Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4777,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z978 28),Z5815,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1931,Z7499,Z1931,Z1931⟩,Z2735⟩,⟨⟨Z436,Z5017,Z436,Z436⟩,⟨(R u7 Z1143 7),Z6811,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7769,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨Z579,(R (R Z5296 u60 60) u124 124),Z579,Z579⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6942,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2402,Z3498⟩,⟨⟨(R u1 Z814 1),(R (R Z5506 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z7184,Z1757,Z1757⟩,Z2602,Z3763⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z4842 u100 100),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1003,Z5851,Z1003,Z1003⟩,⟨(R u7 Z1984 7),Z7563,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨Z477,Z5070,Z477,Z477⟩,⟨(R (R Z1231 u72 72) u87 87),Z6854,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2221,Z7793,Z2221,Z2221⟩,Z3255⟩,⟨⟨(R u79 Z629 79),Z5333,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7005,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u79 Z2437 79),Z3589⟩,⟨⟨Z882,(R (R (R Z5661 u60 60) u100 100) u124 124),Z882,Z882⟩,⟨Z1790,Z7268,Z1790,Z1790⟩,Z2637,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4305 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,(R (R Z5741 u60 60) u124 124),Z914,Z914⟩,⟨Z1831,Z7369,Z1831,Z1831⟩,Z2663⟩,⟨⟨(R Z298 u69 69),(R (R Z4887 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6731,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7652,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z2888⟩,⟨⟨(R u79 Z520 79),Z5164,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u28 Z1291 28),Z6886,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z7827,Z2255,Z2255⟩,Z3373⟩,⟨⟨(R u94 Z686 94),Z5405,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7061,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2504 u110 110) u128 128),Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4749 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z964 u67 67) u87 87),(R (R Z5788 u60 60) u124 124),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1903,Z7461,Z1903,Z1903⟩,Z2693⟩,⟨⟨Z387,Z4944,Z387,Z387⟩,⟨(R u94 Z1107 94),Z6784,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2131,Z7705,Z2131,Z2131⟩,(R u121 Z2955 121)⟩,⟨⟨Z555,(R Z5252 u100 100),Z555,Z555⟩,⟨Z1385,Z6906,Z1385,Z1385⟩,(R (R Z2316 u46 46) u61 61),Z3445⟩,⟨⟨Z758,Z5467,Z758,Z758⟩,⟨Z1706,Z7144,Z1706,Z1706⟩,(R u121 Z2550 121),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R Z5821 u60 60) u124 124),Z982,Z982⟩,⟨(R u54 Z1940 54),Z7515,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z453,Z5036,Z453,Z453⟩,⟨(R u7 Z1149 7),Z6818,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z7774,Z2189,Z2189⟩,(R u121 Z3057 121)⟩,⟨⟨Z587,Z5302,Z587,Z587⟩,⟨Z1447,Z6957,Z1447,Z1447⟩,Z2407,Z3505⟩,⟨⟨(R u65 Z843 65),Z5545,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z7203,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2611 u118 118) u122 122),Z3780⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z4852,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1012,(R (R Z5858 u60 60) u124 124),Z1012,Z1012⟩,⟨(R u7 Z1993 7),Z7586,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2827⟩,⟨⟨Z482,(R Z5090 u100 100),Z482,Z482⟩,⟨Z1235,Z6859,Z1235,Z1235⟩,⟨Z2225,Z7798,Z2225,Z2225⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u79 Z638 79),(R Z5353 u100 100),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7009,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u79 Z2446 79),Z3596⟩,⟨⟨Z891,(R (R (R Z5678 u60 60) u100 100) u124 124),Z891,Z891⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7289,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2643,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4723 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z5750 u60 60) u124 124),Z924,Z924⟩,⟨Z1835,Z7394,Z1835,Z1835⟩,Z2667⟩,⟨⟨(R u7 Z309 7),(R (R Z4892 u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z6741,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z7665,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2914⟩,⟨⟨(R u79 Z526 79),(R (R Z5185 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u94 Z1320 94),Z6890,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2269,Z7831,Z2269,Z2269⟩,Z3385⟩,⟨⟨(R Z700 u110 110),Z5412,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z7073,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2509 57),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5796,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7470,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u65 Z415 65),Z4960,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z6789,Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),Z7712,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z562 28),Z5262,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1391 u92 92),Z6924,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2336,Z3456⟩,⟨⟨(R u32 Z777 32),Z5488,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1726,Z7156,Z1726,Z1726⟩,(R u54 Z2566 54),Z3741⟩⟩,⟨⟨⟨Z141,Z4799,Z141,Z141⟩,⟨(R u28 Z987 28),(R (R Z5835 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,Z7535,Z1957,Z1957⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨Z460,(R (R Z5045 u60 60) u124 124),Z460,Z460⟩,⟨(R u32 Z1193 32),Z6834,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2207,Z7779,Z2207,Z2207⟩,(R Z3069 u124 124)⟩,⟨⟨(R Z595 u92 92),(R (R Z5310 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6978,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2424 u15 15),Z3545⟩,⟨⟨(R u65 Z851 65),(R (R Z5570 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z7225,Z1765,Z1765⟩,Z2619,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1020 u92 92),(R (R Z5866 u60 60) u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2030,Z7603,Z2030,Z2030⟩,Z2850⟩,⟨⟨Z487,(R (R Z5113 u60 60) u124 124),Z487,Z487⟩,⟨(R u121 Z1265 121),Z6865,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z7808,Z2238,Z2238⟩,Z3317⟩,⟨⟨Z652,Z5367,Z652,Z652⟩,⟨(R u32 Z1555 32),Z7031,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2461,Z3619⟩,⟨⟨Z899,(R (R (R Z5696 u60 60) u100 100) u124 124),Z899,Z899⟩,⟨Z1819,Z7295,Z1819,Z1819⟩,Z2647,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5766 u60 60) u124 124),Z940,Z940⟩,⟨Z1839,Z7437,Z1839,Z1839⟩,Z2673⟩,⟨⟨(R u7 Z336 7),(R (R Z4899 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z6755,Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z7682,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z535,(R Z5196 u100 100),Z535,Z535⟩,⟨Z1341,Z6895,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u124 124),Z7839,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3422⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5424,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1692 65),Z7103,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2522 57),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4770,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5806,Z973,Z973⟩,⟨Z1924,Z7490,Z1924,Z1924⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z4992 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),Z6799,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z7716,Z2166,Z2166⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z566 28),Z5271,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1396 28),Z6933,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2345 u110 110) u125 125),Z3488⟩,⟨⟨(R u79 Z791 79),(R (R Z5497 u60 60) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1744,Z7165,Z1744,Z1744⟩,(R Z2584 u58 58),Z3758⟩⟩,⟨⟨⟨Z164,Z4816,Z164,Z164⟩,⟨Z997,Z5842,Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),Z7548,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨Z469,(R (R Z5054 u60 60) u124 124),Z469,Z469⟩,⟨(R u32 Z1200 32),Z6849,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2214,Z7788,Z2214,Z2214⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z599,Z5321,Z599,Z599⟩,⟨(R u94 Z1478 94),Z6988,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2430,Z3566⟩,⟨⟨Z859,(R (R Z5582 u60 60) u124 124),Z859,Z859⟩,⟨Z1779,Z7257,Z1779,Z1779⟩,Z2632,Z3823⟩⟩,⟨⟨⟨Z269,(R (R Z4874 u60 60) u124 124),Z269,Z269⟩,⟨Z1032,(R (R Z5872 u60 60) u124 124),Z1032,Z1032⟩,⟨Z2044,Z7608,Z2044,Z2044⟩,Z2862⟩,⟨⟨Z492,(R Z5132 u100 100),Z492,Z492⟩,⟨(R u121 Z1274 121),Z6874,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z7815,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z663,(R (R Z5380 u60 60) u124 124),Z663,Z663⟩,⟨Z1566,Z7044,Z1566,Z1566⟩,(R (R Z2478 u46 46) u64 64),Z3645⟩,⟨⟨Z905,(R (R (R Z5705 u60 60) u100 100) u124 124),Z905,Z905⟩,⟨Z1823,Z7300,Z1823,Z1823⟩,Z2652,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4113 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,(R (R Z5736 u60 60) u124 124),Z911,Z911⟩,⟨Z1828,Z7351,Z1828,Z1828⟩,Z2660⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4883,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1058,Z6719,Z1058,Z1058⟩,⟨Z2055,Z7636,Z2055,Z2055⟩,Z2878⟩,⟨⟨Z517,(R (R Z5155 u60 60) u124 124),Z517,Z517⟩,⟨Z1282,Z6881,Z1282,Z1282⟩,⟨Z2249,Z7823,Z2249,Z2249⟩,Z3357⟩,⟨⟨Z680,(R (R Z5401 u60 60) u124 124),Z680,Z680⟩,⟨(R u79 Z1598 79),Z7055,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2498,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z947,(R (R Z5781 u60 60) u124 124),Z947,Z947⟩,⟨Z1893,Z7457,Z1893,Z1893⟩,Z2685⟩,⟨⟨(R u7 Z342 7),Z4934,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1095 54),Z6772,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2125 121),Z7702,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z551,Z5221,Z551,Z551⟩,⟨Z1378,Z6900,Z1378,Z1378⟩,⟨(R (R Z2294 u100 100) u124 124),Z7850,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3430⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5458,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1701 65),Z7141,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2544 121),Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4782 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z979 28),(R (R Z5816 u60 60) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u54 Z1934 54),Z7508,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2757⟩,⟨⟨Z440,(R (R Z5019 u60 60) u124 124),Z440,Z440⟩,⟨(R u7 Z1145 7),Z6813,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u122 122),Z7771,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨Z581,Z5299,Z581,Z581⟩,⟨(R u28 Z1408 28),Z6948,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2403,Z3500⟩,⟨⟨(R u1 Z817 1),(R (R Z5508 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z7193,Z1758,Z1758⟩,(R (R Z2607 u118 118) u122 122),Z3764⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4843 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1006,(R (R Z5852 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u7 Z1986 7),Z7579,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z479,(R (R Z5071 u60 60) u124 124),Z479,Z479⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z6855,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2222,Z7794,Z2222,Z2222⟩,Z3256⟩,⟨⟨Z632,Z5334,Z632,Z632⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7006,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2439,Z3591⟩,⟨⟨Z885,(R (R (R Z5670 u60 60) u100 100) u124 124),Z885,Z885⟩,⟨Z1791,Z7270,Z1791,Z1791⟩,Z2638,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4307 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5745 u60 60) u124 124),Z915,Z915⟩,⟨Z1832,Z7373,Z1832,Z1832⟩,Z2664⟩,⟨⟨(R u7 Z302 7),Z4888,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6732,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7656,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u54 Z2894 54)⟩,⟨⟨Z522,(R (R Z5170 u60 60) u124 124),Z522,Z522⟩,⟨(R u28 Z1302 28),Z6887,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2257,Z7828,Z2257,Z2257⟩,Z3375⟩,⟨⟨Z689,(R (R Z5406 u60 60) u124 124),Z689,Z689⟩,⟨(R u32 Z1614 32),Z7064,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2505 u128 128),Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z966 u67 67) u87 87),Z5790,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1905,Z7463,Z1905,Z1905⟩,Z2696⟩,⟨⟨(R u1 Z389 1),Z4945,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z6785,Z1108,Z1108⟩,⟨Z2136,Z7707,Z2136,Z2136⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z556 28),(R Z5254 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1388 u92 92),Z6918,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2318 u46 46) u61 61),Z3451⟩,⟨⟨(R u32 Z770 32),(R (R Z5471 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z7150,Z1712,Z1712⟩,(R u121 Z2551 121),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5826 u60 60) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u54 Z1943 54),Z7518,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z456,Z5037,Z456,Z456⟩,⟨Z1182,Z6822,Z1182,Z1182⟩,⟨Z2194,Z7775,Z2194,Z2194⟩,(R u121 Z3058 121)⟩,⟨⟨Z590,(R (R Z5305 u60 60) u124 124),Z590,Z590⟩,⟨Z1459,Z6965,Z1459,Z1459⟩,Z2413,Z3506⟩,⟨⟨(R u65 Z845 65),(R (R Z5549 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),Z7204,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2612 u118 118) u122 122),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4856,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,(R (R Z5860 u60 60) u124 124),Z1015,Z1015⟩,⟨(R u7 Z1995 7),Z7597,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2830⟩,⟨⟨Z484,(R (R Z5100 u60 60) u124 124),Z484,Z484⟩,⟨(R u57 Z1239 57),Z6861,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z7799,Z2235,Z2235⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u79 Z641 79),(R Z5354 u100 100),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u94 Z1547 94) u96 96),Z7014,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R Z2448 u103 103),Z3611⟩,⟨⟨Z892,(R (R (R Z5685 u60 60) u100 100) u124 124),Z892,Z892⟩,⟨(R (R Z1815 u67 67) u100 100),Z7292,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2644,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4731 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5752 u60 60) u124 124),Z926,Z926⟩,⟨Z1836,Z7400,Z1836,Z1836⟩,Z2669⟩,⟨⟨(R u7 Z316 7),Z4893,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z6743,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z7667,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2923⟩,⟨⟨Z529,(R (R Z5188 u60 60) u124 124),Z529,Z529⟩,⟨Z1322,Z6892,Z1322,Z1322⟩,⟨Z2272,Z7832,Z2272,Z2272⟩,Z3386⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5413 u60 60) u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1666 1),Z7074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2512 57),Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5799,Z970,Z970⟩,⟨(R (R Z1921 u69 69) u103 103),Z7473,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R Z2714 u124 124)⟩,⟨⟨(R u65 Z418 65),Z4962,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1116 94),Z6793,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7713,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z563 28),Z5264,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1392 u92 92),Z6925,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2339,Z3458⟩,⟨⟨(R Z780 u15 15),Z5490,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1729,Z7158,Z1729,Z1729⟩,(R u54 Z2572 54),Z3754⟩⟩,⟨⟨⟨Z160,Z4803,Z160,Z160⟩,⟨(R u28 Z988 28),Z5836,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1963,Z7538,Z1963,Z1963⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨Z461,Z5046,Z461,Z461⟩,⟨Z1195,Z6835,Z1195,Z1195⟩,⟨Z2210,Z7780,Z2210,Z2210⟩,Z3211⟩,⟨⟨(R Z596 u92 92),Z5311,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6980,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2425 u15 15),Z3546⟩,⟨⟨(R u65 Z853 65),(R (R Z5575 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,Z7227,Z1768,Z1768⟩,Z2620,Z3791⟩⟩,⟨⟨⟨Z247,(R (R Z4866 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1021 u92 92),(R (R Z5868 u60 60) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2041,Z7604,Z2041,Z2041⟩,Z2852⟩,⟨⟨Z488,Z5114,Z488,Z488⟩,⟨(R u121 Z1268 121),Z6866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z7810,Z2239,Z2239⟩,Z3318⟩,⟨⟨Z653,(R (R Z5371 u60 60) u124 124),Z653,Z653⟩,⟨(R u32 Z1557 32),Z7033,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2463,Z3620⟩,⟨⟨Z902,(R (R (R Z5700 u60 60) u100 100) u124 124),Z902,Z902⟩,⟨Z1820,Z7296,Z1820,Z1820⟩,Z2648,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4739 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5772 u60 60) u124 124),Z941,Z941⟩,⟨Z1842,Z7440,Z1842,Z1842⟩,Z2676⟩,⟨⟨(R u7 Z337 7),(R (R Z4901 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u54 Z1083 54),Z6759,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2117 121),Z7684,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u79 Z538 79),(R (R Z5206 u60 60) u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 Z1346 28),Z6896,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2290 u100 100),Z7843,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3424⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5425,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1694 65),Z7114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2535 121),Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),(R (R Z5809 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1925,Z7492,Z1925,Z1925⟩,Z2719⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5000 u60 60) u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z6802,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z7717,Z2171,Z2171⟩,(R u57 Z3030 57)⟩,⟨⟨Z574,(R (R Z5275 u60 60) u124 124),Z574,Z574⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6937,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2346 u110 110) u125 125),Z3489⟩,⟨⟨Z797,Z5498,Z797,Z797⟩,⟨Z1746,Z7167,Z1746,Z1746⟩,Z2589,Z3759⟩⟩,⟨⟨⟨Z165,(R (R Z4824 u60 60) u124 124),Z165,Z165⟩,⟨Z999,(R (R Z5845 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),Z7551,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z470,(R (R Z5056 u60 60) u124 124),Z470,Z470⟩,⟨Z1205,Z6851,Z1205,Z1205⟩,⟨Z2217,Z7789,Z2217,Z2217⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z609,(R (R Z5325 u60 60) u124 124),Z609,Z609⟩,⟨(R u94 Z1481 94),Z6990,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u79 Z2431 79),Z3569⟩,⟨⟨Z864,(R (R Z5584 u60 60) u124 124),Z864,Z864⟩,⟨Z1787,Z7258,Z1787,Z1787⟩,Z2634,Z3824⟩⟩,⟨⟨⟨Z270,Z4875,Z270,Z270⟩,⟨Z1034,Z6713,Z1034,Z1034⟩,⟨Z2047,Z7610,Z2047,Z2047⟩,(R Z2872 u103 103)⟩,⟨⟨Z493,(R (R (R Z5136 u60 60) u100 100) u124 124),Z493,Z493⟩,⟨(R u121 Z1276 121),Z6875,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z7818,Z2243,Z2243⟩,Z3341⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5381,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1579 u15 15),Z7046,(R Z1579 u15 15),(R Z1579 u15 15)⟩,(R (R Z2480 u46 46) u64 64),Z3647⟩,⟨⟨Z906,(R (R (R Z5707 u60 60) u100 100) u124 124),Z906,Z906⟩,⟨Z1824,Z7303,Z1824,Z1824⟩,Z2655,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33522 ok33522)
