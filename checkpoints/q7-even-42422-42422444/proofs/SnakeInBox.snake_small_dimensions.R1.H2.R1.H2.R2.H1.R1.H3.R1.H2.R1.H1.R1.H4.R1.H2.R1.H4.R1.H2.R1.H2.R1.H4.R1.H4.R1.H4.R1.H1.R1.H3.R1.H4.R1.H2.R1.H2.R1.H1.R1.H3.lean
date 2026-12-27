import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s38136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7305793452179133595690) (lf 90117)) (node (lf 55528894341157) (lf 128651921064042) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 963875880890449984) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 8560172030501967134728) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 9150395803058917769260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 8412697198885266473044) (lf 13758980237) (lf 13758980237)) (node (lf 1630363545428901930) (lf 8560054939110678544396) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 98965106786356) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8633941016587685855284) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1103472078725873686) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 7305604289999667413014) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194837147) (lf 117656804573256) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 9150639002936354357302) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 7969669054559328321544) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 891803990382395424) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3227993) (lf 8191237171017337569328) (lf 1597575)) (node (lf 3691372583) (lf 810733702350274588) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821735768159698950) (lf 1026932871938015304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 6124985642184786214924) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7526974222789667537028) (lf 819740897712504843) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 9150449846254446313516) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 9150621006130030886998) (lf 7449862223) (lf 7449862223)) (node (lf 15906726093) (lf 8560262104693537964044) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339626131) (lf 864791193073483830) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1103489671985922086) (lf 122609976533143) (lf 122609976533143)) (node (lf 8120901689) (lf 8560081966206000955414) (lf 8120901689) (lf 8120901689))) (node (node (lf 1279038238836817932) (lf 981896878281670732) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953510047) (lf 1116994970222919738) (lf 12953510047) (lf 12953510047)) (node (lf 1827031) (lf 792708304429383688) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 8560262128882793775160) (lf 2483200005)) (node (lf 3288653833) (lf 864776897878818844) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 1117010363385823304) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870067985174806694) (lf 6493947545257412608012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 1116978477548142599) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9150639029324633423974) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 765693303332274196) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044239291965446) (lf 918836583665713163) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 9150422830154240180278) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510664) (lf 1103509466953613406) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1958111) (lf 1044919782924877850) (lf 1958111) (lf 1958111))) (node (node (lf 14966579355) (lf 1053958868151468043) (lf 14966579355) (lf 14966579355)) (node (lf 12953518256) (lf 1026922977138868282) (lf 12953518256) (lf 12953518256)) (node (lf 6778806339) (lf 8560027915313891016712) (lf 6778806339) (lf 6778806339)) (node (lf 3506477) (lf 7305793448880598712356) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3309935) (lf 8560289158177139441734) (lf 319495)) (node (lf 10920940896786177097736) (lf 8043744272225569259548) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 129207314800843) (lf 954875278705459276) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 1044912086343483404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288604689) (lf 981879286095626284) (lf 3288604689) (lf 3288604689)) (node (lf 7583834161) (lf 7896026217641687826484) (lf 7583834161) (lf 7583834161)) (node (lf 1531272257522516036) (lf 1103509461182251016) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007251) (lf 8560081965106489327636) (lf 2007251) (lf 2007251))) (node (node (lf 14563844233) (lf 963875882702389312) (lf 14563844233) (lf 14563844233)) (node (lf 4362543157) (lf 1116992771199664182) (lf 4362543157) (lf 4362543157)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 8560054946807259938842) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1053962166686400523) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 7896125303430559924288) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139018789) (lf 8560054936911655288840) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 8560118003799113007142) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 8560181056392919564330) (lf 548875)) (node (lf 125906229436579) (lf 1117021359777448042) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 8634058116775067467840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 8560181037701221892104) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 819749697698054188) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 1026937270790029396) (lf 15906480325) (lf 15906480325)) (node (lf 131407546245291) (lf 7969786150348663422988) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14161240211) (lf 981883680853491723) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 954862082686779444) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1103490770692259866) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 1044917583901622294) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868947) (lf 128651921014856) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 7896071256936496496698) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810589) (lf 6125012661583527231496) (lf 1810589) (lf 1810589)) (node (lf 3211543) (lf 891809487940616224) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8560199074089963962416) (lf 1335443)) (node (lf 127005875298467) (lf 7822239228152575868956) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 1117004865827602504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608413863) (lf 7231790286609372577804) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 864776899690758172) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 981879282807144492) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958095) (lf 1026940569324912730) (lf 1958095) (lf 1958095)) (node (lf 15906480301) (lf 6125012668180596998164) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295474325) (lf 954863182198259723) (lf 14295474325) (lf 14295474325)) (node (lf 1098977826827436180) (lf 9150548929844295155764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 1103489672657010736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521933528) (lf 7969876227838769135638) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120956816408716) (lf 1035940071326973963) (lf 120956816408716) (lf 120956816408716)) (node (lf 12550856879) (lf 9150503897146556252218) (lf 12550856879) (lf 12550856879)) (node (lf 14967070935) (lf 909801896485847048) (lf 14967070935) (lf 14967070935)) (node (lf 3277089) (lf 6789167521225479897124) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 8191246189211708604484) (lf 10000343173)) (node (lf 7046750217) (lf 963856087936204828) (lf 7046750217) (lf 7046750217)) (node (lf 12101532535098123517960) (lf 119854284357704) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 57731273498697) (lf 7453178237092054122508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433735) (lf 810742494416699403) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1026915280557473836) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1103463281693196296) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 891794094777696276) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282224791) (lf 1053944576715079738) (lf 12282224791) (lf 12282224791)) (node (lf 12282388631) (lf 7896071254737473241142) (lf 12282388631) (lf 12282388631)) (node (lf 1777879) (lf 630578716770140168) (lf 1777879) (lf 1777879)) (node (lf 925761) (lf 7305649328194964455450) (lf 925761) (lf 925761))) (node (node (lf 10625612834976808796176) (lf 1117009263874179083) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644342851) (lf 9150639005135377612858) (lf 6644342851) (lf 6644342851)) (node (lf 15772459235) (lf 7231871349203642138632) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 8560181053094384680996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 9150566931048665137180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 981896876469731404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136904835916005) (lf 7969732107153134878732) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 1053936877918584843) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 819754095744565300) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307530437) (lf 1103475376589717516) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 8191237155624174780436) (lf 2023603) (lf 2023603))) (node (node (lf 118757323341960) (lf 1053947874981527616) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115288719541) (lf 954863184077553718) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733373595) (lf 6493920521460625080328) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 8560117997202043240474) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1117012562409111563) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 9150503900445091135552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 7453277314084833198088) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 8191237165519779430438) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 7453313364872084783152) (lf 1106053)) (node (lf 125906229436549) (lf 6641602571436743295004) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 8191327221019652587528) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95117487743109) (lf 85770966892555) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 9150422824656682041388) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1053958868554301524) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411765419) (lf 8560117989505461846028) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 1053941275965161483) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 98963563282484) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 134705744511008) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 8560027923010472411158) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 7516782603) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550758555) (lf 918836583665827898) (lf 12550758555) (lf 12550758555)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 972885277557686304) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3539291) (lf 8560172056890246201400) (lf 1089541)) (node (lf 1035927981061849222) (lf 7896044218846057807900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 1035944469373550664) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 8191020978444014092300) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 963856091224653852) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 1116987273641525292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 1053962167089184858) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897103) (lf 7231817312605183361044) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516339626117) (lf 1035927976698888203) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512781245968695334) (lf 9150611980239078457396) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076798001593970114710) (lf 1103509464403476536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121530463204868280) (lf 8560262110191096102934) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214846491) (lf 112159515082828) (lf 2214846491) (lf 2214846491)) (node (lf 1532063) (lf 9150539925943575281722) (lf 1532063) (lf 1532063)) (node (lf 14967087321) (lf 6125057697579801018376) (lf 14967087321) (lf 14967087321)) (node (lf 3522857) (lf 6789194542823244169252) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3539303) (lf 8781560013969997512772) (lf 11074117765)) (node (lf 3825508361) (lf 85769423749148) (lf 3825508361) (lf 3825508361)) (node (lf 99739700883462732043010058) (lf 125351842578504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 738667307118886924) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695919) (lf 864785690750451723) (lf 1695919) (lf 1695919)) (node (lf 1433767) (lf 1053936878321745964) (lf 1433767) (lf 1433767)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 6493992585651732906004) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 1116994971498381370) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8633941017687197483062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 6493884492663606050824) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 6494001596149522546714) (lf 3227907) (lf 3227907))) (node (node (lf 1297071879269613584) (lf 1053959967663112203) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 14161584323) (lf 963875879145504832) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 8560036922513145774088) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7305703377987562766374) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 9150620974244193681436) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1035940071998275660) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 7231871351402665394188) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 9150422829054728552500) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307415701) (lf 1103466581033435156) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019663920054450) (lf 8191264177221939052564) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 105562445316160) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9150548930943806783542) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 8559955857719852957704) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 8560199061995336056858) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 125353654616164) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021381) (lf 8486457142587358347328) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 7305739390291907379208) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 8560289140584953397286) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 8781478938181588418608) (lf 1597573)) (node (lf 1026919682161262724) (lf 8486276978811053899804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 9150639008433912496192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 5534689831825006821388) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 136348770959367) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 8043645201829859950636) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458493610) (lf 8560172032700990390284) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981059645083369476) (lf 98965375549492) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 9150503893848021368884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 1103490771363348516) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 8560036930209727168534) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 136348770959432) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542831) (lf 1026922976333332538) (lf 12953542831) (lf 12953542831)) (node (lf 14967070927) (lf 8191047997842755108872) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 6272640672762163413028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8191246182614638837816) (lf 4630585349)) (node (lf 3825524773) (lf 7527136358968959959068) (lf 3825524773) (lf 3825524773)) (node (lf 57729259986953) (lf 1026938369496236104) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 7231799293808627335180) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 1035913685531148316) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 1679505) (lf 9150621013826612281444) (lf 1679505) (lf 1679505)) (node (lf 131407411994831) (lf 8191048004439824875540) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822230220957683957892) (lf 1116992772206690358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 9150639001836842729524) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1103500669249847366) (lf 66526426882121) (lf 66526426882121)) (node (lf 16376496348) (lf 828746997589868570) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375596059) (lf 981901273039798283) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 963872582355566650) (lf 1581121) (lf 1581121)) (node (lf 14899970264) (lf 7231862342004387381256) (lf 14899970264) (lf 14899970264)) (node (lf 3375405) (lf 7969786163542802956324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 8781695121958818873412) (lf 13221798021)) (node (lf 7046897713) (lf 9150503880653881835548) (lf 7046897713) (lf 7046897713)) (node (lf 120410282221763) (lf 1117019159478976584) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161893) (lf 828739301008474124) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214731789) (lf 918828887084204043) (lf 2214731789) (lf 2214731789)) (node (lf 3288719405) (lf 7084369478396991160372) (lf 3288719405) (lf 3288719405)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 6789149498030877360148) (lf 679987) (lf 679987))) (node (node (lf 12416376969) (lf 918839886428602432) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 954863182198407222) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795))) (node (node (lf 6644080675) (lf 1117010364661170262) (lf 6644080675) (lf 6644080675)) (node (lf 15235342531) (lf 1053947873035092032) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 7231889363602151653384) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359035) (lf 7305739406784581795878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 6715425585324827770924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182524098150412) (lf 1117004865827897420) (lf 182524098150412) (lf 182524098150412)) (node (lf 61030076604459) (lf 8560036924712169029644) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 837768496066019380) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 7896071253637961613364) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1103489670777962516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007221) (lf 8560289130689348747284) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 112159246352456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 9150611981338590085174) (lf 16711622837) (lf 16711622837)) (node (lf 990912328639266970) (lf 6493929528659879837704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 1044925280483049504) (lf 3244303) (lf 3244303))) (node (node (lf 55528357404707) (lf 126451354222603) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311491) (lf 8043744292016778559552) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 7305793433487435923464) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457353) (lf 8560081977201117233194) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 7969876238833885413418) (lf 548869)) (node (lf 55528357404677) (lf 128650377510923) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377182341) (lf 9150548936441364922432) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 7453376393276635529224) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 819749695013699628) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 8486484175180238897236) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630361895557480490) (lf 6789194529629104635916) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 98960878764043) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 864790092018352180) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 1103489670912180246) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 7969687076654419230742) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 125353386082376) (lf 102814874558611) (lf 102814874558611)) (node (lf 172627285393450) (lf 1116992771199991862) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832853149) (lf 8559964864919107715080) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 1044926379994693664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3277145) (lf 8560172052492199690288) (lf 1204363)) (node (lf 6912663591) (lf 9150395794262824747036) (lf 6912663591) (lf 6912663591)) (node (lf 127008023044291) (lf 1035940071326974024) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 6272559594774731063308) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 819740903416971292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 918828887084433452) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 1053959968065929302) (lf 1695947) (lf 1695947)) (node (lf 15906726061) (lf 7231799298206673846292) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283283) (lf 864791188308672523) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 8043744285419708792884) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 1103490771497566246) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 7231952421693516349462) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86322065875085) (lf 1026932874287022156) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581239) (lf 7822338323837052616762) (lf 1581239) (lf 1581239)) (node (lf 14967038111) (lf 828737101985218568) (lf 14967038111) (lf 14967038111)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 8560289150480558047288) (lf 4630683653)) (node (lf 7046832167) (lf 9150449837458353291292) (lf 7046832167) (lf 7046832167)) (node (lf 12101532535098123534404) (lf 1026940568519524424) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908841) (lf 6789095450437302304780) (lf 1908841) (lf 1908841))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 981879284283686956) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1117019159479058534) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 792714901499150356) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 954865381221548043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 864791188845625398) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 1103512766159634536) (lf 14564384981) (lf 14564384981)) (node (lf 16510730462) (lf 6125057707475405668378) (lf 16510730462) (lf 16510730462))) (node (node (lf 1302679) (lf 116557293158484) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 9150611983537613340730) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 6272640657369000624136) (lf 6778806307) (lf 6778806307)) (node (lf 3522861) (lf 7969876235535350530084) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3408241) (lf 8781695123058330501190) (lf 581639)) (node (lf 10920940896786848186376) (lf 963856089681149980) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 129207314768067) (lf 9150539935839179931724) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121098345) (lf 6125057699778824273932) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 8043600170231632674868) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522515988) (lf 1103463281961631756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007219) (lf 7453313349478921994260) (lf 2007219) (lf 2007219))) (node (node (lf 14564139157) (lf 981890277923356683) (lf 14564139157) (lf 14564139157)) (node (lf 66524816023605) (lf 918834387058524214) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765570287405265141786) (lf 666607513789169672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 6789194537325686030362) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1053962168901124186) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 8412634137495366893632) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727339076) (lf 6789194527430081380360) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522875) (lf 8781478932684030279718) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 8560199070791429079082) (lf 286739)) (node (lf 99517413499013) (lf 136348502524016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 981890279399964736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 8781541966586139164680) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 9150611997831264501844) (lf 13758931085) (lf 13758931085)) (node (lf 130307900137643) (lf 8191147079233580695564) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7748434236364146507923) (lf 981883684142137396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 963869282075738164) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1103509462390210586) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 6125057705276382412822) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 128649974579211) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 8412580091001303466042) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 6272586614173472079880) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 1044931877552914464) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3440987) (lf 8560262124484747264048) (lf 1597587)) (node (lf 127005875364007) (lf 7896026204447548293148) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 963886874261880904) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526599) (lf 7305577262904345001996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 85771235688476) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 1035922479140896812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 9150612001129799385178) (lf 13893198023) (lf 13893198023)) (node (lf 1067481769849749676) (lf 6272586620770541846548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147925125) (lf 981884780365135883) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296204436) (lf 981883682330198068) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 1103509463866605616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521933496) (lf 8191237156723686408214) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990878240020267148) (lf 1053954470104891403) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12550856863) (lf 7896161328929044070458) (lf 12550856863) (lf 12550856863)) (node (lf 14967070927) (lf 972852292208558088) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 7231889378995314442276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 3825606693) (lf 981870486714122268) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 1117012562409111624) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 7969687071156861091852) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695879) (lf 810742500255236140) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 7584161841) (lf 972858889278324756) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429708439) (lf 102262098051083) (lf 14429708439) (lf 14429708439)) (node (lf 12282290327) (lf 8043645207327418089526) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 6051162634893771505672) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 7969732114849716273178) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836638056464) (lf 1117009265149542484) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5033746499) (lf 1116994970223247418) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 6494019617145101828134) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1026906484464451612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 9150566957436944203852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 8560027917512914272268) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187977) (lf 94567060602924) (lf 1187977) (lf 1187977)) (node (lf 97318457409680) (lf 9150404814656219037748) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 1103489670241091596) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 8560172037099036901396) (lf 1859795) (lf 1859795))) (node (node (lf 118759605059732) (lf 1053947875249963072) (lf 118759605059732) (lf 118759605059732)) (node (lf 12416639157) (lf 9150539923744552026166) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 7231790284410349322248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8191237158922709663770) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1117012563684425818) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 7896161332227578953792) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727093284) (lf 7969786148149640167432) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 8560172046994641551398) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 7969822198936891752496) (lf 1138821)) (node (lf 810742502000967812) (lf 6715389547731715719196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 1035933474928508992) (lf 47834058006599) (lf 47834058006599)) (node (lf 65428391780423) (lf 8560262102494514708488) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293082253) (lf 112159246352395) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 864785691287486508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854107422429315212) (lf 9150639019429028773972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129207851638955) (lf 7305793435686459179020) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801122309) (lf 98963563118599) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387139475112869924) (lf 1116991671688036404) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881991) (lf 1103475378200330276) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023639) (lf 6494001593950499291158) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 9329049672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 954865381221662778) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913148743045081579550) (lf 7305604282303086018568) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 999906875724562464) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3162463) (lf 8781532985775163473976) (lf 872488965)) (node (lf 1035927981531652230) (lf 837755300114546716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 116555749425224) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 8559955859918876213260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 981870486713761803) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 918828889500385324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 9150639022727563657306) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 7305604288900155785236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670533) (lf 1053942377691824182) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512781245968695318) (lf 1035926877858742324) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777753) (lf 1103490773510832196) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 738675003700281370) (lf 2007277) (lf 2007277))) (node (node (lf 2214846487) (lf 1117004865827602443) (lf 2214846487) (lf 2214846487)) (node (lf 1499311) (lf 8043744288718243676218) (lf 1499311) (lf 1499311)) (node (lf 1827037) (lf 6272631650169745866760) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 7231916400593078714404) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 8191327254005001420868) (lf 13221601413)) (node (lf 7046897701) (lf 1116978477548503068) (lf 7046897701) (lf 7046897701)) (node (lf 99740291179273090748661770) (lf 1117018059967332424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274569) (lf 747674506507845644) (lf 7047274569) (lf 7047274569))) (node (node (lf 7600842271574581133446) (lf 864785695783780396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 9150638997438796218412) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1103478674856214536) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 8191093040436098662420) (lf 974899) (lf 974899))) (node (node (lf 10134659209) (lf 105562176553024) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 864791191529979958) (lf 1515577) (lf 1515577)) (node (lf 2040025) (lf 6789032397843495747592) (lf 2040025) (lf 2040025)) (node (lf 3260675) (lf 6789149501329412243482) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 117656804786262) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 981890277923422272) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 7969786164642314584102) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79174032212100) (lf 3506547) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167038635) (lf 1053928082228723740) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524098199620) (lf 9150621000632472748108) (lf 182524098199620) (lf 182524098199620)) (node (lf 16644907238) (lf 7305658327697637818380) (lf 16644907238) (lf 16644907238))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 864790089333997620) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1103472078591655956) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040053) (lf 8560199058696801173524) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 1116998269764829248) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 981884781841825846) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 5682272789415183171592) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 8560262112390119358490) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 8634031095177303195712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681093) (lf 7969822176946659196936) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 6789194546121779052586) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 7305793455477668479024) (lf 1138823)) (node (lf 8412526040113556504708) (lf 774704905331245084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1116998268758130752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 5682263784414951669772) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 774704900767711243) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 8412580083304722071596) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1026938370301657174) (lf 7449731147) (lf 7449731147)) (node (lf 1062978719843958954) (lf 7969885229540465754124) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10537312403) (lf 1116991672695062580) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112755220) (lf 7896161325630509187124) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631447) (lf 1103500666968145956) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 6789194535126662774806) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 954875280248963148) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542815) (lf 1035930175722291258) (lf 12953542815) (lf 12953542815)) (node (lf 1827035) (lf 8559982879317617229832) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 8560181064089500958776) (lf 1409392645)) (node (lf 2617548809) (lf 7896071240443822080028) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745221) (lf 1035945568885194824) (lf 57730333745221) (lf 57730333745221)) (node (lf 8781695141208057757862) (lf 6051225687487578062860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302673) (lf 1053928084040663068) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8043744281021662281772) (lf 7449485359) (lf 7449485359)) (node (lf 13826097296) (lf 1053967664647323748) (lf 13826097296) (lf 13826097296)) (node (lf 131407411994799) (lf 8559982885914686996500) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1116991671688364084) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1103509465343000646) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577847519) (lf 882790193923620890) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596055) (lf 1026937272333533268) (lf 6375596055) (lf 6375596055)) (node (lf 35737953509409) (lf 9150548933142830039098) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 8560081973902582349860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3506539) (lf 8560199086184591867974) (lf 1105927)) (node (lf 7046832137) (lf 8412670146501176623132) (lf 7046832137) (lf 7046832137)) (node (lf 129206375243971) (lf 128650377510984) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 882782497342226444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 954857684640038923) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 819754093060210740) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 1103492968507588616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1666396739890462770) (lf 7305658332095684329492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563860617) (lf 954868683179196480) (lf 14563860617) (lf 14563860617)) (node (lf 4362543159) (lf 963870381587365942) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154224275530) (lf 7969624018563054534664) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 6789167515727921758234) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1026940568519524363) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 105560633049152) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7453313359374526644262) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 7084360466799689891884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 8412679184486756958292) (lf 13758980293) (lf 13758980293)) (node (lf 58830516477995) (lf 6789167508031340363788) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 864790093561856052) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8043645206227906461748) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1103490770289606676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 6125012669280108625942) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 112155286896651) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1035927977370370102) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 6789077433839769534472) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 792724797103849504) (lf 3260687) (lf 3260687))) (node (node (lf 3557138469) (lf 126453166243942) (lf 3557138469) (lf 3557138469)) (node (lf 125908377182403) (lf 8412679173491640680512) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 7453367386077380771848) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 7305739408983605051434) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 8560172049193664806954) (lf 155659)) (node (lf 99517413499043) (lf 128652189499498) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839618) (lf 8412697187890150195264) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074083391570215076) (lf 7969885227341442498568) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8043600165833586163756) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 981901274516242516) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164155175485482) (lf 7231916387398939181068) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161207443) (lf 918833285130780683) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 9150449850652492824628) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1103509462121775126) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 8559982887014198624278) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 125351037042699) (lf 120407060603027) (lf 120407060603027)) (node (lf 172627285393434) (lf 864793387868880954) (lf 172627285393434) (lf 172627285393434)) (node (lf 1810645) (lf 693629111553441800) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 828759092217905184) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3342681) (lf 7969885249331675054128) (lf 1335435)) (node (lf 30239724199971) (lf 6863008536317934354460) (lf 30239724199971) (lf 30239724199971)) (node (lf 963883583311200390) (lf 1053954470104891464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805324288199) (lf 6493920523659648335884) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980976582794) (lf 837755301926486044) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 954857684640268332) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695943) (lf 9150639020528540401750) (lf 1695943) (lf 1695943)) (node (lf 15906676941) (lf 8191029990041315360788) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312389) (lf 100064618414134) (lf 10537312389) (lf 10537312389)) (node (lf 1098979476296319140) (lf 8486466143189543338036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 1103503965637296166) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 7305739397988488773654) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86321998758028) (lf 1026932871938015243) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581231) (lf 7896125300132025040954) (lf 1581231) (lf 1581231)) (node (lf 1827023) (lf 882780298318970888) (lf 1827023) (lf 1827023)) (node (lf 3211553) (lf 8560036937906308562980) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 8781695115361749106744) (lf 4630814725)) (node (lf 3825524745) (lf 918820090991411228) (lf 3825524745) (lf 3825524745)) (node (lf 12101532526851584983048) (lf 1035947767908483144) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129454243941) (lf 7231817308207136849932) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9150566939844758159404) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1117021358502314090) (lf 5839151171) (lf 5839151171)) (node (lf 1076488969238724782) (lf 828743699054985236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12282159251) (lf 954865384912748602) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 7527136373262611120182) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 5460866824533992112136) (lf 14564384981) (lf 14564384981)) (node (lf 991345) (lf 6272631660065350516762) (lf 991345) (lf 991345))) (node (node (lf 14966579351) (lf 116555749425163) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 6494001586253917896712) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 8560172045895129923620) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 963882477960216652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161865) (lf 6493992581253686394892) (lf 7584161865) (lf 7584161865))) (node (node (lf 11879456909) (lf 1026915282369413164) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 8412535051706494795828) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 1103466580496564236) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023651) (lf 8560117993903508357140) (lf 2023651) (lf 2023651))) (node (node (lf 14564139145) (lf 981890281211904064) (lf 14564139145) (lf 14564139145)) (node (lf 8120639541) (lf 9150503894947532996662) (lf 8120639541) (lf 8120639541)) (node (lf 122610379350219) (lf 6051198663690790535176) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 7305703371390492999706) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 119854284357643) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 8486421113790339317824) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727339044) (lf 7231916385199915925512) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 7231952435987167510576) (lf 548883)) (node (lf 125906229502117) (lf 136347495825419) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150566950839874437184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 7969903241739952013320) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 7896044227642150830124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832738445) (lf 1035944470044786772) (lf 14832738445) (lf 14832738445)) (node (lf 131407411962059) (lf 8560081960708442816524) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 1026919677798285323) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 981883680853655604) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511405016791359471638) (lf 134701180551200) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 6493992586751244533782) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043492070650799079562) (lf 7516782599) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550824107) (lf 864793390553235514) (lf 12550824107) (lf 12550824107)) (node (lf 14832803997) (lf 6493947543058389352456) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 891813885987192864) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3473755) (lf 7305793459875714990136) (lf 1597603)) (node (lf 819750800901554310) (lf 819740901605031964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 981901273039798344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 7453151215494289850380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 918820095219302428) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 1053936877918814252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 1035947768579670106) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 6493947549655459119124) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 981884783653765174) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 9150566944242804670516) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1103490772705525816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521802424) (lf 8560172038198548529174) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956816359564) (lf 1053954472319729740) (lf 120956816359564) (lf 120956816359564)) (node (lf 1532087) (lf 8043735281518988918842) (lf 1532087) (lf 1532087)) (node (lf 14967070879) (lf 999873890375434248) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 7969759141945038684196) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 7969903274725300846660) (lf 13221568645)) (node (lf 3288637449) (lf 1035913683047874588) (lf 3288637449) (lf 3288637449)) (node (lf 50033081294923) (lf 1035953265466703944) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243913) (lf 8559982881516640485388) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433759) (lf 819749699509993516) (lf 1433759) (lf 1433759)) (node (lf 1433771) (lf 1035922479812231212) (lf 1433771) (lf 1433771)) (node (lf 14295916739) (lf 134699301470216) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662138928) (lf 999880487445200916) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14429905047) (lf 102263910432826) (lf 14429905047) (lf 14429905047)) (node (lf 16577388711) (lf 8412580088802280210486) (lf 16577388711) (lf 16577388711)) (node (lf 16711885013) (lf 6124949611188743929864) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 8560027925209495666714) (lf 3187075) (lf 3187075))) (node (node (lf 1297071879269629980) (lf 1026938369496236043) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 13356277955) (lf 918839882200711232) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 6789167522324991524902) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 9150611967044938924060) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 1026932872743518284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093924) (lf 6494001588452941152268) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1450129) (lf 94565516541963) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 7084387492795500675124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 1103490769752735756) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 8191246162823429537812) (lf 1859763) (lf 1859763))) (node (node (lf 118759605059720) (lf 105562176880704) (lf 118759605059720) (lf 118759605059720)) (node (lf 136901614297269) (lf 8486466144289054965814) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 7305577260705321746440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8560172040397571784730) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 1053967664244621323) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715013) (lf 8043735284817523802176) (lf 55530236715013) (lf 55530236715013)) (node (lf 130307766132963) (lf 8560081958509419560968) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 8191183127821809025072) (lf 1204357)) (node (lf 1026919682631049378) (lf 7084324429206577840156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 9150620994035402981440) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 8560289124092278980616) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 116557292929035) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 7822284272944942678060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 1117009263874408532) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690250) (lf 7969876222341210996748) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10182836931262867980292) (lf 98965107114036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112869908) (lf 8486421107193269551156) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804250415303) (lf 1103483074781839396) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023607) (lf 6789149499130388987926) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 136348502523976) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 963872580610621498) (lf 102816283967642) (lf 102816283967642)) (node (lf 1576312102153994270) (lf 7453178234893030866952) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244315) (lf 1044942872669356064) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 7453376419664914595896) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1117009263874179144) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 8781316788803793485836) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1117012562409291866) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 7453178241490100633620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136348821) (lf 100064618741814) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 9150620987438333214772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 1103500669115629636) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007261) (lf 747682203089240090) (lf 2007261) (lf 2007261))) (node (node (lf 6375612447) (lf 1117004867103031372) (lf 6375612447) (lf 6375612447)) (node (lf 1499295) (lf 8412679170193105797178) (lf 1499295) (lf 1499295)) (node (lf 1827033) (lf 6493992579054663139336) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 7305703376888051138596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 8560262135479863541828) (lf 11074183301)) (node (lf 7046733833) (lf 8412634117704157593628) (lf 7046733833) (lf 7046733833)) (node (lf 120410416455883) (lf 1053968763756265544) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 765688905285763084) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 94567060275244) (lf 1187857) (lf 1187857)) (node (lf 1958063) (lf 1116987273641852972) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 1103483072902791176) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8560027921910960783380) (lf 811091) (lf 811091))) (node (node (lf 12416376981) (lf 105562444988480) (lf 12416376981) (lf 12416376981)) (node (lf 35737953558581) (lf 9150449851752004452406) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 7305658335394219212826) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 1117010364392734806) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1026926274868215872) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 6494019600652427411464) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 8560081975002093977638) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 129204361715875) (lf 9150638988642703196188) (lf 129204361715875) (lf 129204361715875)) (node (lf 182524098199564) (lf 1053954470507790412) (lf 182524098199564) (lf 182524098199564)) (node (lf 16644907236) (lf 7453232280287582666764) (lf 16644907236) (lf 16644907236))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 7527136372163099492404) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1103475377126588436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 8191327227616722354196) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 1116998268757737483) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 9150566945342316298294) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 6051207670890045292552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 747687700647411744) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1117018061242564708) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 954868681635692608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 8191183105831576469512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 7453277332776530870314) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 7453367408067613327408) (lf 1204359)) (node (lf 1026919682631049348) (lf 9150359765465805717532) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821732469624815622) (lf 954875276826345544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643271) (lf 666609712812425228) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 810733698323546123) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 8633941012189639344172) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 9150611998930776129622) (lf 6375989319) (lf 6375989319)) (node (lf 1071985919098699946) (lf 8560181039900245147660) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147925139) (lf 1116991671687872523) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 8486457135990288580660) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1103509463061299236) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7305703369191469744150) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 954875276826345483) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581243) (lf 1053944574500208698) (lf 1581243) (lf 1581243)) (node (lf 14967070879) (lf 738665108095631368) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 6789149506826970382372) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8781541992974418231352) (lf 2483134469)) (node (lf 7046750245) (lf 8043645193033766928412) (lf 7046750245) (lf 7046750245)) (node (lf 48933166948361) (lf 1053959967663112264) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076843046387410583718) (lf 6125012663782550487052) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433745) (lf 85769423388683) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8412679162496524402732) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 9150639028225121796196) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 738671705165398036) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256632915856606773254) (lf 864793392365174842) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639143) (lf 7822257256844736544822) (lf 12416639143) (lf 12416639143)) (node (lf 1549287205854937160) (lf 1103509465611436106) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2023663) (lf 891797393312579610) (lf 2023663) (lf 2023663))) (node (node (lf 10671579287) (lf 1026937269984591883) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 9150566947541339553850) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 7453223270889304653832) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8781442902787499622436) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3539307) (lf 8191327255104513048646) (lf 73735)) (node (lf 7046897673) (lf 954848890426392604) (lf 7046897673) (lf 7046897673)) (node (lf 129207314784459) (lf 1117021358502264904) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032805) (lf 891789696731185164) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731785) (lf 963864887586111532) (lf 2214731785) (lf 2214731785)) (node (lf 4362477613) (lf 7527091336166825705524) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 1103500665089097736) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8191102047635353419796) (lf 2023669) (lf 2023669))) (node (node (lf 14564139159) (lf 954868679756480523) (lf 14564139159) (lf 14564139159)) (node (lf 66524816023607) (lf 1053942375476953142) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275482) (lf 8190984947447971807240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 7453250302382673575962) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 1026940571136852058) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 1116998268757803072) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 7453250292487068925960) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 7969822193439333613606) (lf 3440955) (lf 3440955)))) (node (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 8043591158634331406380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832738507) (lf 963886876006727764) (lf 14832738507) (lf 14832738507)) (node (lf 1630363545429098570) (lf 7453250294686092181516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 864790088797028363) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 8412580087702768582708) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 1103500665894404116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 6272586621870053474326) (lf 8121147495) (lf 8121147495))) (node (node (lf 87421711769747) (lf 116557292929096) (lf 87421711769747) (lf 87421711769747)) (node (lf 1116998273120780468) (lf 9150620988537844842550) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810651) (lf 7231799291609604079624) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 828753594659684384) (lf 3326223) (lf 3326223))) (node (node (lf 6778363941) (lf 1117019159478976523) (lf 6778363941) (lf 6778363941)) (node (lf 125908377247941) (lf 8486466149786613104704) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 7969876220142187741192) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 7453313361573549899818) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286731) (lf 3391821) (lf 7969885246033140170794) (lf 286731)) (node (lf 125905692565667) (lf 1117021358502264843) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 8486484164185122619456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041038983332) (lf 8191246156226359771144) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738501) (lf 9150566961834990714964) (lf 14832738501) (lf 14832738501)) (node (lf 131407546245323) (lf 7305703363693911605260) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 918833285130944564) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 134700509429786) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 882787994900365334) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073885339) (lf 126453166161992) (lf 120409073885339) (lf 120409073885339)) (node (lf 172627285327898) (lf 7822284280641524072506) (lf 172627285327898) (lf 172627285327898)) (node (lf 1810637) (lf 6051225685288554807304) (lf 1810637) (lf 1810637)) (node (lf 3162391) (lf 882802288551657504) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3359067) (lf 8560181059691454447664) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 112157702848584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288167) (lf 6789068428839538032652) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980775231620) (lf 864776894657298443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 963864884029227052) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827023) (lf 1117010363386036310) (lf 1827023) (lf 1827023)) (node (lf 15906676909) (lf 6051225691885624573972) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147990677) (lf 918834388870463542) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296319124) (lf 963869283820683316) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 1103509463195516966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 8560117995003019984918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120956816408724) (lf 1026932874555457612) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581215) (lf 918836586081779770) (lf 1581215) (lf 1581215)) (node (lf 1826975) (lf 891787497707929608) (lf 1826975) (lf 1826975)) (node (lf 3244321) (lf 6494019616045590200356) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 7969885260326791331908) (lf 9463472261)) (node (lf 7046897703) (lf 954848888547246108) (lf 7046897703) (lf 7046897703)) (node (lf 99135754527523827993837576) (lf 1053962166686400584) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755045) (lf 7305604284502109274124) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 1302663) (lf 1302663)) (node (lf 1450159) (lf 8486529189186280128556) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 1103458883646619656) (lf 5839151123) (lf 5839151123)) (node (lf 7584211049) (lf 882786895388737556) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429642899) (lf 1035930175722176523) (lf 14429642899) (lf 14429642899)) (node (lf 12282388647) (lf 7822284278442500816950) (lf 12282388647) (lf 12282388647)) (node (lf 16711885015) (lf 5682227753418909384712) (lf 16711885015) (lf 16711885015)) (node (lf 991297) (lf 6493992588950267789338) (lf 991297) (lf 991297))) (node (node (lf 1826975) (lf 116557561593940) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 1053944574903140410) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 6789149491433807593480) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 7969885242734605287460) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 981870488190664732) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 9150548943038434689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121032777) (lf 7453223273088327909388) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187981) (lf 1035922481624170540) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 8486322028001467220020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 1103472078054785036) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023635) (lf 7305793440084505690132) (lf 2023635) (lf 2023635))) (node (node (lf 101165137297544) (lf 1035933474257109003) (lf 101165137297544) (lf 101165137297544)) (node (lf 8120705081) (lf 8043735279319965663286) (lf 8120705081) (lf 8120705081)) (node (lf 122610379350171) (lf 6124985639985762959368) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7969786158045244817434) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 119856096477274) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 918839884616663104) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134550210374361710628) (lf 7305703361494888349704) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3547567) (lf 7969876236634862157862) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 7305739412282139934768) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 136348770959472) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 1026926275673751616) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273252903) (lf 8560199052099731406856) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 85771235328007) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 837764096207568940) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480269) (lf 9150621005030519259220) (lf 15906480269) (lf 15906480269)) (node (lf 131407411962027) (lf 7305739392490930634764) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801122323) (lf 1026919680415924276) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 1035926877187407924) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 134703328296992) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130743) (lf 7231862349700968775702) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539944263818) (lf 9060614216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550824091) (lf 9150449853951027707962) (lf 12550824091) (lf 12550824091)) (node (lf 14832738461) (lf 6789095448238279049224) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 1044936275599491104) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 8191237175415384080440) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9150404801462079504412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 1026937269984591944) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 7969660049559096819724) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385031) (lf 954848891969896476) (lf 385031) (lf 385031)) (node (lf 1062946280693907596) (lf 94565516771372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929895) (lf 6789095454835348815892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670933) (lf 1026920779927552054) (lf 14295670933) (lf 14295670933)) (node (lf 31339772698647) (lf 1026919678603984948) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1103500668310323256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9187586568371679461560) (lf 8191246163922941165590) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 112157702848523) (lf 1302559) (lf 1302559)) (node (lf 1532079) (lf 954865383100809274) (lf 1532079) (lf 1532079)) (node (lf 14967038159) (lf 1044909887320227848) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 8560054952304818077732) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 8560199085085080240196) (lf 10000375941)) (node (lf 7046832165) (lf 1053928081825792028) (lf 7046832165) (lf 7046832165)) (node (lf 58829979623499) (lf 1053967664244621384) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161895) (lf 8781343810401557757964) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695903) (lf 864785695515344940) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9150620983040286703660) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 6125057704176870785044) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 1116994970222805003) (lf 118209782145171) (lf 118209782145171)) (node (lf 16577388695) (lf 8486367065097252634678) (lf 16577388695) (lf 16577388695)) (node (lf 1777877) (lf 6272523563778688778248) (lf 1777877) (lf 1777877)) (node (lf 3195139) (lf 6272640667264605274138) (lf 3195139) (lf 3195139))) (node (node (lf 1297071879269629968) (lf 1035945568885194763) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624713411) (lf 954868679756546112) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 7969741112153366380552) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 6789194543922755797030) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4899086345) (lf 3424627) (lf 4899086345) (lf 4899086345)) (node (lf 102815948431523) (lf 1035913683719208988) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 15638249700) (lf 6789149493632830849036) (lf 15638249700) (lf 15638249700))) (node (node (lf 1204243) (lf 94567329038380) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 837768494254080052) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510599237829) (lf 1103509461450686476) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 8560181044298291658772) (lf 1728691) (lf 1728691))) (node (node (lf 118759605043336) (lf 105560632983563) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526455) (lf 963870383332311094) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 8191020976244990836744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8191246166121964421146) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 125351842578443) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8412670166292385923136) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 7231952413996934955016) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 8560181054193896308774) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 8560118009296671146032) (lf 1335429)) (node (lf 1026915284114751620) (lf 8412490002516081475612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 1053947873438023744) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 8781695088973470040072) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 126452897726475) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 7896071249239915102252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 981902374027870294) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690218) (lf 8191237151226128269324) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182981046450943836164) (lf 98963563118603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363446580124630417428) (lf 918833287546896436) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441649815) (lf 1103489671851704356) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 7305658333195195957270) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 136347495497739) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542839) (lf 981886979388538938) (lf 12953542839) (lf 12953542839)) (node (lf 14967070935) (lf 7969687068957837836296) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 1044953867785797664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 7969885253729721565240) (lf 2483101701)) (node (lf 3288653861) (lf 864776895194464284) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 981902372551442504) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394310) (lf 5682272791614206427148) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 1026906486276390940) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 954857686519414828) (lf 3288719403) (lf 3288719403)) (node (lf 1695949) (lf 1035953266137808996) (lf 1695949) (lf 1695949)) (node (lf 16040943847) (lf 7969687075554907602964) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136283269) (lf 100064887177270) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 1053941276368257076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 1103509465208782916) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 765696601867157530) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 963886874261880843) (lf 2080595991) (lf 2080595991)) (node (lf 864793395251757214) (lf 8634040099078023069754) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1810649) (lf 6789140484234552836104) (lf 1810649) (lf 1810649)) (node (lf 3326251) (lf 7453277329477995986980) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 8560289157077627813956) (lf 13221666949)) (node (lf 3825606665) (lf 918820093407363100) (lf 3825606665) (lf 3825606665)) (node (lf 129206509478091) (lf 126451354222664) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227529) (lf 792710503452639244) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140957193) (lf 94567328710700) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 6863008549512073887796) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1103489669972656136) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 6494001592850987663380) (lf 811059) (lf 811059))) (node (node (lf 14563860629) (lf 918839882200645643) (lf 14563860629) (lf 14563860629)) (node (lf 3825655861) (lf 918834384642572342) (lf 3825655861) (lf 3825655861)) (node (lf 52232909905995) (lf 7305541231908302716936) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 8560036932408750424090) (lf 3482023) (lf 3482023))) (node (node (lf 3422855203) (lf 1117010363385823243) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 1035933474257174592) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 6789167505832317108232) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 7231952430489609371686) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 1116978477548830748) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 9150639015030982262860) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1925227) (lf 8191102043237306908684) (lf 1925227) (lf 1925227))) (node (node (lf 82814444134824463330082835) (lf 819754097288069172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 7822284277342989189172) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 1103478675661520916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007253) (lf 8560262109091584475156) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 1026920778115612726) (lf 136902151184565) (lf 136902151184565)) (node (lf 999920078253801626) (lf 6124994647185017716744) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 792723697592205344) (lf 3211535) (lf 3211535))) (node (node (lf 3557072931) (lf 1053968763756265483) (lf 3557072931) (lf 3557072931)) (node (lf 117111747289283) (lf 9150539929242110165056) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132933) (lf 8560117987306438590472) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408201) (lf 7969786166841337839658) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 7969876242132420296752) (lf 1335431)) (node (lf 1368103) (lf 8412526031313100505116) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 981896874993221704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 6051198665889813790732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 864785693971841068) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1035945569556414550) (lf 7449731143) (lf 7449731143)) (node (lf 15906726117) (lf 7969903243938975268876) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295408787) (lf 1116991672963498036) (lf 14295408787) (lf 14295408787)) (node (lf 101716973740181) (lf 954862084565925940) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 1103483074916057126) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121032793) (lf 7969786155846221561878) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305635348) (lf 981896874993221643) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953510063) (lf 102262098165818) (lf 12953510063) (lf 12953510063)) (node (lf 14967038159) (lf 747672307484590088) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 7231871364596804927524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 8560199078488010473528) (lf 4630618117)) (node (lf 3825606695) (lf 8412580074508629049372) (lf 3825606695) (lf 3825606695)) (node (lf 57729259970569) (lf 117655261069384) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 6272586616372495335436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 85771236016156) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 963864885774172204) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1117018059967430756) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 747678904554356756) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777031044682629126) (lf 102263910105146) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639127) (lf 837769593765707830) (lf 12416639127) (lf 12416639127)) (node (lf 1549304248486510676) (lf 1103509466550960216) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023647) (lf 972862187813208090) (lf 2023647) (lf 2023647))) (node (node (lf 1302683) (lf 1035944469373550603) (lf 1302683) (lf 1302683)) (node (lf 12953526449) (lf 8486529196882861523002) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 7969732104954111623176) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8560118002699601379364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3285391) (lf 8560262136579375169606) (lf 188423)) (node (lf 10920940896786848202788) (lf 9150539909450900865052) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 120410416439491) (lf 136347495825480) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047258185) (lf 972854491231813644) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 7822239241346715402292) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 1103503963624030216) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 8560036929110215540756) (lf 2007267) (lf 2007267))) (node (node (lf 12416360585) (lf 963875882433953856) (lf 12416360585) (lf 12416360585)) (node (lf 8120639543) (lf 100063074910262) (lf 8120639543) (lf 8120639543)) (node (lf 1558297154224209946) (lf 8559919828922833928200) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 7969759136447480545306) (lf 3178761) (lf 3178761))) (node (node (lf 6644097059) (lf 1035947767908483083) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 7969759126551875895304) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473723) (lf 8191183122324250886182) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 810742498443296812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480331) (lf 9150548947436481200212) (lf 15906480331) (lf 15906480331)) (node (lf 1630363545429098538) (lf 7969759128750899150860) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 864790093830291508) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 8486367063997741006900) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1103509461987557396) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6493947550754970746902) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 116557561364552) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1053942375879884854) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 7305586267904576503816) (lf 14832853205) (lf 14832853205)) (node (lf 3490067) (lf 882796790993436704) (lf 3490067) (lf 3490067))) (node (node (lf 6778429477) (lf 1117019160754192486) (lf 6778429477) (lf 6778429477)) (node (lf 117111747289221) (lf 8634040102376557953088) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 8191237149027105013768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244363) (lf 8560118005998136262698) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p38136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8207bc83d01ed20be41e882e903320f440c480d907a20323cfc83d0f3d214e4348858909f21a4427480b90d2202a3fcc8690ff1211643488448ea722343a9484b911a214a41dc88d10951f963f2883a904b1f9441248399072218241bc85f106d208e42f88228f53217c3d4474f91121d3a3f4c8890fd11b6e43a86da90d721cc36d477f90e21b6a3a9c86b0db503de3bf80f6801f1d4c00747518ea2003a3a7c74f001d1d2e3a5800ea21303d402f9108a2df06c48b7513b80d244ea866c0832199431e04190c6a193020c864472f8de61cba845c06b211511960428464814f01fc05340a380fe028a300c6f50c010ca637c8328845b01a41164467810a119a235c08508d508d60348234846301a4118422f80d208ba119c06904650a06041828084f3020c13c427b810609ea13ec08304f94206041908084ff020c13f47298de61ca227bc6f709ed109e035842682a3019c0a840a180fe028204fc07f013d029603f80a48bff1bd42ff46078dea181a301c6f50c05181637a860489fb1bdc27e44f98dee13e227ac6f709e913ee37b84fa864f1be4193432b8df20caa192c6f906491cae379872a8e5b1bcc396506f810241ba0c6c0810319062e040818a832302040c8442980d610a2215c06b085510960358424a15f1be485750a987aa42a284dc04b213545ce0759110a2e30b54898516f80f203cc0cb8176a2db1754017516b8d421ce28b4c29522cf1f2c3dfc8690f7d45963528738a2c7011c0719098885b01ac21648038fca200a3c8c8870f21458603b80db051600f4045515f80561032841c1e1042d1dee0419082816b1dec05a4073803e005c039515d81da1294069515b81da456625380d2a237446c04751578fd61d7a8aac7930fd9454e23784baa2a321b4426510b81da1de23fec7ed0fdf22243fe477981060b0c0694469810a11a23bac0b5221604fa001c0b50eea1de444388770ebe1fbc0388003083111b6042846ca29f01a416280d2a29b02fc177514b8066023a3bec77d016945263ba80b490db222c43686daa20b003c05a91050e9d441e0419106a28f08648a2c1e3055d1fd63f287f4a28743c4899511ba23602d28a0c1e304251dde3bb80b497171d1c5c5513f83c21e5a89ec05503c2084a433c7630ed91f6e03488668f8f222c3e347b591161f6a3b8c7b510721dc2890c07f01ca0a8c890513b858a08b289cc7cb0f5f21a43d747598eb22062433c2c510cd449617b81fb224920a6445882890fb21fc43e48139116204a89bc2f7062944d617b8384a2670bdc18947838f0622243b051318952034a88cc0e3223144be0b9912aa25b0c8c109512b85ee44923d9c8870f6544a63d3876390ee1d8a893c05f016a442c0a151258626220c1c247d9911a1f623e3c7c706251dae444876aa247179487ec6db21fa20fa890c051013d447e0d88199223b02d4046911b8eea221c3b4511980fe011c04f51178ef202d288ac8770fdd444e1e5850908411d5602f8754a223012c84c413d80be04f2887c0850946034a886d10b01691d563aa80b48f1721dc3c5510b8f1621dc3bc47558eaa1dea3c3c8870f0d43ee05a90fb0ebd1e5e1688069067a08b23c6c85f0f2d1d563aa878d027944260db813c8f2722243c9510783c60a023f5c8870fd544164448776831f02040c7474d816a1dd43a691038f46072a3d5c78d10be1eaa880c7a521ff22243c150fd911a21aa10ec083043921564458854843b0b3413e4215842a005c10e4193810204040c950fb910e1dd287cc06905a2219e0f0822c8eaf1d5c43350f7803200b410950e1809a423a3ebc08103251d6e3ad87d6910743843ec41ed83d607b437847598eb2220a87ac14d06a143ce18a90f190f643be44587c6a1db1be417d8326a1d742ac01750e985c22b22873c051042d439609390e48fa322343e850e58de60bf41bc8326a1c71bdc26485450b1a04a427b50e1911a1f1286fc4c109c521be43786da902b21fc40a4827904e22343cc475d8eba209c2ad50dd8aba436e1c290d9905e20f43f050d7902243564468826a1a716240d450d18aba433e36d882b10fe21ba40ec88d103917662ec86f08f9321fc3e445d9805200ac2ec40958b1e0252866c1f1059e09ea04ac0950351432e36f9084a1930b3413c50c7859609ea862c535218712fc27050c1802a00ac20350bf9d2a0a2c80f50bd83ca078c1ca50bb872a020c0f182cd04f514be1ea852ea173021425583d508d942de03584270e2e109285ac7f12167217c3c650b1884e187630e86250de142be17e8324a15b0314065802ea15707940f386f0a15301ac2558424a14f12d406950a581fe136a851c6e50dd614aa397c70b0e5d20ce4438832a1431aa439c47318de61cc284fc6f30e121cb284ec6750cde1c2c396509b80ca03a4039509980ca01ca84bc7090e2219aa297c08509561192294c52f0dce14a284ac5b30e71423604283cf2119424e252909180d60f34213508f80ca03ac039508d88f6128c232508b894a1092844c211041200ba843c6a90dc242162c78738a1070b3c13e508183d209e283fc44f0d0141f643d88419116210283dc6e120f31aa483bc5870e7141d62278560a0e703fc838c109034d41be084818ca0db1bac373863d0c6e0b4c116506b899a133c017506985f20e0a833c4c30ab54196111835b04bd) (ReplayFast.packedGroup 6 0x4a863a28c0aa04b409420c529f8d3a1a842324825904a1d9a94ec4b30e854a6e28983d90e8618ac21352878e1a4a1a94cc55908a14a5e3198234a50f151c94352958cf2114a949c78d0ede02320bbc1b701ea05da8bfc04322fd4a4604182cd01a54a3e85c852f0d421a5a3c1c43d09be1e0c038528d81e203d470d47838f06045a945c48f249d4a2608387d6a50f168429552858e9e1d823bac05f0ee94a0e2fd8218a5030164017527f8ba21c64378409785ca1aa404b82aea4fb0adc0ea828504d149ee06880bf24f301cc1175277837a04040a85275896210aa92ac4ab24a944360d9910d028149ce0df8391059a0eda938c39121910bc607280a285d30bc405e82e8a4df163c04e81aca4a71614929526d8b7a1792891c5bd224549ae2a992698b1216e2933c127064d49960978375064d498e2c28738a4c3161427a525f89a215d292ec0fb0315496e26584f4a4b31534921525786f61cb292ac3d5084d494e2dc9251a35a0f024efc5e3107a215a207c9df08ed10162028019081d493e07380a2a49b014c242924b879e101a924c7cf0625491e3768604a48b202c23b52438afe132c27b524185fa0e5291fc8131082178c36a84e0a47b132c27d523b841a0ca291cc375065548de26484f8a46b1bac30085ff00b20f442035233899213da918c3fd0c0948be4419136a45b09cc1ca521f902a1f724fec5c90d2927e62c0845d0ae527de2c189ce93bf212c40249cf830e15d24dfc5cd005d26a609984fa92cf17342e5802e8ac7132c2b9438b8ac627e43a4838b12cd158e2b1882d10a6202c03e80770d5a26fc4fb89cf08ea26a24e7c9f90b0e1a844fe49bf80fa01ec3404897825213da2b1d21f00fa01dc03d89bf13be166c4e789a90ac615dc2b986e10dce1d0c356889713ee48ae340922990b6488e4068474912f06fc16a889700ea01f403b807b0d7a034c39c868901ce39f22b1c9f90b36488c2b187430d0e27f63a2918713f9489e08881a0a44b1f0c14a522393f2488c2579220939f166c4fc89cf2447158c3a149cf8b36273c2b9845d08aa488616a86c4939f166c373874305aa273c22e84550d89273e2cd86e70e860b5444b80750aee47cc37381bf0e860b5435e84b901a526fe90f807900fa484c2af8561137e164425e84c3139e1c4c2a18527212613d290fc07900fa15f42c289df242626fa90ec7d90f31486e1398696a433202c416521785ee0e224a3c1e304f524c603e807b24290e2e1c585638e121d144fe438b80f201f403d87430b22166c2d083a3073a277c4e78931128e130c17c838b21b2158a90ac5bf0d05484e2608560a4230054109520f8b0215e2906c3cd084945468a88618a417014c05052098646015410c414380be142443490b50285481e3c38768a40b067404552038df21bd410c52018b9e1a528ffc0db08e200fc43951fd8b1206b28fdc0390866106c812d15700e1406e80f9025087a406a80fc433086e407a8fcc2c723ef0efc8e451f5808e02828f9c4a90d8947c62688572a3df06f4080818aa3db1aa424951eb8ada41ba8f4c10705fa062a8f3c0e923cb013484c51e389a215f42cb8572a3c30f342909190a3371a7c8cd51df8316063c0848572a3bb0bac8edc0d1097545b62eb916ca3b3163439c51d78e2a1d0a8eac3d907ae1bc28e9c8370b2947464458406a39f1294213514b854e452a8e6c8431056156a8e5c2fb0649472607682eea38f12c421651c580ce070c06951c380e2219e433808ca3831a8434d51bf8d7a1d0a881c787220546f60099098a37717242ff51b983860b1c1df833f076d46de0249098a36b0afc88b51b3838e0eda8d8c39b01a546be152869b0dda079c2e48327043146b616381c722b546ae0e390a6a353173c34d51a7878a10628d2c0f902a1468e02c8406a2e3070c0339170a343072c046919f8ed61e92884c32f221146761a783490de1429e16a90a6a32b12c48ca519b8b921a6a08ac08b022a46663c2876ca32f06640e551958a4210aa8c9c3cd0a2646462588424911b1d8c3c2878b111a01c23b8c03301ae1dc23d5c2f70705089e09f87ab044d463e09f90b3001d46361e68406a31700b42045189a156085a8c3c6f30e7146168958114a30714240a151818fc61b6a8bfc4df022d42462589090a2fb45741db517b86fe0eda8bcc58b0e7145de3a987c4a2eb0edc389915d85aa1d0a8a5c48f01454526073809ea25b17ec205511f81ce122c051511b879a102a858c08b21621dba889c6a3055d1dc6045877104d142c63d481ca911b045c29a813e91170f4c1e886f091130aa439c4887876e0b5443fc7130b421d0a43bc7d10f8921d626083e709c121ce03b911a90e3036488f486f80d642c2434c49922252186035915c90bf01dc8a5485980aa44b2038c05d00e105de03c8176811f01dc047426980f609a20bcc07902f105ee03c817a883b018c20e441b80c6106a045c0770115114e03e84528833018c20c442180c6108220fc063083d089e03082268287017c0a1413f80be04fa0a0c05f0281114603e8450811b01dc046426b80f609aa421c87f10dd1f5643f87d4907b21fc42148079116201a3ddc88b0f751d4643b8750904321dc410478590ee1e123fdc88722911d2e443874a8fcf221c3fd47e38fce1f8a3e7c7e70f9d1f0e3f387c28f631f9c3d847a18fce)) (q (ReplayFast.packedGroup 6 0x99c466490b86f60c4447c88bb0506030c05b80850026020c012919b0d42085c17592cd13ba4bd44d048cd81063aac466819903363b02466ceab00fe020c71181971ca922ee04280130106009404087390dc21be436f8e61240615e434d88bb119a242c49389e29177004c01292030df2020c44f88bb124f07ec1338d12919b01fc040817319ca33c40ce8d06916f46e444c815f004a0a0c42c80c3045a01fc04088b7114624b40b988cd124e02249788e3a919b030c012822d050602dc35286a1125e0bac97548b7a37222640af80250506216497788b7119a4bd445689a102e607f445252f580fe4bcc45a89e701120b7c0fe8e64a5e723844d6c07f010602040b98089114a39041428e3e919b0a0c7ae48b7804a0a0c42c80b702be46e444c810d01860bac977808500fe020c04088cd2336269c45b89dd13e202240b982df1c81233603f8081119a099c45d89ad1266022445292f19c7a08ec6a348cd85f20e0c3f0879f0e8a22fc4f38083010205cc0d088cd11494bbe14180c3016e1a9435082eb25d64bb63a289f0a5d7020c0fe88a51266099c7d38db304823e62499c93311754ba6227867ca5cf19642f252e5889e156a44cc085010215fc44c431192a20c4447c88c702e627ac2be8951062223e4463817325bf27ac966c0850102166c2bb51b98046004c1ba8138a35f16fc133844f0d0544962718f45862a362e3e7881a919b0a2c7ac48a580fe020c0408e3b1e8a0a1c7a34899899615e2188c31106a60dd4892891e8cf7004c012833786ea084a188c8f506a601fc0418375123e44ac0fa81ff05621a9c4fa40f7818201fc011808302a2229447c88cd259a4b3c07b835306ea46e41bd891f118e27ac0b9912b03ea07ec15588f481ef030445288f9119a008c0a892cf0e264b44463893b13d60be40b983850fc220bc07b86cf0da21c142b0855d13fe16443a186ad0d6e282496f844f11ea26d4354858725c503de45288f9119a03040118151259a4b44463893b05f24b3c4f58173070a1f843cf87df0f7e1f743ea883d0276021403f801301060204199833701ee06847248e3f021a0f0416b83111c760a5c47a91af1412091c1ab867b0bca247c10689f4862304340fa83110656247a07bc8a5119a03040118151259a4b4449d82f9027623e446392cf13d605cc1c287dd0faa0cdc19987e10f3e03dc0cf83570182008c0a892d1123e043419386ef0182008c0a892d1048a0f0408680811b0a056c8f38f3f09f23cec26f89ca81ef229446680c10046054496692d112760be409d88f9118e4b3c4f58173070a1f743ea8337066602040ce80f706ae247c1228d6107934a0c19540f781b223e446680c10046054496888c7033a229449d82f902764b3c4f58173070a1f743ea833706661f8441788150fc622640428075010602040a992e51b16365415e81db06ae247c09789cb0982139436d80f70aba0f2401f81b509324412972c8f9119a231c452893b05f204ec060802302a24b3c4f58173070a1f743ea8337048a0cca971c07f0026020c012873925c3480c15852df84ce0e2433f92d790a61f7a969c8450bc53d860fe926c9e6f099c0b98f609d5701fc04180811c7e3cdc0ce8eaa919b23e446688e18e8a22fa466d2d7114a008c06081510276233408692cf0e8a24dc4f3858505f21c040b989c7070a13043ee87d5102a0ccc39084e2919b03040118151114a4b5c96688cd237223827aec0c3016e0baa499c17313c523869678745126e279c0b9835f25a5233601180c102a24b3c3898737010a020c466869b0b9e1a643758741018a009c2a484270a4d233603f873701060abc01180c102a2021404088e1125a2334499817304ce3d742278587124d238609d82f90e0223843e9833325bb0d4c1e052cf810a020496748e1810a1ed41c2838302e6238413391e313c5238604291e311c14b5e01180c125ae15240a852db8b8a210a96cc7b50fa54b5e060802325ab3b0c0a852d380fe020479c8e43033a3aba941d09b078148de37c87389d8716842dc4e618046004c37c86f7027123e603f808121a5229601180c102a222940aa8e60914b23e44528ead80fe02040d248f98182008c0a888f91cc34b444a6c951128b1d144a648f9a5a623e401180c102aa05640ae81510186004c0128081045a3ab47308ec30222066c4a28d851e6a48dc11d82491e664a0c7a04ec39ac63afc12091b91d85398647c807f0026009470e8d491ca6044411d8249128a39447309283246d3ab603f8ead032e06646a28e21048246e47124ead91f201fc009802501023ab4088819d128a38f46a392370476092471d92831c993ab60408d611d5209048dc8eaca5a70de41ba89510e8e24f272fc19b1cbd4b46386854b0e594b3e26885a90af54b3606080c3076d4b2e16581e9045d4b2616292c2a58f014c0515091829a132427a852b212214b20f7c1ef03e21bc2962c6f103e20e52961c1e1045d4b0624d83cb0c2a108295fc0f50ee94af612d92af1fc14aee06d80e11a914ae6072829b01454ade0df839103154ad6259842aa567129425d52b183c609e2957d2af1bda09147ea52af84b208fc12b8dd0a55b13444e749a38b7e17a24c1d29101a602041ca4979930625e41f589a293070fbc1f38982a5571d1460b52a98e8e4a9e3a48cc4a54b1d2465a52a3981a) (q (ReplayFast.packedGroup 6 0x4c862c18187034d4c7e6cf82431b414c76124825b1ef54c6e2c187389dc33b846b482491dad4c666c59136a62f090411d8fb0a62b1a9c106924706494c4e034806705f60d42988c6a70c0d4c3e2e3863ca61b1c241df872aa617032c010847d0ad21192984c58303594c1e1e2842f08314c1600c8021004e00b483584f8a60742b421353018966109a97fcf8b04823e0a97ec48525f70f3c23252f98576036c88b52f78ada1f5a97ac1ed045905ee2ac817aa5e70f7437852f1817202dc1e78057005d4bbe2b7852ea5d7015c20452df835247f407d87d6a1a712bc34683dd08cd2dbe2a18ec292db41fc49bc85310591b4e42587c48d9f1bf437f87010da61b3c3a2874725be21743f18b6f0b4224dc4b683a3073a2dcc59f857d24be05c41c2496d8b42302c5a9857d24be0eb40b88385171924de43f82d5126e25b4609897116a61b0435b83b5075a034c60b8b8d07060e14133817102e62a7c8698a40926f21fc16a83a3074e0e745bd8937126a2cfc36086b707060e140698b7f04ce05c40b98a89145a434e04990d2a5bf4b7c5b7cb6f0746300296fc87f0d5a0b5496f92eb07460e9c5bd8937126a1b0435b80d316fe19f422784b916c54bae96f887f05aa1ab44b68c1312e22d4c36086b7076a034c60b867d089e12e45f352df90fe1ab497583a31826302c35b91e325be305a975c87f0d5a2dec5b986b723c62dfc96fc44b0cf917763e287cf0ea622142ee8724a59f019c0328168a59b01a4117802501a5434617c817321a14a7e3888742a497133420452498e1e19bc39452338dae0c5a8dcc3eb235316fc2f146d18da21b4c892515f86d643b27e5c3e90cb6178a7d3c3eb247d3e6622e84929ebf11cc7adc80d108d3d3e30085ff00b2492a77ec80b08f1277e2df89df0cf93b16180812306513b062df883f109619f2757c6af0b8a19f2756c6a9013a0aba755c01522bd399e0fe82dd052d39862a79242930f014c0534507810a020c8d4431186221c8428386f3018a030c0428083130e466c35386c50e721c243a185b10e5928166e38fd708663f624c3c3110a0e261c384850693f71c244c3c66f0e55141e0618025045a1c8418880c5010a020c283866d2336269c3628987126e27ec5078a0506be088c72acfcd1fb619e47f1498781860094116874513fe24ec504891f04461abc1ab8fe28a0f261c0618025045a0c44283893713f6253450745078e8a141a4a6c35f04463f82283c98701860094116894d0e420c4407b808113fe24ec382822305f23f847ab8f1906ae247c4d389f50b7a141c96789eb02e6231c0938eac8a0f27fc0628085004e020c21689d91fde14242838ff122a21d043578a090d461a624c3ce55130e27ec3298992930f3954332864f130d3956388864306221cac72a8a0f0cce264a72ac7450622190c3958d138cca2662683c5bf19e317944f8d249109126d60868316934f01fc04186a7041a0ac24d0c5510e591c86390894d93422532390c31111c223e44d38721062203dc47a88c7136a161c96f88f511f2231c0618083004a02040b989f11412099c7ad8efd065e08b47a749f18b0e1a8445a89e38dee1ce24dac0f70186021403f8083004a02044da808913e2099c50488b713d605cc4f1823519cb173c35b869c93e301fc04180811c7e05cc45b89ea93cf07f42f549dd8e161caa4d8c0250459269e390893b13430c44470492f8a9a427a470c709115b154c39647218e421d1449b47218622269c45688f911c21bdc9318745113201fc04089e702e624bc1338a050d4226c40448e430e42153c725492f810602047ad87210a9e3d7a456c9a711f222b4470831101ee4b3449787450106020445a89e7140a05cc1338ce4925f1d1406280c3010a01fc0138083004a02044d889e7011205cc71f89e304ce08d450286b70b9e4a7c34c48b5810a020c8cd807f004e004c35089a0915b0c444d388f9010a020c2be858713ba099c49788b5115a113c1af8ffc925f099c041808113e224bc672c35f1eb527c603f808301120d7c73d49dd934e23e42c3857d13b9278e7218e37065e38f24eec08500fe009c009808301021d1445f8a05138e279c4d8919b02e6022420689f107de39124d6c86b1267206427043379d8a3abc0cc8e2686230dec18883371266269e3a288ee9343102c2494933877e01fc04182af05561a9c009802506ea0862487c5e5121721143e548cd85ea0c5219bc37b06220cdc4a248b78afa4b32452c089089e399a44fc5850a8648ca33dcebd0332387a19bc8f90cf600941418013066e227c0618025045a02dc00980831f320efc4528fa6913f030c012822d050602dc04181fb113e22dc6e1824d05d63f2a45bc083077e268244fc15f06ea233444f48a5848242646d9467b81860a0c05b82eb04ce22dc1bd8311004a0a0c0428013010619ec48588a5042e466c4d3467b91f2099c39b8283010a020c040867b1266466c34c869b0e821bac2bd890f0b0e24ba499c57d1265268611d82371ba924be45681731341243e97992f513b9242e03f808105120a1472048bb83f607f448748b786f60c4447c88bb116e242c47088cd04ce24bc4d3c745140924be0b98283018602dc0428013010600948cd86a1042e0bac4d688a503fa269a496c1fd124f16fc2f2490b86f60c4447c88bb116e242c96688b513c6) (ReplayFast.packedGroup 6 0x23267dc7850f2933760ce91a090e70884032806b00ce369c086887302d1335601d80d91e7921ce110806500d637c4032806b0b6a381c05c80cb0976161c0338d7f036601a46e58cd923f2379c0708d6b0e72355c01d8872999317fc277c6eb09f5088667d8cdd044213bc03281631ac513be1108cfb00ca368a110cedb19f613bc66e822100d601940da8cc919aa37c46f7849d0b6e35b46bd8d6b1aa535ee3b980cb0172019402d801d00ee036401f877d057a12ec6eb846f011a06540cc92b71b1d35b6032806b1be2019c6bd8509093a3e42664ccfb19ba01ac0328cc902c635b26b5cd6b0e7121ce06580c9017201ac032805b003e12ec23786a90d4211fc13d8e031bb6126415e8873050e0bac6f34d6b819602e424784ba999333742778cfb0b6e332403290911ad610c46b885531d7135f6032805b1afa1df495d80d91aa135f615c8d7c9dcf12740da8f909993337467d873900ca058c6644d7d857a3752696c06700ca332c6be84311b0616dc3938d2c9db733ec66e806900ca371c0b18d669d4701940348cd11a5933ee66e806b00d23a8c67d8fd902c63b6a696ceb90e7133ee7518cdd00d63b9c2db8cfb1a5a1ce267dc5b700d6058c67d87389dcf3b9c21f8ea319ba3c94848806b1dde3fee3938eb89e4b3b9c01c8ea30442032c06480b900d6019c02d801f1e4a3b740dd84bb206a3e3423786a90d42123c24c80dd04f63a3c7fd82bd10e60a1c175900e9d73032c05c8eb8a6b30a2c0474ee79d4613bc66e806b205a058c77353558c1219ca991c5c70bfd3a8e219822109de337475185090a92154c9914ea380ce3c8c0b18ea2a64727543a289d2a3a7474c3f8509182c63372829c26720d141262db8ed3209113be81c84ef1da61ce2826c06700ca059a823c78f1f231f942ca4dc38d9e1c92277ccdd004200442778dc29c1b121c2c2840699bb337406580b91bf3161c25d47598eb213826fac435087637e266ec859044126ee4dd90470882412a4ddc43d087e417a4cdc433087210dc82a48598b2216e2110c2211336337442c8433086e37d44dd8433086e37d470680cb019202e477a84ba9beb37d42d990529377266c66e89bb10b13ca6100831b1d2b242c2f54e11819602e425d49bb886610dc4dd8e0d9da634d24ddc4370866032c06480b900d2019c02d801f0e7240e47948fe7203e3b7406f82b91f2212ec82681b308de1aa4350848f092e09ec74a89bb2005216666e899b00d638441108e0d1a7201a47f690370b66007c11d8fc710b24cc4904505d89021192824c7392073032c05c8489097540861b782ee9d4b1c6c8484e1199ba10f4110899b1c1a16cc06580c9017201ac25d8e111a663a9480d8ef5a1420baa752c06b00d209047f249bb806626ea708c0b9019612ec110899b19ba3bd4706c06b20ba10f475290489b87161c2034cdd9336019c032816d019602e466e84ba9b5738242178e009b0310bc6f34cdd8442266c70890211b0201ac0328cdd19b210bc66b4d81a07211bc2d980c9017201ac033806500b6007c9918e051b0236ac6df8dfd0366011439c8edd0d521a842478e0d05d609ec6ad84971bd6370c06c8eed10e54c8e81c85b326464254032806b1b7601a46e580c901721aa41759341846e379a991c0c9017201a4032842f1b9236e439c86a905d608dc6f250398022007c191932324064252810c2211336384477ac4891da64252778c7090e51370e034806505720adc6e14eed850e0a2c6d94ee985123752769c02100221bdc37a840a9c2301ac0328e111c0e10bc6ff8ea58b7237d60108011090e13cc203499b8442019475285b5133526ee14388729337058c6fa497992f2266c1f489ba9d4b08847698ea49dbb032c05c847f09753b4e219806b0b6a3b4a752c2210b6a3a92769c16320713a962db854f1d493b368fc90209d4b3a940b1902e9d7312ec35286749d4b0084008840b080e35be37a91649ac31bd4274c6a521090886032806b04424d5477642219ade10e421b82211dee16d477c42219ade10cc21b9359268201a4033805b1dea3b747528ee90b6e3b34778848908f6088475c8d610ae613a4896823b1da53bc601080110a9e101a110c0f503660374237847b09163bc47188497033208829acc06526a9077e2a4816883bb077c0ee8752a6af1c943a988789adf01946b7935580ce4d4e2da8168a6a31c44320534f8eb21c929a6c7f1222a42cc88b8005027d4d2e2e38600a6931bac372852c9bdb37b46e853478df242129a2c6750ce6171c3025343819202e433a86a705d521c603c88708c7f17ec904463b8c7e1b9431d53418042004437b86f5081633e28ccc437207544b601080112259088603b8033011a1db43b4878b0ff6088409e4f3d833a466272ed3411e7a066c72e5341833a065c723533f88ba1a5295fc3cb08a136160db92be9ac3031c00e9085031935266a48d631a8a06646b04d49a67e35240cd8d84a67f06740cb8d46a67b08042f5533b8bee10228ccc08d2332045a99cc7090e554cde2de85e2a66b1adc32053338e1e0dc439553318d4e1ce2997c353213d4cb61bd909ea3f71c3c1b9872c9e1714147854fd1878a47ea7d0cfa1049a3f42995d17706254ca611b823b1bd527c64f8926ca64f0bd40ff85bd24da4c9638290fc9bdb08dc6f653238022007c35286a90435)))) (q (q (ReplayFast.packedGroup 6 0x24721b8c28300ee01ec6d183711b4a21743e182929b4b19dc399807900fa01ec3408eaf12621a0c356838b121a16ec334870b253e4c3431c81c7073a0e944bc822d03da3d6401492f69b471d2447e4d958c963d826c7c2c50465000e01480150431000600180010012409219cc339046135f60f082309af747548e74d6d8b921a7c3004d6b8dde0d426b1d1a502dd357607380a49ab312bc16786910d89351e2d4925e9a73015409c4d2d9af6397c79f4d258b0a13da690c6570c9a198465c4d0f8e32171c31b4d098cc6193c62c4d038cca198c6294cdf991e0fbc6394cdd82124bda66dc06501c6429a669c0e323e933460f18216999b132c2ba4ccb8382497250fc6f11116285e2e9802e94230f3484549d58c424c024bcc1e9218d0a862fd8059042e0a840eb450d9f4209042864895a3ae0eda449c6a10baa116c34a4891912228440ff8a16912307ec0fe8a1e911b09cc156448d858a08ba209c07901ea06dc8824021804235b2110c58f035907760ce8d08804300840ee8221082610cc24680350b6e16d403380cb01721ce444890391e0e3cac71c80dd036a454c66e448d80ce3b4c681441380ce0194010888d03ba332c0eb90391a5908962c584fa82ef130427040219ad6008208cc56f0319016e01d80d919b900860108d6d0442077408c8177091a104c07885b5112a0f140218e1103660194237848100b602b424e8cdd1ab9016e034806500b6224c6e282251aa1224e0d980f100d201940708cdd1a9a224c6ae4895836601a40328dc91bca37fc15c80e10a1212743ba441380ca333476e81d682ef07746b68021091a046411080f1019201a4032805b003e22546d48dcd1bf637a40d983c50086038415c84130f261dac3a78d6303a637746de897924e209e46ca837f032e05da4bcc283053e48146ac48b1836603843ba489583ba35b4010848d0232088444a848d00ca16dc2da854f0aa622c40d981bb1b5922c645887390796125c0648065003e384423791ed0d4209ec4bc843113aa3ae46d749d580d201944ea8ea31ba127561e5849700ca016c1128d7d1aba1424773497980d2019402d8dc91b4a08946aa48b180ca1ccc37a8cd7092625e244ac49701e201a403285b51122337c6668cd119a6224e0dd850901c20ae43ba448d916201f40328893091a12042478cdb0e71224e03288930a9e224444a83e719ad22c603c807d00ee01946638d471ab24c2c76e873888271e243bb8413027d04660108d6d111a04640ee41d9a16a108208cc0650232076406580b9097622c42abc5b721410766670843119ad046639393430cea16dc37a8738804335b40ee80b9002210cc01081191ad6343c0ec8f872296075a0ecc0691ad609047bf4119804207742198069023235ac7bf41198042077421c84331ada223408c90491a1e3e54393934303af16dc39c41198042077411081d7048210e40788e571f1608ec08c8f7683af00840ee843304823e1a010cd6d0b6e077421c8433044235b444681d7048206cc06e803501e2032401080110b6a153c2ab81d9080e11bc66e89d51a6647e474549d581ba032405c878b0f4e073c11d83b905de3a348968e6483b306cc07881d90f161e9c0e581cf033a0ee48e48e848aaf06cc06e80c9017200446b581d90f161e9c0e581cf047606541dc809f05de34a44448fb283b334cc76641d7836603740ee84390866088401a8d6d01e201a42da854f0a92154c0eb81d91a66349469c8fe883b3037405c806900221e2c3d381cb032a028404f848f09163fac69088892689075e6b685b50366088407881dd00d2075c7388fe9033a440c69941d79ada16d40d98533044203c40ee806900b60084008840708de11ec6c78da3225a337473a8e771cc6125c1e585091a6627543c4878f1b861fbc3a787f510f611440ec81d710d2155c37e886c9b4703c473c8ff11aa6481c6994d8f80ee01f473a411981ae00d40108011003e17ec08c8409042e1e1423782830eda217a3acc4c10eb135fe26d86f09af706740cb8e4a9adb088408692ce844b00ec03b80f10366354c06c876d0ed21e2c3a887fb044a04f269cd0391a7135ae81c8ed31a73032c05c84bb090e1ce2699c1bb0a1204fa691c47b211a346692184068233004400f912d0bf6086426e830f02313426145808a90e710fc69941dd80d607747c6887323f23e22461c48d0e7122c606480b905d521ce43981dd00d601a41208f80915f162439c488d8442043482641dd83ba06cc033806b036a3cbc1108065021a4d4a286c23b1f69077643982211ada1e9c0ee8d0901ba00d4035806900ce143478b8d2301e222344488fec8a1b01940868067047614340b488918b6e35aa286c06b0022007c9018d1883bb21cc11080350f4a1dac086806b00d2019c032805b23fa34e444881690a66153c2a48553115e22c446184bf0dfe199c392888110f21fe440e84430a1a0f9c1f080f11aa61d3c0ee8e729adb21cc06e81cb1a73031c0ca801d00d608844398d091cba06342be819d1d1e34e481c8e93087a10fc74d8ffb1d3934e60358ced0e7134260cb819500d6031c05c801d002202842c3848b1a12063469c8d331ad534e605c8011014212042c3806b087a35b43708d390b6a15ca6b6c0b9002202842c38d6a9a1301ac6848d6a9aa706746a94d6380f6076c3a74d5381b2) (q (ReplayFast.packedGroup 6 0x162c1ff89a89fe3265449c8355004136f64b989211b7a254a7f4d0d907113e8659c874716013e6616182809f23006410c4f8d9b1613827c5c10d06293e263a38c169eff134c0174f618b0e461a79fc7170a4d3cf638885c70c81220e44187aa9e5f20644234f2b87ba0f3c2ff4f258dd61b942934f17837a04040c64f0790f643bc40983151ddf1b642714edb8cd2171c76d4ee78cd24c8a703c7051c0d3b762df89029db71c2c31b4ed386c20d5c5a94ecd805e0c2c75cc4d50de13a96260921321ae1382751c7c91055209e41392269d3b1b7439c4e8f9ac605b2745c01f01920a0273bc2e5056539d690b8883226539c6648874917e5399657b8749163d185e20a86168d07210c42b86829cc70fac8624e5f884a190272bc3551199393e1ac88cc9c971f3c4664e47880238e610786049c2329dc0888c949c0f210c42b4e0396021d2459b4dffa13205a26f7c05f221937a61ac8b509bbb195c8dc4dd783d20b2c1404dcd81f604e26dec359004136b632289f09b53162496f4da780da4af26d2c5152535368e06c90b083bb03840ee4d538e664b8266ed31d25fd336e03b92f8929b19444a64a0381ba072a4fec5451d49050e0dd814293db01fc66d488d8d4622324f0c03d26b126ee12293169337266c4dd417b837205ea4edc5811f31274607692b2939f152476149cd81da0baa4dec03b240921a60318868932f160c4cb433983d60ce208cc1c1023126be01d8d52916b161c45a49ab86f626824d2c64524d925e6169929692af160c95648e981ce452a42fc0d710bd238e34f89fc91b7070466e48c9824e457a340c37b25a1103e0e091ea87171a3c866437185964202052c0a50d021a7c4f78371081e01dc03e807b0d4623b4100829511921f02052c68106e201e403e807700f6280c052838b1cfa392446d88ed11c61f7c486839112950e2e05283710d0223a4207846f0e6e255c47688e30f3a1f7c486894b12f222f41c5897b133f128c234497980f201dc0d08111021a2714251846908ce132c1e784fa871701e403b8979133a034425784ab04f609f401681f108d6061c2ba8e3d1c9e391c373838a933b11a4233802d07b6273c13f498b8e6e1d0c37383910ae902961b8868111d2262c0738a0311b6103c237873700f201f496380a50146013c47688e30fbe20b4486894b132e27942b09213097a13ec4e24997830e15da4c5c3710d02039c207846f12ae028c00c89858946119a4bdc737030e15d4377839492af280c46dc8db081d243603c807b242d23a63408a0306e21a04474438b8c2a19041c548e9881e164446d807900fa23b4471882d0abe166c4f248e380ee01ec3df81fb0529236e03e80770d4e27bc498885b1193203423b83e913211a061b888c911b61a0403c807d0b22238c2af859b13c1238e207807d00ee20b446fc80b08e9236e464859100f201f446f855f105a202c46d48df8d3e1a8c464837100ee01ec46d880f0f86166c47488d911bd236e1b8840f00ee01f423a48c986e21cdc46485b891b3080414a48c98d02103c46c88c911b6238c34f898b00fa01dc1f3847510122054862854913a1238e03e8077130a0f9c23a8809102a43142a489cc91b714cc207807d00ee0fbc23b8809107a205427086d512052326207807d00ee01ec4e086a30d3e236c4de820111920a5246cc681081e01f403b854d11b21a7c47186a312ae25ec1f48475101220f4486497b8e8a265a4abc6570caa265a486c5eb04022432471c74513e523663a28a068d03103c46c807900fa01dc03d88e312621a0475786830d5a0e2c2dd86d5253e255c23a859b100a276c86a856092af1c4494f86a7121a2506334872b0e5218e431b82d1067a12c4289920d0c0624460f0822c91c7103c03e80772451236603e807700f648ac03b807b11b21b2414948d980fa01dc464d2230f81103e03c807d00ee01ec464869f0d4e1a944d589af11b2238c34086830dae1b2414987b90fb20e243a4840f12ad238e03b807b10ba1f0c4a048c9919201dc03d89a50d521a8447189ef13da24444a0c2df0525244603c807d00f61ee486a884b0d023abc34186ad07161b5494f856111d3166c4ed48c980ee01ec46488e9135e1a8450188ed12620804912885c91d31aa44d748c9919223a435186a9122226aa464c8c900ee01ec10082950f72212c498897b0d42262a474c8d90d4223a4488c9310b7e215c41e8902921b1d14479490383fe4b9a464c8c912061a8c35088d89207232448149058e6e368a481c657120a1aa448189aa920b23a4481c9310b7e215c41e81ff0bc9232632b807900fa01dc03d8201052a1ef43dc87c9107a435442585e50bd624c436a86d707d6158418c8745021a23243508a07138249644f048c9933e267492c89b2881f0e744a0437186e2245c464890300fa01dc35386a30d522434488890507d2103c4984da389ea1b9c39648c985be23221b8c91706e22444351869f0d42368c464890d120a1ef40fe8659107a369c2f543719b4a21743e18da906e20e2a6d4cda510aa218c357864f0d990dc66d28857107a0dc446486a70d52243448285bf0cb2178c6d3c3e912050dc63a2891d00ee01ec1b88291267207f4334890c9b4b1d1448e807d1d5e24c41c5890d0cd21a9c99c83711191368e03b807b0d461a7c464890d03fa0a421b8c3710e8a) (ReplayFast.packedGroup 6 0x138440b884503fa17a24d6c5890d56461a4adc6430aa63bc2475c3ef28a1004600888eb289e256c37c8969135a1d241d68a00a54b16fc1104a01998a2b54653943b170616fca0c42218e0e088496749ad91d6513c4ad86f912d22fdc60c8c030b7e0eb45aa870705ea26b44e9c3eb17b925a6582895f8e922cea4add3a9012a4fc41d7817f12b61d24505897a92b70ebc0bf93a912e625ea48acbf70e923252475c095119f4a94606401f96ea50649bc4011812a1bcc1d693f1075e256c0089457003e1d2447589d31402507c49a401f919e25a4490941f12bd0046a2c87492842007c0088915289a0d4c9ea5459a842007c00888fb289a254e4a983530041515e0bf93a912f5256e04a86f312b64fc28bbcab70e922a524e1c74916d245dc63e495b92b61d244e1942092b7256ca10545598121d246585363a8aa1d2464b936316e551565a5936317f1514e5f68749190951461f58c1e9fe33fc44b9544f8982130c63f544d842e0c92a25c02112a550860bf9403a75248361d7897b897212dc0694095a75216240c3859b26ea0ec44cb920d075e007c4bd80952806034a4d4c6ef135124de49b9074a1cf078c87351eba8420c4a4d1c20123d6268aa24c7170de2285e2e88a16a86b1c04a1a5447a6ee00ba9c1c3df270551161fb84faa88701642049441805a085a9e1c591278550fe606835516e950f61b08c0ca8772cec9678b82a87319d431e54378fce1da2933c35324cd50d617a83590ea626b42ee887906261784392532b85ea0d64995543390f650464208813124e50442715431810e399aa17cd8b09c94fd69fa89a2a85b4f3c3e2486b8e0e0bd4435542b87de0fac6135429a77a11e2a13c533284b20640bb54238aa23bc2a10c90b1345507e100936299e31c24778872d0c860d4c678536385ea16fc25f87070db61dfc3e7884506264d8c493541da43211ca3aec75d107d20de05a88370b2545de10082f509861c1c8bb92e0a8371d4c41f8926a8331c1c110c2f522ed026e04d8220a82f0fac4d6541585ea1c1c42147ff82e2069a3a8c75109361ffc22854138c864cf2a08c10d03ea0ca2a07c129281b154427b52c5a58a4dd2a05c7c3109126a64d483f7272d5026970890b124d501e1008d06a80b171438286af0c33088c30c54038b5611542bb5401a4264ffe49b867ca7fb00b426d53fb89ca3cbc8d453f9889e11ca9fbc20126194d6622783ef02ee3a9440b817110a64d641ca53f1a6ea0e5401493f0a7eb435441f53f3a3aa10b29f8c02d09b607ba9f7c17727db3cbc2f553eb87de4da29f4c2fd27a54f9e16f86cca24b0bd42609124a75700b49d553e585a64bd29f1c703097e26b29f0d0bb27bf049c19449418b8e25029eec6ad0b224b9a9edc37726714f661708a92a7af134c82653d58042263a9e9c37524cd4f4687f87eca79f43542ae53cd82620844194535f85ea07ec9af53cb8b8a0f9c4d64989804226229e4c1e10c794f1e2568466a78b0f9c86253c38d5a1d0a867d0cf20e94f062e3860286670bd419953bf8b22156a9dec80b102d4eee2609074a773005c016840692af16a44ab53b787f218129dac363168d4ece38086fd169d2b661af836715b14ec616f828ea75f0bd43808330a75b0d949c9c35727252b7e5908af706ba2b7a480c02112014eae01484db27194ea6040802526e94e9e23493a5895a12bc97353a38b8a1abc33f53a18e021bfc570539f8cc2193459a539d85860394175539b8cc6199c58853998ca22cca9cbc309061600ba9cac1ad01c605a29c9c36116a940968128492a203045c88081caa7230df40b3538f879e119a9c6c6f506121734378538b85e60c4a9c4c66913b94e1e09481aca70b07ec1895383897a13d29c0c63d0c7212cc2124c4fa156084a432c81510c911ae1e7846a8cab4e0432a8661189d4e0665d865b18b54dfe027809ea6fb242c936537b86c230629bccac5181a4b3c5ba53778e32174c3785375872a0b3413d53718f9220f418c93710bd141f683e8724a6e71c5c378537187be043427d536f8afe132c02c805509f54da69b491a8a6db12fc9b5c3eb23724da64998846a6cf13049b2c4bf19314d8e1a9864326714d8638290ce8fe720e43f9535f86ae0c4a9aec05908154d6e1f7923e933b043418d498b8dba1b7c31b497b8e6e25ec4ce84af13154d6613292149e8b3d1427353538222475c4d15343802e44ea991c2f522ee395a98ec2f50e0a1d4a98bc2231f4910063038601080226fa4bec02112f94c3617a8312a617242c18d52ff8e320d42386c54b0e1a1ca297cc5710de148360c3920ca5ef1c6c0a6852aa5e7196c8dc52e78e121d0a46fc8df0f954b8617a835506254b3e17a835504020c4a95ec4771eb617a295dc80b08e54ab61a99338a5370144053529785ea0d64189522b897e138a914c3db25e5489611180891cdd488e0d98774a41b15d43708738a40f1b9c2ba520580a202828fac33110ee23328f5c90b0631475e42388490f9e20648a583189bd30d8c6f4514b8db21392896c0e7014144368778e4ea20b13640c485749c97044472550cd87de430a863c30324fd42d61ea84ab08cd42c63a3891aa14f0e54848c1bf0319209e4139212a103162c23d84a309ea1334265846ca09b1c4c37850498e16190281ac0bf08d94096251846c9ff7195432b8c5c9353))) (q (ReplayFast.packedGroup 6 0x360c2848e089e433c842849026a8373b1419482ff005d506612682371b8d503e1be9040a81737dc9fad01704823f829f8c71b09aa0c1c37853d5a7aa2fda87ac71b21e94fbe093832a9bc73f3c4dd8de2a7c30c34378400180c600029eac36116414abe957825d04b2091c6e253b58b12461a9d4c0fd01fe1bc29c9c6a30e7147ae8f58fcf0492378a9b4c5830ae54d8e06980931b514d6626c8574a5570d8460d520d85920bba8f5c24304b6371a8d8cad91cc93fc637a8b0c9ccb4e4c575835b16092b661b28ad896470e648d8426184460982586c6a3115d26a604982e5055d26264fb89971303135c2334095873a0252492cb270a722c4204ac3ad0022249404a497da76a1c741ac8ade924b14cc2c489250dee1ce42c48129164524962998589120b3b0c480c7450e8e2f6c600853517e923c65e7853917d5235623f8738812b3e8400885330b12025446a88f111ea240448289a90dde13d2480ca0115722b0429a8ab091ab025400885330e121cb41a988d5120102567d08011012a255c5008533124a24542c4897d0dde0bcc37189ad12d21ce48f58201091e513c2dc81a9035a16440b8810d0aba3a8c18c497d9fe24d62492c589120a1bbc17984f709ea3fc408683df135228244d1891e812b004429987090e5a0d4c04a8989120349ac47c81c72419025600885330e121cb41a98ef10c86282c7d08589230e16fc732897d1202025437782f3135a501c58684c10b72164424781a9035a05c4086855d27f620ac1f5884315b61c1c585490192020084492941f130139962998589255624124bec0110a661c2439683531de2190c505897d012a0bcca038e64812b1c24379809528424fc292bc7170c713f2e93b81689f43162437c8739091e049c0d648f79d2a0c4a008c39d0022162447b86ef24ae225a6dec5bf1f9523de1d688f6982f49dc0d348f791ee3e8438e80110dee162439c86ab26b236f41b1932a91ef0eb400886f70b1250ec7d08c1711ee4d669d483b12419235601088d49f131d147c4532b8e8a4f5247bc8f712020d7447d52ab8dde503a952d3f520e9499e567820116693e862c480110dee1ce43559257182e24143778896920b0ec41d783ad0b121bdc39c93a912f62dbc2dc873f09123fc427a89050e5212f41a98643120200844c4892513023e8446a52578a9e00428bbc3cd085139c62df867c9bd319246614c17802204d437b85890e721aac2a78b23891213f24cac0211329177643d872480230e740088b230dde0bf41818c170e8e2fcc4d685dc982f2c8c18182fd0dde00446f487470e8a2d4c58189ad182e13046054de9938600422eecb0118122a745a882011bd20bd4260870106261f342ee9424982f16fca1a4b23812a2c8c0088e710e8e1b3c5818bf51816305c54f8201098216fc99583ad16a539c63a280109647004404a874716464aaa701c7470e8a2a7a591c7450e8e1b3c4e18c0b0982197493394330e492aee26084bf17f1270e3a2874717e9007e1f79430802300444e1801f140316244e7401f873a0c0c17e86ef135a255c4b48abb0b7e007ca278a0124ad007e64c84bf003d2aee63f8ab919262dac5fb8c8709864a92542c5530e51270e4e18a0b8b4249aa4e1c9c306060bf437486ef135a274c7388e0328aa282c56887491539282e1008a0b18b62dfc60b83eb259e362c0bb4a0b8e922f641f5865727dd270e37489d3138616fc18182fd05e61bbc4d68a0b09822a149b48749157e2abc55d8a88950b16fc54282010aa633c2542c4c10b7e2a145938b1115d22aee3839416950b1d247338af2941716fc5058abb150a2b0c8bb8aa8961b16fc5918b2b15c62c348bbc4bf0e0e43f46ee4a0b941608049b14a0b95f61d2459549c386060bf450589c28c2f1abc30b49c3a2ee514c2df8e6513862fac5e78bf5168e130c32b8fa094171bbc4d6c59b13ed004650589ad00224a9e1ce8957a54e3062008d3e1141600444d6839d12ae0eb4a0584c126b230a47338c78a8171624a2691eaa7c3004450589ad12ae324c6318c87089e30d41f48473101220f432f91a89417282c008537995aa080459d5257981a306c92b8bdca6d32a6454f8a9324af130473350bfa17e3f0a7f8cff1123547ae5628b2d16ea312c100943f05ea0fac8f54a0b8b4249ac1d893a9075e0e744bd89730e92282a7d0c7071f1b16fc10082f52835399e1f5865726d1274e2a9925680230e7400887090e2a274ca0c944f1cce3e3463f8ab919262fdc9528b6a9ccf1c244e99419289e1c449bc8fa11cce2b4c63b8cc107de13846cac817108a3652733c7110e124d645f48ab518e6049c8fe80871b2a502c73353798e12513c3888ab91926318c5908c8f27c205c49bc9074a8331c4438480951966321c64c8c6b195e12fc32593ea94030c3c3a48a00a80743f44d249d38e120254467944f122a1c44a01874913a63062a01c3b10e12282ca015379905620f46ca49d39836305432289d326d1004600889ad26f2513ca0c8915075a3e36a288ad3183231dc5c083ef1f1a4b3aa28c5bf26b22fa455a8c6704422d92a0cc011135a4de42c494191f42513637c943b8d561ce2a18c3eb18513e8658c93591f4150669bc944f012a2ae46498bf718c62c8437c93f102e241d441687bf024e50c48fe5379812a32cc6438ac5193231ac2df84bf07de) (q (ReplayFast.packedGroup 6 0x379ca9591611eca3ba2a95cdc1086e3f22a6cc033007a3702a6bca1d0e8a286a776d52109e213b444b4de7886a11047768de6a6771614a9084f11d8628427b9c0f5027d3d2e31f8f4b2a4213c48708f7302da04a41bd8a529ee704a43a28a509ecb548c11d850d086e3f4a7a5d52121c205547b248bf9e9622fa7b2c58509e23d92774c03d22c23ba40454f658b72071476183a31d1d3d2e3a288c69e9307bc13c4f05837e0e448ef4f038a721bfc33383650e4a43c49c24efb895a4bea6cbc1b329b107a60f48623045d18fe31f95209b2715540c6463f873a18fa6b9c1ef219118fe2c284f10b72065466586f71df603648708199094e3bfc02b83b909ba1ce41e0848902aa35cc0d981cf0f4e20847618a110c7e364c6cb8f730a0a17dc29f8f018e3a19d231fc0571e023dcc21b85f71e961024016863e9e033d947a48241227e3d526b9cf031ae63c0422083cd26763c127b3c61f0de13d2e6cb8f67049a3d2a7b9cf73086e10d46cd4f739b2e10e47b94f499b263d241268f649e0335cc78184371e013bfe39c84892a513bee2c2952109e216e4276819921c2535ca9583c102aa54b46b98eff0dee0e9439f836f25ea090477d552daa42161427885b9038e06541ce925caa57548427889e3091216142dc84a72a5303b425d54d78b0a548427885b9032a43841dc84dd29ae070407d859b0319549e282853ca9af06cc09d819901b2535c0e787a70ec62084a91853d09fe14145088d92aa4b0f2c24b841a93c716144f15523806601c2a6bc0d91b2e3c0c01981b329ae073aa90d0e12a39547e05d80cf0975547644f85850a9e05bc2dc816909ee0dbc0e2951b820a0542a8cc4a3271d544600a9510aa2f0be41c255158382062aa89c7930f4954460158408aa1f00b4015830d11155436025821904261a9c2ff550b8d464ed2a84c5c70cd21802a83c1e9059608b2a82c0e9058a0bba9e3c3cf278d538634f94e0aa0715f42cd857495eb0b4c1194add95ea2d141b18adc95eb0d741ac8af4aa03044446654ff829a05b243bc87725c1523ea0f802f023a0c9aa33c36b05f6523ca3354fd8e261d0c2d494fb895a1192a7cc6ef0dd214aaa45c6f9291553de2c981790f2620d2a7ac4630ae50da61b491ca9cff016473f546786d6519aa79c5a9204d53c686c855ca7eb01b48f593f4a9df15647a9400f878e011400754ed8a3e14640f754a383da08c21a1c03501e6065c06e8179294601c219cc339085a4fcc0168343046153ae0dd850328e953a624e9306a9cf03ac03281c722b1539624b83cb0831470e07981b102f109f621e8471238507c613e827903e21a52501c1b51405538e08081188f0700d43c151838376460aa70c5c90d2d33362bf8ccca9bf204c3fb4dad83fe36b2a6ec5cf243527de373873f13ed225e2c68896a9b712fc28554d981ba0724a6bd12900e1535617b8752a9a70bcc3a954d185f20cc2918c6a709de181290dc6a32435077601d81dc9c8f1aa472349ed8d4a48c24f0c1c713d9036e06d89e093b71a844ed49bd81b226f2a67c57d1a8d06162c18184a93b1a9ca4e525b8afe496a5b7c58516dd5336387837311594d3602f934c92831c2c4a054cb836651d2a64c2e505c6034aa61c84513cd52ee2e88424a2bb1c248ae4b51a9762d443a48b7ea977530c1bd94baa98f21fc1d394c5874a12a406980ed0781530e47094baa96b1694a5a54c1822244daa5fc057080d52f62a78d24a9772e043a28b7ea9730e9c1d280d2a96f153c2dc54b589521d0aa59c2b305620b8c1404e77812639daa58c69706e21902709c07f010a124a702c081010a15e26fec99b1bfa3814709414f829e14b4a31852aa95f05141a854ad81c6028aa55c5cb07f617faa4cd49917ed52a630386010b96101a4bec97d15bd529e3a38994a94b15249a454a38f261d82318c6310de1528626084e4a93f1c6431e549d8b9a081c300549b860e1f5aa4ccbdd0a6a300aa4bc36706ca2bcaa4ac3611631524e1b28af4a92350f4596548f83c243d2a46c36515f5522e17d927ea913099c14748f191e2521e29b853b17a151e67df8e9105123ffa9acc7cf110a1c927fbcaf507ce2bca7f9c5970b713eb61fd84cd09f53ae638b8eb89f53020404183949d133fcc7d4828b1cf539fe04294789cd339a47fb8e8905123ee2734ce69050a0a2c73f4e699cd20a1c7d64185830a4d62a42c2c305921a5aa41c2670705520602c85fea8ff078c13f547d85fa0c9aa3dc1bf0fad48460149210a8f30f3c017547789461192a3ac0f1027d51ce1668280a87750ec54042698cf209a2a38c3db08c951be03381c3020a3dfc0a8546d825251ae2a784fca02737cc80982411fb951a61b08b34a8cf43d4a32c2d1045d518e2588426a8c3099c5674d858a123612702c4311c09517e2c184d9030a517c9e38578a8bf160c9b4857508ce06148565365a89e4d94643545d830215d2a2dc7191c121bc2911c0f12445378e1e6941e9377378c6db89bb1f395166594945786c2300a9bdd37b167151561b3836515f1514e1b2836715ed51460fd825ea89b07ec899543f820a1bc2a1dcaf104ce2ce2a19c71b1d7150c630086ed0649509630086ed0b9617341949421824200baa0fc2ff060200ba704c3051c11447e029911ea83307140b6502789a24da26f1d4191bc53826183802e9b07) (ReplayFast.packedGroup 6 0x30c0128643045a565a477c74911dd353e03f80831173353c45c8d4b050a354245cc287051236d2455c8b90ca622aaacdc6a7055d566605b801b0182031406189b12b2f171c388863cab2b030c0608721076d178670f85e11c51564e278840aab2325dc3a48a0eab1f0d844bb524181060204920515592b636ca0bdc86922aa05ea6d9c9f50cb2283a6a7cd4f1b660a2c6ea555b8e22173caad44018d4a1002ac6c02d00560c32a8ac6a50bfd5056261844f282a215c33e44ef8b160ff427789ec9d170ac41598e8b0ef1483e01584d7241e54542b9445588aa16642b9558b8b9200ac139830b2436466c1ca84af03121192ac3c083010a466a71cc6a7080638e2446c273111a55ce158957181ca0282a98c5cd040e27b21c9c3930de1515e3a28c00a233458c0b34f5b87de46a2774c29b22312b7e3a48b0481ef03dc5904a4988ae1a52412c0f1037604fa2cfc36528ad03de1f78b18808355cc299810d0dea1bcc37b86f9008205bc0b4882509be03dc2cf837d077256246888d37080a11bcac58ee919dd167e37986f9029a0dbc594874715f103de299810d008205a40b787351eb629240d6953124ee040407b86f30df20df403387350b72039c2cf8597164651ea524c97d104a044456f853b14913d6e0868533008205bc0b4814d06de3d6cab8874715bd3d6e0868533008205bc1b78169029a209426f95730dea1bcc7ad81ff2b0d562e37a86f32b153d6e39a81ad010e1bd43798f5b2b17122c33a8d369eb71bd43798f5b2b0f32743a38bfa9eb71bcc68b8be10e8e319a68bc4791eb617aa667c6d7062525f639a89ce90a307fc89547c78f8e1f4a3adc75b10a12096299810d008205a439a86f50dee1be42dc897d2b0e30ac412908b23c200b400c8219199e10f468b4825ab1220924bec533021a01040b487350b721bd437985210cea209602095731a22338469d803501ba10dc03888250a790e7e06e807080830434020958b0a660d4c0b58735073e25f2ac5d5732b150106ab980412b17137cac490e11a6d562637a86f30ce9561e37a86f70df231ec0ff8b1a9a2b1be437a804b0432078c10a873322c6426c1574d018fd6207a020c0411a0245cc6864d0181d644448b190991a2a339c018815901b206748808d00808355cc37a86f30082561c8b186751a6233bc0ac80d9033a440468255878dea1bcc33a8d10a2af455ca7255858902039c25184baab071cd476155818b7a43f687e85e2aaff2fdcabec74517e955ee0da805aaaef30cc3a28c3492fb1bcc37b86f912fa0534abb8c7eaaf3122c905557582222c6256fc6f30df255d24bec97d15be2dac1aa8bf6aaef1bdc47886f92aee0d8c29d8b1aaaef1bdc37c88f106c62c2aabacb290de61bdc63f811114c93ea63a48c1081ef1b8c7d480f6aae755cc32e865f0cb21bcc62f5573aae61bd437995750a76199465f55758dea1bcc62986630dea3142ab9c6f50de61bdcab98c8b0cce30baab9c6f30dee197432f8c34aae31bdc37c8beb15f2044451d556f85ee55b61338388a4af19d492b556b8d46173c34b427784e609dc10b46198e0a1862ab4d13928a120ee41d87c4aacf173cab2c6b70d2d558e07d8118a3b31bdc8ec556183fe0d5c17a8d06aabf1904aac83470de107ae16890f9045a07ac192555d8a2642a2aacc2d125e907b60f69558aab71adc31b518b802e462aaacc2d1068e08b2aabc04f014d5556168833d25e9554e353820d2695554635b88e2aa9f1a9c300494192824b9aaa6c58b07fa13d2aa5c6b725cd12d625a84ad2401552638886b70c71551e26894708c2f193430b4dedaa8e37b46e05547aa8e090411d8fbaaa8f3e941268fd4aa8b017406f82b70169550e39b81a8aa831bdc2bf8738aa7f46b4973510181e206cc880553d8362368aa9dc57d0b120632a9cc737055d52b602394acaa5f014492752f9853a0ba23aec4c10b7e0fbc2f1844f0eb94b9626192e49e734be41ca4e43aa5e390c0cd8f38aa6f1a94303553581f603fc2ba55338b1a13eaa98c735034d54be0ce8e42aa5b06740cb8e3caa570b4411654d1859e0a0299dc70525ab088ca684f65894a10aa79dcf6525aa3cec80b82371fc14b5696a824f047a3f3a96acfb104863e727b2cf6504b2094c1238f9a9ecb3cec11c824b1fa93cee7dd8fa5047e3efa72dc58b09f93916722819b032e396a722ce45033a3cea754cea91c55396672c8e20873f16e42538f6501d60e7a8ded1ad233f03ac8de439f838a019c1cf91bd01a53b2e0758ebfa116006484c4eb79c5e3adc0cc8eca9d673ac40cc8ec69d533b240cc8eb29cb33aa40cc8ebe9c8739640cb8e429e3f3d2c78f4f6581d63d948b0c01521313d060ce819b1e8140e60fd81fd16613d962dc81c525a92a1e7b28ae503f62a1a7b2c1ff03fa29e27a5c6510cba198c65b4f1f9e3e32fc3278cb89e3f192c32c8cc29dff197c65f4ee981b206744d7919f03a126c64d880d28c7f090473c4037806e01c22f9c9e31dda4cec7a583b90c7e03640e887a50ed61e9c3b1952121c20e742f94de79e3e35e421b8f1c8be7161427885b90dee129c77f83c109da17ca4dfc033011517ce81c8489094e015c25d80b707461cfc4df802b275217cc20449bf80ae379c44586f1137e10226f3c057010e0c7ca87830d13a6102485581ef03da1a9c2fb94d71cd2))))) (q (q (q (ReplayFast.packedGroup 6 0xa62113c1bf1c3601e470e80dd038e38c40e18e19001a3884066849d0482361471282bd1c4608ec1138e1ea3a70f544ea5021854a075a14cce231c4a089e14c89cc83df07bc14041d9801a0924710414988f612ea0a0c629045d00360d780bb019a050470c81c51c6200340a482331222387c0ac815b1c4e38bc11382531c6a38cc25091e50c5238a48e98e2a829305040a48e18828307640a0800c83b303341168017017642640064141828202ec81086230c5238d4715849f065a0762810ce33204238941d0c24f2b69050605d80cd24f100360668d45001a4b0c1198e1f04a20cf4713400d801a070c70c400dab9638cc3118e350c5238ac24f8d4502820034165c1c71c6105066a280bb019a08b40f08e1f049a38941778d4504a2389c12683bf1c49003671585091c6a18240d7832d02821e3c3fa95c9084201bc004800d0eaa0aec15f8e251c460e8416555cb9a8a033412a825d1c3e389c19e8910844f03340a48159122208cc7138e1f0c46089a8e9c50123a653a2ae4c509083d37be9a68def00f6002471184210c124b2aae3d43308495716196822cab8742646a244b3896610b2ae0c0ed1c4956fe0e18150ab7b0cf412e8e26ab2f0adc15f8e251c6a03b4254914ea04303a484c80e9058a38cc810804b233f387c1298e2683b30b440758e1d0366467c870909929ce38a400b8e31078a08bc284860903b14ffe70e81b30472092c8cf8e211c4a479c16880e92686426471493ff065a005c1e2822f0c12539c718850903b307640a0422784a638ca003d597097500160028007044d56eeadd80eb1a8956ee31182551c6556e63a08e30a87f0d2c0a88103287d20ce4198594ab4313fc28495a0ab6f0b446718029020e56dc37894330e2e08d2adbc02905a218b411755b5a222387aad8c0eb222256c2ad9c04b2b63387c11b8e25047256be8fc8e26ab5b18a493d8426ab53019407480d2ab4b0914710433b82b60cea885c2b9057a38948858e22a6e7127424f93731c610cee19d80ed01d638946a2816f06820d161208e20867705340a4806719c656946a2816f06820d1419d8e212b5238acad5d1d5211556a624a8497093e38b471a808501a60b24ad3c2411c4956960a6814900ce12540ac8e271d7e38ac24b849f1c5a38d404280d305a60b24710823f1c494a06445928083d30ad415b82b90576388c71081e91c69568e1dd81ceab43054470c407381d601caaccce1f049e38929ffc49d2b3238c2983d30727fd567e9748e20a6874d0c84c42cb8596567605d82eeab3708dc1208e1f22e63512a8cc47b2a31566624b8e2d010a539aacbc47b1c5151760708e1ca817093470f53ffa1c238a29fac5b51c5d4dce3a08e34a63f037470e52e9a136387c957c1590472389a917c019211d47ae30a83c5093e10828aad22f22693e96151911e9f031a9c9a24f55812606b219bce43066d3cce5fb8a4302222c12770c58328b93af637a86f903c2086275bc019084d3aa602c840c9d4f013c09c4e9f80ae04e2697c6f30df20df48d88d2e9cfb4b2c96482b09ce71bcc37c837d236234c2732d0990032394e2a4908a9ca31dd49a68e3f801a10626dbcdb71f7e3f8411d8df69b6f38fc124823d1b6d38fe7ce82551b8d38367068fa504ba36c2706c25104a63742705c1bf0729357ea3884652b1a1bc231fc63f1abe35441218d4c9abf092412d8e6c8c7f3a3431f8d5e9b5f4abc8f5940a8acf07042b3818e99bb337498f8dae9ae3059406049b19dc226c46b882411dbd37b6083818a936326c41218d66818337b470680c11c1637b470680c11b6938366f6824f04aa08f46e24e0b848636c2285c4150986142a2b2c17321b9120e24185651df5375622780891d3d25ae2e292e891a713249b9401b8036234c331899291a7199c00d48a99152234a4b2c0891cf5256625f853709c525263528dd4915322a44b5896512b224f4133808500fe020c04080891cfa38fc2278173129134b66968eb69bab162c1fe8e1292e31d1c3a289709b6701fc04191129a27113c9ff855a9363092412d8ed68037006c06280270c8626c438684248a0f1a8c2834d0f8d5242124d8cd13141d239e37486ed0c6d231e04484788037256c00d436d80fe020c1b682ae8cf719ec75348ab9ca23ccc0cd8ebc86db01fc0098083004a1a9c10c82aa8183092412d82551f35006e47c88ab12a20eb41b6825d11562544920839d018a030c060801b016e190c4d8837d05de4fd2455c8c714120db412a825b0492030c0128643115608bc1168db30b8e343c35688e711ea099ca4487b90fb2212c477c67f0dae0e0a473c6f5004e004c35387391c1a17fa46bd44d22ce5222463d5871b6522ae46388ab00fe02047398f5503323e02455c36d08722662307c60f1c1521de0cd8e5286db21dc8aa88ab233e561c04183ad11ce0db45048a0f12a223d416f82671ba90db600980250c864ccc99c836d0426353c47788d29157030c05b83a305dd21de8aa86432b32235c7ae8877073a0c4243bd1550d4e269c8cf88770e1201fc04086430e521cac0b181a51a9222aa43bc07f010624ec4ff891f1cca25dc382822305ea0ac419881f510ed235e8cf88d69cbb397475448d7a2aa565cace88e72482235a473c07f0106566a46bc013004a084c6a788e70ca6235aacec0c301820c441db5597a2aa) (ReplayFast.packedGroup 6 0x3b477a406986965692004c2c5001238ac1178609001a01a471a82cb263e3f42034c069001a188c719801b00090026162800d028238cc00d8860800b03b4134400199c600ac1a08e2b02f6386c08381090002125424f849d092e38d47188e2d0ade18bc2364001800a38c40048000803b566c710400980123884163868e80130b440028e31000300241a08e2b020a386400e8023001a129c70e80d3036603ac6a280010a0a4fd2000c0051c6205ec70d83411c56041470c80b301de1dd4000807d086638b4714856f2119002600e8023001a03548ac40058052001471082d12b8a001471082d1020a38640dd83411c5614240bd8e1b0212041c05980ef0052338c8c1878f0fea050c893807b00fa00247118e2d08420e443048dd7046a1a4c1a686f0828700a40a18609045d0016197959b1c4a0d04715823d1c6a185416381051c3206ec28480b301de050c0029126865f3874acd8e25068238ac0bd8e1b020a386405980ef002a0cb41978e27077e49cc711807b0b2a035406e95c28b2b06ec2848774847b566c71281051c3206ec1a08e2b0a1202cc07782c90c5a1dd40bd8e1b005600a403d807d1c4638b4257869105020624236417b847a05ec71a801d00460034164859501da034a2cac17b095238d211ece2528ba041470c81b7016601e402f823d0efa1f940bd8e350e8238c41a08e2b020a386428481b70b2908f60bd8e35068238ac24e95b882f718c4710817b0c6a389411e86271a8918d6163817b868238ac3188e210c2a041470c80ef003a008c00686370c6a0354a2e814301a6389419784a70946389c7188e2d077e45ec0bd46358c62388431a868fab36389231ac1051c3218c47108635065e47dc7134635868218d47154637868238ac24f86311c4218540828e19036e01e405980ef065a1d540a1c3411c56041470c80ef003a008c00680d501a6129c2518e31028638b2318c0290c6e18c4a2e848d1c4918c631b868f00520514318468f868238ac00e8023001a125424f849d1c6a38c4169915b01a603ac15c8d448c6f0d04715802905a218dc116832d26e618c231bc609068238ac0828e1901de00740118029001a0354a2e80d31c4a129c251913b1c6238b419681428c6b127c318c1051c3201e40db80ef01661d52313c2c72b4d0d0625280150682423c6a2434186823894015842704823884314825b1c650d061638023001a21820a2c32d046104160a28105058e3892082d59b1c4218c46a2802902060414671825b04ae38cc71383410462189c7b34631828a02f48b0423d846e08f20a2c1451c42566c712863125d23512318c2452b5d18be346873b0de118b600e8023001a03548984145828a18c2085c62f0c6a1bc2059c0b31c6a18b435b8e51056a00a411740b38c5a394415a80290d5a0afc15d8e231c4a02cc116822f24021a8c97c839704f102ce72882b5005208b431682bf1c461a4c15d8e250d5a042c7158e51016602ac15a802919c60c1c1a686f109b208bc30486370d1e0a646a2468f9fa24234714410b8c5a3944671810b1c5a25e43478e3492f300ac01489790c661a34183910a8d1f0ad47288029045a042c71684ab0c5a0afc71186930056338c18395c6821718b472882b50052112c884830706961a3c0858e35057e388c86486a3240208ba085c02b0c6612cc26a95b70215442ea1984b28d1f4424728834b060e00ac011800d0d1e129471183910216135421251099ca20ad4318c029045918b672882b5005208b4728862d1c6a0afc71183ad1bad18b62548e51056a00740118029001a034c31682811c460adc71295a91a8a08bc31195bb1c66387cade87da8c5b008c15a801d1ca200ac00a802919c64e5c884822f0c5a18c2884c02b06fe394415a80ef0052041426c81091c3211b470d8e2d221218243198e2b02f656e2884c3ad0469394600e8e211b0b0b0471a800d0952442a347d597057a38821d0c73d0d1e1bc2165c49f093638ac716808510c10ae671282d304b638cc31192c328150a660769099053256cc710429981da426400c91731c3e54149a195ad06960dbc7158e1927fe389a134c2c9226108f68b98e1e844f0afc13441d9a7ea07641138e251c6603ac1d04227894e04f6075800d1c66006c8a7813d1c41076603281d9237a38920ecd0e122e6387c07584a703b238ac032800d1c520f1421782271c5a0214069823d0496389a11ec1e91c3a038470f81591c3206cc282823d093e38d416982371c4108f69a68418844f07647158e29085e07a470e80e100fa125c1138e2702b238640d985051ca1089e8b9824b1c3d076691784b128c656c471086291c66006c00680eb2222453cacc413d847a090c70f909b1c4900360068e21017607646a2813d1c6608f4ada413d9c3a00347108ce3035e389415c80e1027906be05d80cd05d641e4a8f413d838e38c40d7813d00f206fc70d41af893a3614715413d83b235148b98e1f001a388403081af016a42cc1138e19027a0b2a113c00d255e388209ec13d037e4a3209ec1d91a8a003471081af027a04fc19785031c4e059471741d9801a38840e181bf1c32386c0ec90b32212389c8fc95a683b3076471981c71c6206fc70e80dd044e38ac6c28e1b00f200347108061035e08ec70f82990169361625084991c6a474c7164299801a388406682bd0572)) (q (ReplayFast.packedGroup 6 0x3bd696988169d97194c1118fee9d6f19a49994e898222139a73ed0e102d117962f2890b1c4139469bd836506ce2c021aece5116062cec1ae8ae89ca339445a98363170539461aa8359183538d61b5948f025643b2719d4b90b5716ac8df4e3183f607f45974e2f8d6e480434e86a306e138b6081830c9c57162c27a4e2980ae564a713d2111a713896ac691d49c47193ca024def955e386c6f74e2185ee0c624d2d30b1349387e0ff930b120538760ff864b26fa0c6a396c3250dd21cb249bc44f126e19f270dc70913a538660b995169c1b1c244d54def8e922a4a6f4c6a12109042634f81089bc7080442090ef199e17924d1c3df021a268a243c70d06f9091e12384869b6f50ac61983e918c136861f78d9c9b3f06cc0e546db8b7a1c0c36d4d9d85ee23da6c2c5c902f61a9408489db00a20a7c8a44d458c462bd2690c7110b4a1b043a149f18c8e27c2035c06b1bc534060c58191038215ca00ec49b0039338e8ea842492f30b448d94869805200b49dc8401081520e614582871f5520ce1ba8324815b14f440f88210fd61e9c20c80b1015a072a400c49d0a021064680853c8fcb070c16883b68b2712642c9478f887a280c894839e8f0703cc3c1475b89324a623aac1a9009e069a0d5c05500a206aa39dc26727451c8e07f8f7e8d1f09ccac58ff1214d186696a875b0c3118de33f92d7070518d635191868c630d5c171462f85f6522ca23462d92ce0834117462781f606322f3c04f2259178602780a08b3b47542144595810e09941574243841a1cdc1219247065113ce26c84d72111125634d82b1095e4bf2123cdb7048e383213fcd2104fe32fa243cdb71c1a091411c8dc088db167477044578d424cfa229c6dd214109fe2ed8d211bd109e6016827904fe0b3c44942e383fe0b8c18d441b8836114c6d0823b1ef5114e12682371b3d106e7bb8d9d04823dd21ddc03f01b206649498178869b00a400a8216868b1a8c13982b08683210487792330bc90cee383865d0a6e25641af934e8673507c194432f8c061bb419442ed87de178a112c3ff04490b8e48585e685970bec1b590f4858b07fc68342c384ce3ffa15cc4a3090211a20a1c1431d1a39ac1428e80853b0c0ca4d42998dea4cc2134c2671d11097635484ba84b3113ca0e92e4849f0bdc100956f04ce23640cd83188493044498c84e684870fec20184f3283504861808121247508f61469167062508be353860483d314dc86641d98d4609cc34d417b88ba47020a2c20b026e0ca209ec0e10279050e0a18ff905123eea0a1c28b050e3eba085c1bf0349041616482ec803b0f1c94a400d88ae00263509200800f0df439381688003001c05c80b7021635140008ce3001a3884082833d068e0d34713825704a2389470f81e1003a00247144105800e042c6a290f91c3e0934ae0406985fa0ca200ec1e12501003634780ed000f001c00e80070216351412682570285001e7128145000e12940828e35001a01ac3bc8e23057e37e44e8846f03b207a423f84891c5a38a424d8679078e114c40088390d69001e0ec814519c638ac03481051c6a12ec6fc817b000e0bac237849f021635141618e2303d211fc2448e2d1c5219e421984530ffa106a003c3cb078a001c716417b897637e485040699c56034411791c903b205140bd8e210216351470e80dd092a034406580c500ba0004006810522b6128c6c28e351c6238b40da807d222e445496088692b423864034836f1c4d05ee11e8737028a076424a8e331cfa188c0bd824904863872124d5070fb60ac2121c10b1a8a037439b82291fa238a42438585072e10142fd94b2847b0344175422f81a20bac068810b1a8a07a417782a51c3e09441df8e2683d3338c39c41d983b2388430481e9241a38d430a8e2b24aa274484984a505d237e48f641e983d20b1c17541e9828a076471082e30c1200340828e350c2a38ac2528861004e109a0ecc609028a38cc16292c925960bac15886a70cdd05160858d450492095412e8e210287387c89f8e268217042c0ec8e24821703ac0858e35028638cc00d8065001a12a40a241d9821638d40a18e33003601940068004828b034c16982431c41042e07581431c66042c304860b1c561834710909924f63ada09ec2bb222d042e0a18e33021638ac8708e29086204f4717849f078a106c3f8882301d644442f081d91c6214042a087231c4e05642948c3b278230e209ec0eb028638cc0b29111233d042e25281431c66006c032800119c604f47128243049e09647108e1f1c4e012c0f0802f079a0f5c1ec950d063a042c37882310e360ce209ec13d02870a740a280eb21320064ad68142828b07a4a2e8643020a38d41178e191c3a076471884a1036638ac8478509002e01349a68e2923d60f1471084210c1205146f7422f8c86041471a822f02b2389c0ec8e31094208f427f8e1d0532389413488330f450a7614c8e2484d35174ad1423d9c3a06d40ec8e30845f05647138ecb1c56000400681510676056c7178e1d03b238c40da8501045e3894a2e83bb039e1e9c88a9306845f0d2cacf417b81da173c06884a305d6480414e869c828756c471041098b921812082c10901d635140828e2505720d12084c1051c4a38cc254800d021200720a0c3cd13a904261698623259904162548ce301da0b24059c4bb1bf2) (q (ReplayFast.packedGroup 6 0x30d400f8c52a9eb0084a4294f5005d57162be93268d1b15f42cd86eb0dca15cc3469420ab8715fc2a69326a2db00848b654dd8afe153c99354318d6e5372a10c59b0e854cae2c0916a989b193c32c8c4ca64f166c2dc48ef8e221d0c35688ee9ef71adc94f4ed78e922f746b4c66f1de10cf619e9506999f0fdc71549398722063a49ac0210262508248dc5cf0d461a741b890488c2f171430b43f3878a0fca0e8c20d0d4e50c2065c6a50195073635080cb8b0e48da064c2f5062d02e6667832881671a8c34b40a99dae35a411d8ed080cf074405481cc80cb0fac2de8f7a8043019c1a98065126a008406580c901720e8c49c835712361be405983c0932b022414b49358e8a019c01083a306be24d2033c06726562652033d32700cb019c032855302d94c9e1bd8020a47b192c9934f138afe48f266ec23b1e2518fe66e819d0c7d57062aa8464a29715540bc4ccf8dde13ea4c7c6a723b1254e8a5831491f721048778ccf120500864a983530042263c47d54a7813a512e35482b2a1631a9c9da495391f62384a5390b112a623ec3a388e111f60d6c49c50b191f62384858836111f5263e3a4898ea6270fac87e4d819bca36046f54973847e36d24a9c715262524861f78ef491f725cca2589212b82512c4b9895326260d9447d55c18e2a25cca25892186be24824b9c9730e12254c4568972ab7b173caddc6b726a156e61268dceab6f16f432285e2849f20fc42487d90f861f3c12755b5899641ba9f2c4c30ac9239e37686e90dde18f49f288e6a4cb04bc93286ef297956ce34a869b059e3d22ad8c2cd03dd56be7d887271f7156b635b894099931a941fe858b19913fee2c684fc9dff1bdc9d484ed21d507862e681e10c0122ae289816a8cf722ac33d46558caa32f47fd8cc4915722ac0ce81971c75394e34a94b280e701cc1a5c049211d01ce039834b1dfe394c0b555a99d2206747c7407380e654aaad3c7c329113bfe84780170f2d340e77f865d1a06199c6284effab4e3bfc62f55a78cb2340aad2c0890001568e20584070d4a4d2aad0cb132b3f1d14588559ba2b609daaccce89022247daacbd59717b61d145ee55978e8e1d2462f559391e2300c29a8bf69c9301dc03e8e488ad715ac2569470ab2325c4ac8557998221d2465f554983c25192aa2c2dd05c22b52a91c745181d543649388451102370aa82c58509f953a683584faa9bf537c1ad835f1805537e5b88367169152de169822c89f3047c27c4e3589862fb21edc08507b638d2a4dc745174d5256378948589b25212a45c589034d521626b802ea8bf517c5bc83671699517e1af835b18215176a2e8a2706be290aa2ec35b06ce28ba1edc3db2915511e3a394458e8a2f9aa19ca2328570d84521541da5562ceaa0dd49517d13c7602f80631e395036607865d1835502e07f8d38a80b15f47f953ff89da42929fac5c50d5e344a4d0cd391d3e1812387c3730e1e26829d7c49124154e760ec84af24354e5e05d80bd0b3622529becca7082a330a6c1cd831c294dee35185d704e21a5a9bbc273222537b60df838f1bd9476e05e91daa287450c39253738dee45e2957d059200a19e482750a3a55e428a784c1b503763c22984c59b253d0456079819b022944e689c81a4820f06940d6858328f5031e6f68107018e16048f5941ea2734c240c947fda37a1ff4a724ccba272098a2b3c8db1996159c27b534f898605cc49b534d8a6a4314a6f8442a69307fc32c8d9ca687338c320533faa9a1bac4f6531f8ce635b298cc53302d54c2e0b99154a60f362c86f52d9aa2e4b648e952f9a90a4722974c6b724014b562e3822ea5a712bc23252cd8a663b0a428c17310a14b2e03f82aaa5931e9c88452c184ca55aa95fc02b003204e2957d46326911aee35d9200a53305cc2608b3ca52b4a543d34b3da9e2545a56bcad7144a044459e52958f163dca949d0c11d3d4a362649260a4f74c6486f43898f6a0e2293cc0d9011d17666f685d90315494e17b82c4a48f2ebc519811115dd48ce0df917ca41f0a0415550d3a1a615ca8fbcd8b0631351e2688d47209a06fc6f641ef8dd21b8c37781ee8b5f16bc94e51ed820656fa680cd010af1041e0838190823f047c096802ea21306c48844e2f8b9e38ba1a1c1b106851e3e01c878e91a71bdc46951eb88b2483a8e9c35b2675470e03d9544a25300a489440958bb60252008c5db0021369e1208da6a37b125c95f51bb8b0a50322cec6df0b39114e2c384528fcb0d2c3f2429b85364e72873c29f21cd04160768104a33f162ca2244558afa11528cbc5cf2a91460e06b9522a2f71404a745161832e470a2b1c57f0ac5456e34f91ba832706f40c9515981ce55e28a7c58528d50a860f182a0a2631c2c72f441380be104a896c54f24a544a600a945e9b4f0b5c6d3512786b24eba182c30526ed442e10a821903c654e2875c05521d5442606c91969ee706dc7b949bf850e26fa0a4c4a3029143b60df92909ad71b9c6b5459d8dca1bb42ce42d185a208ca77ac5bd0c8e14dc77a50a79e5e430a842c70b1db64c3c9a582d312213bd677a90c29ff31efc14b4fab82e215e27bfd4cd02a13dee77a8e629673546c8d284f6912f153c44b47ff821a1ffa59bc5c713d921d629d887496032cdc59c8b370e121d244e98b0096731d1459c4f758a9214a27b3c585296d) (ReplayFast.packedGroup 6 0x11346248c5b1a060f7622783ef07b91136ae7802103da10141768c5307de113400d8655089e348423486cb0d8e4074828951f000911361f7844d0a1f113c7af91a8889b1d1462e43dd8eba4f0c4ef4377a6c602eca5c42ed9e3e19ac1bb8c5307de0bb46248c5b18be315c2278ef513be30fc356887e85db573caf184c107de56dc176817102e60f7452642ed9eda0bb40c98f2c86ef2e745cc8b97173e2e6c22783ef0d5e277a0f6c1ed089a143c3098c1f184e30746108c2309820dda309c61303da113428789fb186630bc6188b57179e246c99c933306a6357a5abcc2d13f707b4226850f03262d5c1f789fb18923114adb8847103235a429984e1219a12f49438c3693f707b4226850f13f613045ab83ef0c2607b4226850f2be22d5c1f781ed089a143c6264b57aa4a113248dc1ed089a143c337461383da113428790491721143e38486f32a96173c46d81c125121bc2226c1ed089a1adc2e787110e86071c46d947b251200ac37894fb0e661a52226d5d32aee07b43358f1f032605c42028c5307de3cb422683ef1892315c1769336889b064c1f78f2d2bc60fbc0b895b72b9e0bb64238819107e4354260921302ee1574272844d0a0606ec82394ea83db07b437086e70dd61bbc30991bf05da552c35b92e91c5e339448d86a321924754a7684b122610bb60f68613097a0bb46138c2118460dde33793390e922f34999837716ae48f458342ed83da184c25e82ed185e30c46168bcf0cde4ce4999837716b248f458442ed83da184c8df850f209212f4a9283ef1b2a315c1768533209e13826cac3ef209236546b485330cde138499c881706a60ddc42295b726922c3a6cad5dd26c219143f9450f83da184c8df8d950dc218d46b495e725ce432428793fd80524ff2824cb9920922e4a309c61328e319d469e5427abca2e7a69ed55b232e14bc7174613aba6184cabb46b582e602240d0461383da3c7c33586eb080a184c39b8c5307de46fc35a869518921d0469e51bf8dce51c42b591be8c2707b478f866b0c2612f42028c5307de2936acb8a4d18be315c37e85bd21fa0e8c17c8b5e949b578c7b695b70e8a211c625881902e61394529810d034d184e2028b9917262e5c5d08b9b07de3bd4af48b951a7a51c41c0c6bd10fd07b61c087370c2629342e792e90a5e07b2526c613149a309c33793390e920dec5e64a4d8c2629345c98c33185e30c4337933906a61d245e793331abf0ddc5ac8b0905f236b2526c6131abe0fbc8248a4d1892315c26095ee949b184c6af83ef149a3114adb8847103235a429990c30a8e30da526cd5f0cb20e043098d5f20920fbc202866f1de23db4299817302ee205c42295b70b1229329b0c3ef080a19bc77885b11a7941261f78b97173e2e6caf595b69abf54943094c438e923142309c3810e6a1cdc30987110b9e1adc97488eb8a5e557a309d5d3070255dc3358f1f080a310c2978c5307de3db4ae888eb0c26509a621c66b1e3e101462983ef1eda1ad462488eb973e05cc2c48a508d6b573c1f78f6d1a7a57a4309c17307bb1d142c48a5287031ad4225852f07021bcc38493a508ca0f7437882f303da184c60f8c27183a308461184c10b7a1d245e687390d0e4b9c1d1859116ae4d842ad41ed8de61c2437886b703da4122309d3a508ca0f7438486f311d630b43098bce985b1d2461948eb889630b46218c49188a23acadb8847101a11dc0438635155202240d48a4a985b112c6af8c2cabe3315caf7c2ed0a6605dc827c817108a192c99b4d5f87de35a429981772576205a616d3a508ca0f7438486f318a21d245ea8613a09e0e8c6af4381aba61ad429783810cea556a1c0c6b50a5e5744abb8c2d0cd63c7c20284c10c262e7c62f8c5718a236dc37e85bd1eda40141c090fc8c271304616866b1e3e101462983ef1eda412c80294270702184caf1c74518b1184e69b85bd21fa184c39c868720b1509e1f78ba1173657a477a95b7172a211c38994270a4d30b634595770cd63c7c20295e318a51ad661686b50e123654af6cc270e92274c5e64d958c6a1c246ca932598921d24924c9d317a5365667295251b2a2e4c6198c31154a16f43a48bcf1ad2151c61584c30e06413c58482f70402500a6cac4c107de57b45cf8aaf18ae3654176cc570b7a3bc4924864316be0bb417c93249b2b14cc6ca8176abdb1c244e98c4d989a1d245eb93372bd7211c40c81770a6635a2a92c70918a21d244e98bd493f70dec4fd504f86ee27ea35acc2d2ba6339420295d11e3e19ac62995770cee13041f790051a7a3db4827844d2bd20e043a0869d20b216ec2ea82bf21fa518c82586130d6a5492af4c3ef17422e6c77a85a11729579e34487388fe71d245eb46b58fe61ad2af2c7451741578e1f795e19a6e1ce2aefcc492bbb1d245e955db98661d245e755d98e0616f48c055d798a257563a48bd4ab972e7c3a48b84985b0b3461687330d463d243888709212e1cfcae595d398521d1461355cbab96574662495cf8e8a312aae5cf1f080a34f400f95cb2b9b1d1461955cb87de314a69ed057209e15647b64c5398a61d146284d0b8ab230da616d187080a1ce436f86950e821adc78f866b1a7a342c6a08d370ab2310c4758c2cab93029c4c380510211571e61f8aaf18a2309c5af92cf1b164332782c58108ba05ec7828576803f)))) (q (q (ReplayFast.packedGroup 6 0x16145b793270b722f445e98591098605cc59e4851a74a565c84f8379213e0d4c99981ed264e1d245cf8c5114a22c444288c48a64f161499353eb8e22285c37853dd8996540a9d2c1ed0a9a565a449c6b7112502e627d80b9099e13341058205005d4d8ea8f917c9127224c212955aa6c30e8caca9046a6b71cf434e53438b4a169c1d28ed0a66707b47949290a64b3d540695291825216342a781ad223e3fea794c1290b1a1bdc39c854f0b723d542d2825c9bdf13dc27a810d1bde0f7c7945289aa1e1022943c6b70ef5042e085917ca50318f49c0926bab1a338a928c6eb0dde4d0a91fc0d301ce47f290fc1bf2a3e123caa151ad8b1a225c094854f0b72236c0d351ab831a189c1a6806887e31d145af41ed83da0e741f851318e8a30fa77fc379213d00860108efea25b0084a74510f80425252876c02129090f6e01083da89f3008427c50eb804243aa08fc021023d439601090eca11300849284e33804238ca121c02104850ce6010833889e70084279462d804218b2434c02110d11c8e0108722942f008450b506d80425122317c0210c5d41ae010910ea0d300849404e7f804239fa002c02100094146010945a92cf00844b34ecd80423b32827c0212a7d412601094c8a08f0084a5c4fbd8042531a7afc021291d3cb60109424964700845914ed38042507a704c0211c113b460109362880300842004a1f8042287a3bcc0210ef136560109290930700844c14d69804244b260ec0212355279e01091ac8b87008484440d38042034a017c021005d1706010906a8ab70084836444d90aa2132209d52f23f90fc6aed8021089a25545ed8bd52b2e07b46af8af3183a28dc0888553299a23847788b4306a6190c337956103fe387ca808d2117b21b542e085c30f961f141d794312a961adcae288450f7e4354549821505d216442d38bd313ce0b7c9d88ed10aba034c0aa855b07e23c347de82bf01aa126c2094c1d8de616245058c4d17a22f3425f83ef0aa649ac77895c50b22169425d80e70c862f4c0ff81a90bd605c49e7883e889b1134acb86f30e9231445288d5f1622044460e85872142177c5578c3f040212fc2a994cd1de22d7c769866f042a0ba4321822128120b746f18d210b76316c76887ad0d6e4afc12f821f22613076226874914a207b4acb8d5f162204446288db7183a30fc2a392d1075a50141a98b5f18925404260942e983b29445888111097e139440d87cf1cae30726afc37911c1310e2ea93d6889b07b4acb86f30b12282c6218c4d0e9236dc8728b11089a542c1d68aaf2b8e2d7c96785330f963bc44229412889b1bcc2c48c4d184e316c2268c490b36265c9d2898899e31aa491b4c53a2da486a4bdc02112f531368508de9012926062cd9503130215da622c81912b130de97485cf186342a43204c2d8b7a1c0ca014c2b84ce23ba5ccc2f90b7e099c31b49df8e922f424ccd1df0aed24fe01094c483db24fc0f6897f8aa6571249fc93f12fe2664acb497fab2e1d1449f8021132625fa49fd5772b2e314c0f695c50a6624fc6138c5f0d9e277c68185dda6b617724efc3a306be2d7a49fc1ed2b2e57141d18c53127e1d14614801f16c20be468185330afa166c5cc929f1ef61ab462e89df27d6112c25e857297330e8c5b0857d18b216f438289cf21fa12fc6204a4d80423484a5c493fa84e2e4c5cc893f03da2e7cae58c2b172200842cd915d149930ae1f7859b0afa177c9938b950a6612fc8618817108a56dc5cd954b173a19649f54c2182e64b625abc5cf2961256e35095648bbf151c76141ed8bbe386c0f64613a43e545a0f6d5db0bbe256c2ef81ed2b96184c5ab8709185631445578b1105ee08042c385531de233c4761866f0b7616fc6108c5a98571c24aea874915262bcc2c382f70402154ca668a850cde33c47618b432ac216ec5ec8c218d424ba435b90a929613076a668b5e8c272d5c30995de8ebb1d7449346138982575c60e8aaf299a2d7c17c8c2118b61a849a38a5102e64a64a8b85910fba552c62b85bd0c25308617c85bf04ce41a431b87dd0d5a210c43f8707187d30762608c1d0e922a4c2c38c21146e05cc2608b3d0b22308e2a985b898430be49a38a0b0d422f445ec87070b7e099c42187dd070530763a48b59a99a2d0a5abc6f320f1177eabb8d032b2e07b42ef8998949b0e9c4bd4999933227ee010897f874e0e944bd45df83da565c629942712fe1d146248b110bbe0e8c5af45df89821c041ac858713f650d4392914310f6177c91f49fb8a6614dc7618c3e92ff509c37c8745189213041d18b5f05f21c0483b86a10d52316c55785bf0ea620fc496491b8d520274158475dab4e2122365c2f90e02210a309c70510850bb622789de83db0bb438481ed2bd90dde01083a729920f020f6c2ed0e124c9436581ed05da184c384875d0b7e11344bf8c330e922f3c48d8377148e05cc4fd84bd098630ac43f85470b421c34310852693f741d441883a30fc6545c5ac491b9866113c6188d691d5e151c42b8c2b09861c0c42182f907462d62226c44f07de130422686431de214cc0bb88171022214c86a8e7127ba156a3aec1ed05da1c2462d874913a62f621bbc0211a424ed435583a506ed1b2ea9282ec8c272e745cc8b93172e2e7c32c844d87de113c3ae93dd13bd0bb6ae9957703da1014176871118a6) (q (ReplayFast.packedGroup 6 0x13b4a5f4ba387d60fa45d142258df201ac83641238dde467c17f8123044a3b4a4c1c3b1075e260a71ace3517d557e62668122abef16248fe80fb035141c639b86f1275241c2afacbfb12b22fba4c4cd210e22166c4c48981030245f2887c711221d340605d8d00aadb0be4ab655f3825e227a178c2a305e1191e6078647182550363a2940cabcb05b4af295beabe30d9c1af8b52abdf113c8e655ed82222562af5c53714c54886910887eabd3322429b8c9aabcf56d41ca55e582de03e40b655cd85ea2cfa79ac12700d13966105812b00d1239e37188e690ef3964a9688771e6953b62e2844f17092db637e8b6c8ca319743288bbea4bf134492f857323de42d4294541f9bda06fc9e4d25d064d434e0e381c30a51156e9e4855a87e30fc46844b8585f22e125b6c6ff0e022db2428c57d10a140de2e28c5a90a31b948694661825e01a21f8c3f1283e190c2e38661293a006c71c85c10d4e52ac9f843f18cce1c74acb86612522190c330866703da40dc2e383f10e8a316c6138a510e2234845b7839d2b9a30fca768b9f18920be442843f18cce531c1f855e38af2490aaeed4ab2989574e3549372ab9b16144c08ded293d40de2e3954a9be740dc21c8df2a737039c902507382e655ba330d0730cce1c74acb941f0cc2190caa9939b0cce1a9c37a94c70e3e22bcae9559f8dea22ba330c66120e7199cae646618cce1c74acb87450cc2199ca0f85c70dea531c00d86432b3e082410887112bb657742c483a5045a0e7431c95e3063a0c8c88786f1034e41cca3d55e380360f041d38004abbb309ca638b5f06be2abc52880a701120dd41ce947f29da39eaaedc6f50d4a41daadbd47b0302166c8be55a389aa170aacfd41f0cc2531c1ba864327821bd400d83250656015c03588e6a697447c8fe4661ab3e198438e95968cc3567ca0f94c70e3a190c330835d2bb64d2cacf8661284d4d2e29d8661283e171ca6386430e8e2d4c17a934b03ea4c343e688192b46162486189cf2b6d4d2e9e0934b07be1a947a2810d23fa014c92755dba84e1c741ae853b0b8e1d1c5a98a4105ea04447a295a387be0f9ca8a8be6ab3f1c7c333959f0e8a576c333941f298e190c62d8b5f155e0d64ad1858903ea4c343e587c50f7e1f64aee95df873a2e7aaeec2672ade0a540b880870351576e333941f298e1c7432195a12ba7171c3a286f516be29441ac82f5022254047a287cd07be20642ff90df12b21cdc62495d3187d568e38886f527824d2c35295a3079a239c44555a3ab4652fc02991fcaa1f543c20355d78972411aaeac57d139d574e1ce8d46aba315247d54c45a982044462287cc98f714e429d8c7aa38f122420250d38dd6166c8699420896712cc8e38742ab971d1c5c655c787f25452a12c745284956de5e886611801569ea70919b0d7a1192abbc05100aa06b2ab2c5c7261e0f349c054c787461d1ca6346638e8e198c3288c129eeb05347ba414f89aa053aa4ac3fb2929552e1fe9514a98f199ca6351f18b5247c2167c2cf256154fe9b491eeaa4b2c5c580844f165553b6331866718b62e7c1338aaea9d743840b754e98782279c2dc54c9819a02ec1754d098cce1c74684865118ad531e3318bdaa92b171c2019494a98b17049f8c11f29791c6e37a85c927e1053e38d814ea147172c85154bb8b8a344aa5cc57d0e7150062278173280152c60168019042d52be00a80a2999b333425685789a03160c0c0857f8eaa028c0d441f183e21a621a5c16b069605b22bcc4cb0afe340407d8578a93f1bdc26586f0a92b1bdc2e09050a91f0ecc069413787520eac0694123826e048aa2dc58b07fe13dc27a83f7023d0ffe2c584cd0b82047c1ff84fc8ba7174ca2d5485a3ca05a2a2dc6eb0ba2047c27b463b8c7618e425894ba985f30e429b8c2ea8a318cc2945449838e034aa06c747281950d607d8190a85b1d1c60054278e8e2c0aa12c74714812f4e5e991368247048c017541f8e3a340a183c307295d117e3a28747181d11562cc857308aa117c2308984a8271b0c36080d2a8134754a4f54058e8a29aa8fbc4bf022247dc271540386ce0d7c5a153dd89a641b2893c7d1224d4e9626190dca51b227c2a1928d021a067a999c4c1285e44da993c5432519067e0cf85f30341480604e858f035142260978e609fd3161ca8f4cf18b0e33c27d5c8f9211249a27bbc58923fa069c8b1819302d130c661892009dff0be476bc26710a138362258faa9bdf21e43924b8584ce1a0a365c173098641d42df86cb1055214622784c302e63fa42b045658b4e16e20f6c1ed10a23834428933303da4994ad08b8514a22dbc7b38c3f0b22166c1d18c4916be130c17a839d0aca2e7a5c2c74514a63d9c2c8859b18960e8c5b082f516de3104261839d17422e1486e4bd5a26e130c5e9c17328592e160b8817327ba312a428d33303da4e944288b8517aa2f6c51b95970e3a427c77883530c8616145b795c30b722f445e98591098637bc579870f1dae2d0c17a956103fe2f6418994310f961f1454982e9042a1efc86a82df1eee0a5c0cc855c9bdf4e9477f9596970b4e94acb909f06f23bc4337864306a607b4387870910a21bdc3a48c5116222d7cab081ff18b64b84a1886b70f9616145b78d21155e1ebc16e94511bde087c9284851a74a4ccc0f68851146e565c3878b43170a) (ReplayFast.packedGroup 6 0x51f4195941f22420cda83ec37511c1398e1f593ed1cc541b6326906187ce4d3282bc3e7082a4d32277c4ef12920ff42c586a51f5a4094028912d2a624522828c3b50e2a15f41d6859b28422664257846713023f2e015818a9eef1c54a104f3f8252492a79ac3b5076625ea796ca6b02e632a2752ca1720a137fe37e86ff17f9004600894d291e3438c6ff44d589aa269c1069315064a04ac4784e798b8a5352391c7232461392e0978e358a9e16142b284fd1c572ce473e4dd585de0aba692c6d509c9305e29b85dc802300447c448a989de0ff4a988723841e44b22e1c5891d85135610686a90652135437693b689ab08344d3832906721bb47234121a3d24f22008c1210022134e2a485871d850d762a284c91c5504863a38723002204841ae8a01115257cc2a485a10b721cdc60b8d250dd61bbc26a84d30b861814a5f83289a4b1c4c37c852b02963c5c8be82fd2589305e008887f0d5a1c8c1ae95f307e21d145fa8be71816583c6074723abaa00421aec74702421c8c0088c170a921c74ae287451c060d745fa8be71606302c520844f0112237ca80472394020042090c747024118b629d8b10824300442a483f10e3a305c3a2862d1baa08340908d2517ea2f9c5208c0b089e565c391853b07ce2e340b98ea49bab0fc40088c170c5a1a9c37a87450a921c74581835d17ea22bcae28a412a021f3440c8c2e8c5b1d142a48c0f17ea2f9c43f83ef0d5a57141768c0a844b392c4244121841a269c35385490242049c3168f3527be47f43398f770dde02649a282250b2e3cfa391c20d134e1a9c37c82fd1cb201a4a54811d06121c8c83686729a4b15f42cb8d25215e497a692c57d23c6165c85a925f0a5205540344c7ba8de14a2617cbf517b62f9c43a8c0a982f2dbc0084bd7844639e2008c74700212c6e2c4812723fa2c6c0d34145825e05125d5c5c7221d2e4e2c2812f182e4e5258dd4ad1f95261e4c3853b0a722c6a4c3cb0b0a6e2c22440cb930a722eaa2f1cc7d0a7230ca235d16323ce0aca1c4cc7b185d00461af87010022178c440846b07e21c743a28bf518020e2443d88132b2e4f14aed8be688d71c742a790890b0a04bc0a284fd07fa261c23587452c1a380cacb8a4118162f9c29c8dd49103004438083f10e3a22043a2835d16062fd4520838921e254025c3c71115b337b437848818e020fc438e8ad906fa1d14b06959711022c0c29c810d20c10ffe4a4953107fe553255dc5850aca2ce41a548818b0a153ca7584fc8bc70d7ca9188810bc61c041f8874517ea30041c4853710f6415c43c4959957638d2440c5e306be1d14607854f025e1c042c284fd07be0fc48d4884511021c940f685392c1922a692088a88bc71c748d885e300222e1c57e8a3f17de256408887cd103257d25c3c74507e22c0c17a82c492b32bf451f950117dd178e38e91b107e207b43a285850a9e1c044ac85e3021a349427e84bd07be262460745e392b216143808bd7170e303c2df85e327061d4a5c3c701109221143e78881170d2f5e38087c510f22e1e46687250a722be24c4c5bf21f9256617a8b0284870ff478941458486269c106814524763eb42018ed286130c24137832f872a382c31340118b1200441a9832f024e06b40d3927722310cbe56c80118022576c19748f187f23b4a200d43f0b861002197c3f10e0200446ff8959024e23c4392887b10261c745c38f2d17ae16240d689890ce654bc88f832e97af1624576c6a7246d25660088d61002237fc1f88b870e0223c4392887b12b2204c796932115da515c2c4870113122f5a796c8f10e3a2aec3a284e12b2e0f9c5f34bd7902612fc43685c517ae4f145f249598e021c94086887b21de204c466895915f12e1e6ff957c80231c041f8801109ba23c4392887b108207b497995228713521c39240118b121c041f89613034e05c493b907d272a2fbc47880110e4a2e1c796887b05f20e229cac5890a9e3fec9ca9484ac2314e40f6507da4de492c478907d2c21492e2c481ad013249bc44b854f24963feab08d61117dd584e094812717de558457b55378d4a4d14a9b4dff8b1204a42a781a71ff649dc20193951bfd58465ef8dbd179d583e1f782ec95db0bd4576560d8e8a2dbc600560b80aa3342b04c1ff2619581e25e9502ac0b0b7455f5603a68a181aae3c2df152d3e661588f99056556c65fa85dd17cd07be0f782aca9ef07fc0fe8a7aa9a71d1c3a28b52a79b2f7c2278bec9e5b2e1c1338a9495db0be45764ec5886637da316c9a70d4e180437693cd1e590516762862d045e1bb40a2427d81ae09f26d2c5af1b49428e2e390a2a6c30e749b04c4d8b1e31324dfc0d7137d21a60128868880350fc2004939837e24e29ffc3d127fd16be38985aea3d716048f55129805644a2a1fc5cb2b8d392603c8e48a3db0e34ad84349869247b28cfc4cd233d125624a86968c331c1430c462f8df218baa08c1c3287d09f601f827ca10b06e4a7b4f3b8cd24212434c01710d1164e0da85929ae335c479d488d8d462232007c07d001d090e4d382428c5b269c31646178e06185a928c7470e8a303c6f18e02a1e71d14a13506185ea43cc39250578b7e12fca6994109c2b1b9c9284ccda0ae41842198e148af315e423380cf24ba33326f6c6ef1bda540ab00c88b2bff015c20655fd8d82411aafdc6f11116))) (q (ReplayFast.packedGroup 6 0x1a849b94fd3a6ea189c13dc0cd04f6382a7d1c46d01a508d606882349ebf1be40eb4ed383ae16d423f85729d9314d452f4e8fa8323a3a35dc5cf0d764ac434d4ec78e8e2d12758cbc304ce2b2a73dd1d5215a4fca70bc1ad014602ec3eb42798baa09e46e94dfdaae60ab24a8c95119160f9c1f58c6e92a30fa41f58c6291eb23d413389509beb15f48824de185fa3b4c13c8de083e3109c980925501a207c26f5c5eb24da0fbc6384de18dda3b4c6e9c45b2381239e1f78c9480d70dd47af88e706ea01ac2a494fe91cf0dd41e0806b11ce33c41728dcf897612a443f48e791ce0dd47de806a9b9319cc8ad4d49894e12ea11dc23b1a9136ae37c904d27ae568a4cdcdfd133637d461549b190fe12a4910463f8c7e26c26b2ce5d1a9210cc72280011aca06647584d679d724f740174d659d8e10cc76448d38b9e234a43bcd65046e359a1e4c6730c010cee015840a80d701ac1ba83c9067501ae093806a867701ac093833a80d74994035467b8be63e5a11dc67b047621da432c86520813296350860a96ff541c6a294e085d70e9417548e7a4821c8232ac0590811182e2c584928587372c2178dc883d70b0c6e5860b1ba501ae0f5806a819742a431088e280d70dd4065806b039a1be432a8e1690671a5c34c808522d9195635181d68c1f1adca70449189224ca46df82411f7112467e995b91f450da602b840a86770dd46f042c38c1a183a122c5fb067508fe80982c3047e09146f542c39b9e095c7e941ef9fce373a0f5c3751ebd01ae1ba806b207a0b0c0354121994a32f40328cc080d701ac1ba80cb87465792035c37501960da44199239215e0bfc095812103d61c8403581ef11ce08c412341ef81960dd483e8daa83d7032c32a883305fe1bb43748375215e1be40f784908243032c0f5837501962dfc83e86750242385a5bfc0cb10661bb411784910cab032c0f5c83305fe0dd40f5433ba882102a065c37507820b1c4e683750caa3784086820d01960e8c3a28b7f194632ec19d8c908cab0dd482d81f50196083473d8c5d194a324c65e86551cc539ee9ed8375246239ec1e044918aa619d20f7c22f0d4e1ce4a59805309224ebcab891d1017a07ba7f3cfe708663fb27afc2c32079032e0658375207a032c161c3752505032e0658375058643420f5d1cb20c60dd41e0412186ea0cac095832505fe42bc8e58f5e81970dd41618325065604ac0908f0107821bb406581eb1c2d2d8e3a28b62a013075c760c97b0d550b0e161837507820b1c810412182420d4c822832b0256402409090451d820d4c868d1cb064a0bfc1e09063a276091a82dce6707814116090835307820b1c1619021939a1be4810503d86560124804d09901d20f02760c12106a63b049188dab8ce636ac33a4f5faa6e13541fc87211ebd36ae19286e90dde171c37c83c1019603b46d584ba9d833b0496e81209f3747548568ce29d8348c473dc675041a399e16389cc9ca7095c12882451f35385e42783c09c1f3b044934de1864e0d240b34dab818a57f494f84b12abd366e06e81ce98ff383c6f086791c2d30ae4cd8daa93b314cc21e8437203609347e04965894e16e2432d1991bed156e37586e70ab5213e07691dc8fb7418c82d8679201118de7078d831b36156464c46178d4a4dca2d8d275256a4b9a273c57d1301048609082c386ea0f041d1910f213603a4195812b213107aeab88375262a1a9c1068e53277242bca6882b0824348c41ba83c1073a04840f68a531742576c89090f118522ac410e812b04ce0224ab88e7a82430e9c1ba839d02420e8c8f4853324620f0416195db09ce348430b9121043a4d840f58ac101ca2eec5328c6704ce25920f5c721074e001425f85c70e22348429986f9253e16442d88739053207ac3ed863b0822338c2fc82f30656043427188110fb22074a6d87071682520c5454617939603b482344e7a4620dd41e0853323d20e741d183a702420b0caed82d70c2e31fc6508a6518ce193435790f107ce0434366886509cd185e9188375078214cc8f4839d07460e9c09082c32bb60b1c30b86c5017e44b230bc3a3073a0dd431b84bf0c2e28bc51a8a7114b21c1c17c93ca8c2f12fc1d1839d06ea43c4086811d0256138c40b8811109e1f6430b89ff178a2df44b382f90706394ca304637991e1abc20a89d120790b0e1d390451a4218dc4ec8bbb193a412432b8675043a0b0c56046379a420e9c86886ad0e82446431b84bf185628bc51a8a6d0e0e0be42df8657262530ae7218e6709c627d45e188171022412442987d918562b2a31bcc8b13962ec45b585bf20920be431b826715714346388929f2842164486884bf1cce29b45e18b79253232aa868ca5f19162ec45b58c870b7e1c1ca2790d0a08b3c7c3358f69208a31fc5dd8c9d14ca05cc9b596071931411692586af082a411495a903aa497323c9b68cb8a3d314cc9188375078229dc6538c9521e212fc08684e310221f648f44e5386ea4c54353820d09aa0b9414c8407079e4ebc9dc90af1ca547a664a84bf18be0e741d18bcb17060be41c1870723d2099c65f8ad522430b94890523186ea0f04a6685530e5a426c88751e98b7e505a3edc6f90c82557c3ed86ef064944b61759121873a0dd498a82990d4e083426a93b9275e52ca88cc07f01ca57f2164c2c90d89443e1ba95e4a1e3) (q (ReplayFast.packedGroup 6 0x28bc5c18b6523822dd2328c5c526260be432a88430c9e194248ad1dd1985195611185c522a2210c35786518fba3862195c1210df21a8ca5c832a866b1d145d7432b80d6194432a86f920260cac48a8f1f15160cd40919365254a2d4c5c5c74916a92d4e17c910f07de43f42de91dc95174e8c5fb4915a6261946035865091031d145b44651922a194437c9013065622045b6905a922b195478f48818caa117a381c7451781194632a86510df20484351873920260cac5c581ed0ce210145d185b720aa14ec4404655824213be106931e866b32ac5368cb916f23084608432b82421be418fc6a324c50c762818334824301ac090412382462dc43818b7c82471c143838ca0824304846f6832b063a004461693db02420c7c09781228657073418fc1211bda0c7417f86ef21920ba43368f1f063e13bc6168a8b0caa0cac9ed46558642555c0a144ef89de0c740908ded1c5513be18f831d02423c7c33682e905fe4324377832b0642555c0a18e028657161427d832b1f5a195218fc31d024237b41a9831f1c6a245218ec06b2bb60c72121c24309dd0c765a9929b02420c8418e83011bda064437c86ef0dd2528c8dc87450e8e2904af8833696a71be40908b531bda3bfa5a9c6ed0d3e434408446479582022463346138d3e08c45bf81e0864f00445c08c19279229d2090c06b064e184cae28dc90c8e3c7c33682e90b36055c0b081ed16a63c148f58f6502420da4a6f8ccd1b06095c7904647a112184e1938dc9025e1be4323861320260042323d4352aae10147b686471b6e517a6e4c06b2bb60c9c6e48b531dfd4e8e9d18a5ea37346e49f6ca8b154146e617491b928ba4c4c9128be916aa305471e8c0ca44b1d241ad8b82a37339fc5f48a4316aa489460a4e7f85ba1d247418c79011229da6e4c327263e08242e4869f25ba047473f8dc89d631244a838e68922b191c952874918590c9e48a83269c57191c3a295f0922b38ac730837506a64fb4a0b8f0503da04860088eb1122a3c7c0908c1500ca300a090c011122a3c7c0088eb1024246e49898749107e330c5c187d12675505e78f866d05d23984ae281ed282e476c9798d5d04664f32a0bc3532b8a14cc69e53ed86ea4fb4aed91d18afa166c8e886e723b615cc25184bb0d8a4e5a9f6c6f927bb1a7ca5c53c9979232cc6108cc0985b30346088aa116aa30546018b8f1836130c6164e2b86ea38ac9e48e35254a55e49ee8aa116aa30546018b8f12b230b60fe8c2ca7bb38ac9e48e3527b71d249524e2b86ea4f241a993db0c8e161c2a78e5b0aca38aa9edc37527920d4c323854f0b0a13f4a2183288c8f24043234a8b95162b3c5488a1d18422b129e6c1650c7d4f261ba95db27923bfa9e5c5c129794f2619495db0df2172434f92dd24c64e529dbccb51836330c5e58b83184229da9d9c2df1cdb088c0448e6ca747321c5b58c8f18422ec29cac6731e9d3bfe0088efea7070e9c0c5536d8c86456c1f853699922113c6304e3d844605cc0448e3c9f5b3eb4a585363a99e06fc443521fa43e22ba9adc8b71eee3cd435b9050a33b173c35b919d26a20f5c26d51819706329c6628c951c320be425f87070b7e46028d9c6b72ad63dec13691b2930334843888980a6531c444bc863885db2fa460682ed183148ce81e919697332a846088b55171e2e6460c49818b3615f49198980a5af56dc0d3505389a24132758d05325ae3ac2091d59502454c566bf8604a6272e3c3a48bcaa54b330c6538bcb192a32fc5c18e19097e4a9270cca7717962e0c70c8cb4a0cf4354833461383da3c7c309874918223054601806517ed184e64a8cbf07d629dc6538bcb192a2e0c65a8c5f218a05cc3095231a0263812707d3cd1c1d45768ae86c492a348c41ca401f92a2007a5a9c59b0afa2d4c2ba86e723a13db60f689511ed9239e4738c78985b0be46164f6d9e3e19ac74c92f31eda06647ca4eb1997a32fc65c93a31d6232f2829cb79197a2f0c8298aca833710140f6866b1e3e25449798eeb1eda066c74c52f394e2299452f806514d94b7634d86950d7e4ac28e8c59b26c53bfe77f874923a14b16ad383cf23353ace55c8c630112297a722ce451d660002952c2f92bb1497e5508b55182a2fa45c78959181a306438294eca4971d245ee513b8b36061437786e9227548c61c8935aa3d30fbc9524eff9542290c5aa8be918062e3c6068eff183147763a48c14a3a3331463c8b83194e2b5453b8cb51dfe2f2a8e0c6af269d46665508a4317d230345c78173011239324d3c9a712cd381691085a1019e45d20f9c5830dce381437288af0b364da4a7a868b03e544eeadb95028d331a5c34c85d508c944b60df818ea2431d2456a51198e922a82887c74917d143c6446804f068935fe4458d7ea1a31bbc37495b3079e37b42328efb019e45f2856c99b03d929561f383eb14a9178e2f185370a7630fa77acc71193e07a46464db78e8a1d1c6098c011b6e3bd45fa507d97ea14dc6005063a08a1d1c9d9905b8e8e1d14a698be718162fd460982f909820fbcac050458e8a572a69ec0111a7a117a81ec9791ef52d4ea8f925c8c8f117c3a386470e8a2e32323cb6d0e8a2d4c6058c130c8e300417c84c30b7a4d5a69ec7450d9e1d1cad886430c8e34f42cd8f7a9e0b166c3468f04a043166c2be8df529e9404e35090769fcf) (ReplayFast.packedGroup 6 0xbf437c85c704f61bc433093ff275604247e9433983360244034809121f209ec33181e3064e19d48cb432785fa0ce49ba427b812243e438882fd0df2171c10486f104f613cc8cb427ba6ea09ec837419b83360c9c04882fd065e09cc0088e59023a541c1e4866d110e04bc17e832f07221dec7b6488799a655c487380c08ef704bc20243c98d4e08344d383c8856329b45348a5914be47a453a419b8ef6024417e8327247619b478f8e59110e004447582b112ee10ac21480bf019e00ac050818d033525de0f6801f20961d249be48eb85fa48ec202488780d20ebc9cd91c926ed1dee0488327089b01a41028e5924824f2a19cc27b23550c9e04882fd05d20c9c19795572a0e1134443833906461dea19cc32701220bf4197950705d20ce2443ca4317d2305460d8b5527662a823bdc749244a39fc56a444d85fa0cbca83812b05d2004419c83230ce6566c8708dae867342bc0af867301810c9e174809100d235f494d844d064e004419c82b1802230541588c1a889b19cc0488069253635f4a3e835305d23c7c22683288cc70bf41ca8e0b235511365b6844d1e3e19463a2874708be2404ad8444d8b0a153ca2184fc864f024437c869f24c619cc034929b1afa0ba4193837586520ce460a864f18350ce63a48ad514ee31e45c18cc305ba39b2194c32914862fa460a8b55154202245eb43298e922b545c18cc305ba088c7ea432780d24a6c6be947d0cc60ba43a3874517ce30045208bf5153e022429b93cd1d410ac660c8b55064e02e65f48c19089e3032048c2b10122041c1948091020e049c05c85830df244ec8fe888927bd0ca60488127017244ec17fd1fd2a5e4f7a10bc6bf0d7a034a05cc09101724f4c0939239020e0bfc04d926f1ac2085a180c65919690bc66d58328820f4f4c093837524720c041e0810700a20bc205cc09101721c4419c81270df216248fe81a72b6e0c04194888906990ce604880b90e22171c09386f90b1222bc96b830120e102e605c82b19f42024205cc6510122113478f8339182a30345c78b5517d230442de870505f202e45fb84c1056102e66088b55171e0be460a87050b7a30344bb8f1f024e438c2c68c03185a130c05c83df21f90ce622686510122049c37c8589235a23e40d681a70ef602644448339005651ea3bdcf1f0cda0ba4202801f1f2a0ef4811444d8ca2024409386f90b1222bc8d6844d05321a7c0d3925f02e21d245e58b8325b2330a328c0110122049c37c8589115e46b4809844d034e1a7c35181ad163649dca56853302ce0d4c69e444da43e221a0e8c67303a102460358090884708e47ab42edabfe3aa419442b187de43f2090c44f064d024604884d30241024617682b1024202443288011198a2f2c53b8c79197e16fc43f8b6f26c61ab464a94011969024617681210562108c008887f16de4d8c048912d05d21dec32a44238b8e1c4c35b903d11c6108c32042ed8242134c09082b1089a19443a28749182219645f4887f16de4d8c3568bf707de0bb2328c5cf0d6e40f492b444d8242134c226455b85be2a82226c7450e92156c158812116de4d8c048912d043a0ba455082df0899156e158812109df1adc43f442388461adca7e42b1824213bc1588cc317062f2c53b8c1b25b205cc9b18cb4856304842ad82b11c09156e2778749182a193c090866d16aa30541118a43171e21fc9b18af5225a30340b98f5689df048437c92310e8a004409082b11e3e1d1c6078b6f26c6418a158c4ef02420ac470243dd84ca0cae225919a856304849b182b1276e04849b1912d10fe2bd417493ed05be24543a48b8f16aa290c606822302e63d42158c12126c62dbc82282b11e3e1b3c269905b08bd0ac6090904526c644b443f8af50e8a134cae48e030e8e534c6098c0b148238f45f34121865604846788651056201ac4c042b191d604841958cf10ca202442ad83dd05622d4a1eec8eb0ab604841958cf10ca2024438883dd05630ac40358aec87bb2f245d88bbd17520f745e14b53979619645e14aed96a64602158c1210656194467888eb0122156c03595788123554c353820d15da3e049dc9473056237f404893ae91d704841958cf10df22a2c4754b538e922d4c5aa4a8b899621445c348eb8ab60cac67881210ca2051469084691a0644b44758b99151632d45c18a77194e331463c817309860be438385bf219d2e662ad832b19e2048489686511a4211a40a288eb15161d245cc806b16a92e66090832b0ca233c49328b5385f2443c5218c031832303438385bf02e6130c8674a8b80d64c4a475ccbd178629b46558c6f02e6113c33a8f7089e71adc2798b7f1e79156e195812100d6156a328ccf10e221be42e786a30d6e3dec97494b90ad623aa2add1b300210cae035832a89e7032c33a432b85d2048438886f91a420cac008821d0ca237b445b859b0afa50844c0917d0d5a06fc67195030aee11fc23d848109e619d46818b990ab6050c89044f38dd613cc302465185d20cac008821d225a194432acad5179629dc6628c1b196a099c0b982dd1eb11946008911900220ba416f8749089b290c5c78c19089a3032195c7110b9e1adc81e92330656032c320444d84ce05cc7ac432b9ef61adc2e7867526510c9e757844d1c4504860358e4b0656048467891d10022048c9b28327122a17143288b711682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc0fd88a48c5714e45ce8b9104b22e5a2adc71d0ce63d9c25384bb017a03ac11980c08a631a7c39c44f385ee2cfa24aca7f124a3ac2226c8cd062a3bbc5b444138c5a2c7a1edca4b0a7229821e4d0ef0b0a393c086946a8717414c1ce830c86eb09cc24a436b84e24dec8cd86b908c90d46446805306890d360e080d2864700441918d6d16fe13bc13d43398d3e1bd4931432f85163a6a191c01106131c7498f42fb8c4214bc47142579bfa178405e828084171c7405342058ce6180a0e8c6431ada0fc20a2cc6301122ae209ac5b5215904760d381ad00a2385a053c0a71192029c1d680a703a20474165814d025f21fc2d0854928a104760e880a726b60472095c5cf12b604d208ec6f9014e0bec38a834d02560814105915f025e04741918f9b22e6083467881452c0242b20a2c6f9069a04ac10680a722be1c5417d812f19e258040e88d21040a0f6c19181451c5e45cc115811d04160dac1da818f03ea0e8c299815703da340c7cd91c903ae09742da80b70e86333431786ad097a0c2400f86372046095c818430988be3e243a3936b1c1d0516053915f023a082c102836b07461c5417d86f925fe465c1d9947302ae054c19786a90612285ca048144865f029c38a82fb22be0474097820b041a081437c96011f3642b2191c34d0256083433a412b814e0bec1da818f069a07441d187150df20d441b88375065e04bc08e812b2106183c19183390d4a555c174838b298e1954332924a87170ba4acb838b23321d2432a438b9c063e243a38745208a099c5fa8be707ce40121bac34d06a245cc05381d10df2188c1ba812b210617e439c85b3253d0dd61b583a30fca059a1a8c0a707460dac17d83b5031e0d3438a83b325620cbc09781d125fe054c0ab86f9060e4674174959706a2195411f87492b250d46480823e8647171c19c85fe83a30744053836b28ce472a0e8c1d12a920d320e8c0a706d60e8c38a82fb0df20c1c1a883b3065e04bc095815702a60744336834d06ea081473d90ad11163aa483486a906450dd6053871505f60dac1a88157025604bca5882ff2b8a42920e8c0a707460dac0e882e90e2a0bec1a8832f02a619cc6d7434d814e0dac8e543398bea35fa197d15f014d0ca63a38745185d0c9e05b80c305de36ca09ac2ed02690c8e041830980fe02dc6ea42ff8df24622178c023004e136a176cf7b0ad63392158d587042d09be1da948e814f029c5008090835707b48e7899a8123029c389809105fa490437c85a1076206ac72c85492b8a0a941378394854b41bc78b852a84df168443f871304e609bc10885af23aa48843158ecc842331ec29341ab8356575405341ab8122029c1d892410b421c4c17e81ab072a0cbc331906f1e2e0bc42988da50a5506ae053809105fa2dbc03586f910fe0e2c82685491d86161c39b93d70722541c17481ab1a421adc4c190bb26ea4ee40759345018106ae053809124823b0c2c3873716de168443f82fd0ce64c0491a852903da0bb44cd80eb22e1029e048839d014d045628693411b95029e04882fd2482045405393df030e160c85e81ab21da26b2053c09124820bfc158820b022a081487690f9014e0bf437c859b297215f46fa82a527d619b42dc8327014e0844008811505fe0ac42be859b01220bf437c94b9040a082c9208df521da16e49f58f1f0cda4224152888921f20c8c9e692f303d90bfe04882ff076249041d7897a85ff029c08a82110df21aaca5c4211814e045404882fd0df20bfc91686a303124cac034820b042101a6878806885ff045437c932b014e0ba408a82b1253643e42cd8f7b1e3e19b41948091022a166c0538f7b0cda0bfc15890f905d20c24a3e8daf02c25712184cb6d014e3c7c1a9865085ff422408a42778df252e2108c09105fa490437c827722da1a6c419873d1e71029e08a86f9014e16048b240a785fe0044158820d0422029c0489241022a0bf437c8209175643e4a5c85f906110c9e6d7816128f90c26174837485ff02449208115056208441049020833755140cd8c1a8563024403490af022a058cae2419baa8a156a09ac5cf0d6e465c30e93508263190c8cb8f4a822b04540cd81310df202446269013002255e2098c0910df204542c482fd27be04c4444812723f904c604886f9022a22bc0cd82fd27be49041a694b10d560ac409a8131126a4294668916d215651dc4a842b181220bf417f8114833704546b08115024e066a13dc5c90d3e1c4435b8c308337024408a82fd27be08342094145823a04ac0174115828a1be483c8114828b09ec0cd809105fa05141e4832e84f7045437c9079033619b404882fd028a0cbca83811505d2073419381e3215e057c0604145822a1be483c809100d2045437c81450337576c08a41458cc6078c8098326822b02440cd827b0df20bf43888115028a0c24197950724820474095802f142e4754a1c41458df21a9c10685c7028a4ea498a41158122066c13d943100220bf491d806904160a0c279844d0e220ce403492411a420ec41d780d301aa4d940fa830f1a06007c7ca8eeb27363a6401d819d022a0ac2279c09104f60bf491d867486730bf492086f91d560bb41e88a1e84f7066c04882fd06720cbc13d83c9ac16024417e832f2a0e1c4492086f90cc204740958a170de2429401691d5266a3f4a13dc7110122) (ReplayFast.packedGroup 6 0x166658a83ef163915e6485933c89fb0fa40f643298a9e0ca227cc3ef0bd51136870815f09f90ca60948fab2a3a52b40af91fc84d35634914422f8a9216e20efc26903be08ae37a82058d4e498a0efc1df0b8e09a411786d10d4e081437a871b04561a9c2e3862b045d08ae9dc87191f32014c22684071bfa0ab41e6809305de4834115864084d31b44105895104d21b4419483638e3a1d1cb0685392b2d0ca6368820b03a2370c43d90ef0e361d143a38e030b5e4112182c6f51132132c92d8305292909a6368820b12a209a40ef86d1040a14cc27c890084d31b440e88dc310f6204c19486d1040a077c2bc8363075a087417483b3076a348447c95c5097648fc07381631c063e24134904486c708140ef83630b3116bea268b028b331a7c6b680cb0e321adc1d68b5686c704240ef869f06c515e6368820b12a21b442bc89010da2082c0e888f08af3077c368820b040a0744478853309f3168443f8ec31eea4bdc39b862124690d8e35b92e9079e53f20efc1df06c6263c1b1929103bd0d8e10586d1061208141d685af06c61d143a384f9102230ba285c3fb08062264704912912ce527a27cc7451f121d1c367904512b22c0c73c8c1288c347cc3a143639eee0ecc8f943398b3211842b141df89f2077c368820504161bf42a783390e360d8c2bc85850e8a3e243a3850a903b0d9457f471b875a081237fc367292515161b3836511fd13e6102833920a2077c2c284f90a661b4410583ad0e8a3e243a386cf0a1741142dc960d17ce2c0c6098c0b05ee164426185c52bdd13e6102833920a2077c36881d10a9e370c43c881d0b0a1c743a287470d9e565c2dc960d1826302c2c8850a86730ce40ef4257809e095a264c4c90a8a13e237ec58513f9077e10586d112a21b444e186d103be240410586d103be074437e86ff097e1c9443d88130e8e23aa37ec74715f20f6c51d41df840a16bc10582050e36042474f86fd0d4e11ac0a681de92a31d1449ac74706ca2c0a478c745284a1d1c5fa83db16051bf618486d1040a414438e87451c06565c7c494250e8e30bc5fa8be71816205c1f38089089e49122d7d2210b4216bc7ba43638dfe1bf46ff8363164923ae27084e31fee044451b83e71471232608889529173143408a8dba8af3578c921925b079e15e2452c7450bc504ce2c68133035922362c69386910f52bc6d4457f8b1215fa3acd3a913411b461d18204889b1c649dc840707a20f348638dd729a2190213dc14d0a92428a102c20b0c5e09ec478827b0dea16249988205089a004410581d1073a1d1457486cf167e2a2419181fb22850bee2e482fa840b09ec478820485f70becadd4205840a1f9413d4205840a09ec226875903a2162436884950a661d14414cec30bc51b462c481d10da2201e3a28533156e14dc7618abe8da31c04392887b102620a43a286d0840b09ec22680110e3a0812368cad115662adc3688ac28fff1a7cacf47598eb223c413d475984f61d643f2c6a72b3d1d66105844d160209ec00887010b121d643bdc5331d86261a3acc1d10e4a21ec414881304f61624105871d040a198433186d10c6d081647c8d012b8a214442783c102c60e948fe923f223e348410246d1a7761ffc86f46638e8a2caa330c745162d18de3a28b1e889b1a7cacf827b84f6082c31743db82221b44783872484f70f6c10581d10e8a09ec5b48ae9145a0cd608886cf06461c9443d90ef10261132191cb690a762d7a13dc3db0e8a09ec191820b03a21bd43808637138e2c7c63086610d4e52e46429369066a32342e383a5045e0f7c9dc86630e4a21ec4038477010e0e74a5946638bc60e747de8281077e0ab219ac2f519221c0411185c5066a31f42618663263a37ba19ac39d10fe0cd435686188cc7130c43691cd063b1f4c18e466194ba324455b935f011207ec3e587bf052a099c1ce8bae8c6f1c041ed87450416074431b8b1708262c4439283e710f6204c0bb93c51656575459346558a923fca31bc27b0e8a18dc38081d12a021f3c44287250a76316c191827b0e8a18dc0e887012a021f3c44287250f8a435429d8533184e5714624839d098241d40b98b9e8ca313041c54637841607445398a210c6e286c24a853b14a118de1058a2105ea1c040e886f50d4e52e453384c10c6e29bc11185c522a24c74356887910fe57ac6e1463783a2171c1178a5107be14ec3ac87248c5f1d14316c36506be2ba21c5c111285e540213dc71d1ada19cc08483db21824ee45bf869f0b920c8c10586f504f63dec974838b1df518ae69086b70e224ba4a1092fa8ab73fe43e544958e024d649af43db8b0a0a641ed83530b0a12542a7834b21c2054c27e449586a63d9c2a78b6f1d1d0f6e4278b6f03a21d142ad86cf0a9e0c8c2c28d5d1ece129c25d80eb2a3a04341058339092a18b42c885c70dea0f6c27a925b097a1b9c3778ce3073a1d0410e9351043e18ac50d8ac317a62a3a315c1fb11720c6c4ec87c5224e2d7a1edc1d10e8a156c367854f064635747b384a7097603aca8e810d04160ce424a862d017a164437a93c709da0f7c3888a8b073a4bd4315841b226e0f6c2f987cb1dfa3192316c7251d6221ec8868a88892b2dbc24a43dba26e1f2c40585390c5a0f6c12c84c317a629121edcc1f07b6231c554462d988e2f54527462b8c562edc5468ba51462)) (q (ReplayFast.packedGroup 6 0x104c27e81f50e8a089410a831f073a537419a8d070cc50cd617b95cc844b13f40fa8745042a1b3c4648225066a0bd49868d070f961f3c42288850bd61c941f78c910d6e50c429b4335866a2da2112cc8d16f608946f548c98e8a27c493682f5108e21245b488190f9e0fbc464441389fa07d43a2821508260c7c580893f2a19104e3a286cf082524fe5b789249147228c32dc65b03d9228e49f83651145254e4788214914724fc45184fd03ea256c4a982f51a0e1d14539495b8e8a28b2451c4fd03ea256c1a98359144e228c51483ef1f7a17ac5158959108d256e27e81f512b62604513495b92b6260698687cb108a25de37485ea92b728a41f78d9d073a28924acc81903d1254e27e831f042924fe3a28a2090f3112c132869a89fb21e40ef84fd08bd095e12b8f9889fb13f443c871d014e2542475c3b50e2a085c3a185a5291d13961f784e489fb13f443c944689fb1c7405384fd075a23aa27ec74709f9242e37b84cb10a22b6227ec8eb298e21e40ef8745160607fc82284fd1b3923ae3a388ea91ff155429748eb91d621e4a2248eb8e8e23aa478d431236523ae475865d03be23c40ff86c10f96211427e85ea91e321e438e80a70e8a2c0a475c87929a5226638e809090f30e8c43c470386ca1c0a43cc71d012218bc071470386be2b9237fc0eb09751ba62ed84fc820f4fa408346cb8e8e5832360c3572c11053e015814e818f0bf406346bf8b9e256a2f9c5d51ba517762668cce8a0f357c05340658cae01921ddc6ff2835031e04080c686db06c41dd41f39f962612071c3a303be04c407181f30a0e0db417285dd0d6e1b0443c45dd873a0db428383bf074e0c4449f436d8a0e1d041d283a703e6077c09880e30e3a029c1b685dd0d82411c73b87370be517760ef813101c607cc38e80a706da141c1ce85dd0d9612a482345dd874a17748f94507873a0e9c0f981df0262038c35f86cb0dd21c0c94f85071a4221e61ce83a7208e020403f95431d15141e3518507096a4122381c1df0262038c0f9839d0d7e1ba41df83a70e3a19b46988da9054e22ba374c1df0262038c0f9871d014e0db41ce86bf0d96411c69082d10e3a077c336813101c607cc35f80a706da0e7436590470b4a35c493446cb9cee024c39b9543035a03eca3d46bf83be04c407181f3074a0e742ee85832842166c37385730e361154233958505ca00b490745dd8b061a8c73b873925c61b7471941f383be04c407181f30bb91af67ae94c9000907ce0f981df0262038c38e85830d7a1aac98d86e10dba1b7c1d287410ae642d425784670d8a00b4a9594388d7b077c09880e30b0634040f986bd0d7e0e74aca87410be716e449f8163247d07ce0ef813101c607cc2eec39d074e36a41e4c0e7249e15fc00a947a83e7077c09880e303e61aac98d86dd284107ce0ef813101c6160c68088f90b3650847bd81850dce1ba436e82d1074a11540f98125247d050e903874282631c74a6383f11e3e04c438886b70b9e541c17686970e665562071c3a303be0f241ce85dd0e8a038c0a18b6f0be621ec6e184f32c22328a279c1ff2ac213cc683466394e62f1c8978cb08be707fc42090ef124e17ca0a1c1ff0e3a029c1a0887b1b860c8cab08c9118ea36845e340e383be050c1e4839d0bba1d140ff871d014e0c7c1a0887b1b86038c29bc31f10fe14dc17b913313e21f143e687d910321eac9608ef4868307fc87783412266582456b45f3ac122d422eec39d0792050c38e80a703be198c35687450d9e2c5c5108aef0be62c042df841316de5374593934f1655104e38e80a7163e104c2ee4663873a0f240a1871d014e21fc9d08745164e2ba458b8a2115de305c58f831f29ba2c043658b2a8793077c43c83c90e8a29ac3a08f67191207b429d83da8be71c74071c3a70d461adc35e83110cda2bd482390490182038c15943c983be21e41ce887f0e8a1c0c5358c9b05ee311464486f707924a7c54585911e5a4e9465443c996ee1c743368cb705a24cec4a687d3077e0f2487080c082870e8c0a1449582e62bba0a1c39d0e4217cc33181df0e3a12540ff87450d9e050c5b788991bc621ec6e18d5d03da19d429c8e6b18ca02245314899951e2afcb0891428287077c24a871d0e8a07fc44c8de310f6370c0a185e28a6f2ee429b8bae828721fc1d38005250e357433a814291332acc5478da1156d198e2f9839d0e3a029c24a88eb03fa226437b8a8b0cc644b43a28aef162e288404481731aba38ea44cc71d014e1d1458b8a21163e02241f78d168be7226438e81df0cda0e7424a83b903fe3efc3a28f7911e223fc6f1887b1b8614cc2f185851ece15946ae8b390ace11347358f111e9a3704a6c85f303323f1452b83e91b2d23fe5448acd151e0be44f848f18e26273c16883bf018252d40758df891d71d1453f48998e3a077c33680a70e8a0b4453f8ae9166638c498b44958746077c43c84950e3a029c1ce87030e8a2b2465d8c6d14d62ddc718935f04ce02248b447c78a6e12fc9ab449583be21e41ce84950dee1c743e38a8b28e11f1e0ef871d0cda1d140ef8ac918da29ac0fd80891aba39aa24ac3a30f8e1adc43f84948f8f1d145648bc116ee32dc0fd82f70f8e4cea24ac74516ee2b24af4849490f31c740538745165d1c6e47c858908aa3e8a2d7c1d9273a119218fc6f7063d) (q (ReplayFast.packedGroup 6 0xc9e19388a286cf0d9ca4649698b0a153ca6285c107f613d2489c7451225254e9e290d725c9228e1d194cd130e0eec451929127aa16244e79459033650744a98f770d5a24b49e288170eae19943664953a99a0e8c451929127aa261c1dd8589139e51644b48953125a4f141f38817101611cc22595511301254e1d194cd283a228c94893d5130e16244e794590e92254c60a4987914635844b449838b1204a41fe946a930339441dd80b9089e0d8459648a3874625a417494cd114650cc0cd941d13024d6c1d6912d2bb60eec0448749262630340b98d5d1c8126061d18969299a576ca1988a307760224a0e819b05d224b43398d5d0cca3a324b9d5b50c4e52f24b4c3a307ee53344a6495b897223aa4a9cbdd17d21054836494d96620d84608492da92e2c4c1b08bdc924b0d9c1b28afc92270d945974905920a1734aa54229845243b2482d43f023e332232ec4cb0cb9228e4518a809193214c39d472b87fa54da32ec6f726de313a2cfc059005d16762ce91770bfd1496334872a87ef533405394cd07ee19742928589139e0e8ca6683f70bb6241479f93d5299a167c2ed81ed1a0620a2292c3f7299a149432ec3a312d11496a6683f7074650ac48283f7299a0e8c2ed81ed1a0614949ea811107d607fc464452587ee53341d192ab0e920fdca6683a316de167ca6e943d098616142a785b90b22176c68181ed03fe574c1dd83e90bd620fc32e8524920b0fdca6683a3120922d617488b4920b176c10a81ff05d2066c45a48c9a3ae17aa45acd030cea3eea325c64b14e1228e1b08aa0913329d40888c92910f323c0888a70910305c489a48799572044450e48558d6e2d5a414c1ff1cc50db607a836c849707fc0fe8a7c847308e472989731b6108e6125823904a2371240ec1731659201e0b991348f8f3dbc7b584331b311dee32485f28cbb05cc9e7424f8402093a305c53527c517ce25f853526d514961d68b8e88b742a450884928683452430541f98a9e0d040fc43f784160c9a1f6c63709f90c9e1d18950860f0d9c40e42ff8b1627f2136c307005d04ce04c8132824f162c2f983f708b60a7c24940db81064b2a04dc10700221a84048858f0e3a176c04d809d064e09b425c8675222249bc0d4957701f645b497c8ead0f8e541c6d7409b813614cc04880db02524d2c72d40db820e026c2ed81ed0a76270a04dc1070122026c06d8d2f1a1d036e048809b020e0044350871d0bb618bc33a865d1a62075a04dc10701221c742ed80db0136438c5c986750cba503a04dc10701b6024417480110b1e065438e85db116a12e40f686750cba41048158f9706fa0384093809b034e4d2c84c8de107da05a49ef92770a4a147417f40db8122041c17480110d4211bc0ca871d0bb619d432e85b5268e0df410a8f8f202e410c7df80e1036a072c3d2876b049a036c6fb91631d210fb64cd905502b2057c1f683eb1e62440477b426d9236529c13691c88c5f058c9374107812216643bd81068b331974317859888ab1b9c22a411b8306046c0d344578b1e1aa41ce90cb210e027493781a901f651ec22b874113f11f1e75694a703c6482204dc125013511762c7845d030215da2ccc5990ef719fc048475189724d8233fc8f913f5196e25b90468b3302441ce91ad0122176c26284f30a66038c2c495770432078c1ce81f50bb6370ca86887b108243bc2cc91330bd62e8c0f64599960217ac93686a32ace166231bc02d1f2114de4d48b2289e723e493495c5073a4d0a263c57f110e1f5a262c21501c5024644c862f0121104e350821714910d0622e95e283f3153c84095e281231c74048865d068207e400881310826161c7f387470e8a2fd41ed85331209104e0fc9424868343cc0fcc65d03f10c8e2ed81ec83f31c7404881f88407383490a41f982620c8c2c586f721420e743a2834109e60e74098834106462dbc2ed81ed0e8a104c9d085bf08de245c53f8b27124a244c5778dc32a1a099c17c887b040607e44368855098a131c261867f0ea24852209d3a114f22b8429c865a86470e741a084130a6e558444083db0e8a0c8a29bc413068255844ad441382620d042df877b082618dc380874515de14dc593477b8e8a2ba232dc72510f62104496453785f21f1a209c5871d8614cc20943418262196c3549373073a14dc1a081310b0e1d146488a73178e31141ed92cd19450d061ce8131116a198c3a285e31b860d0443d40978d52161c45a87390dbe025a331c3812bad196e32d85db0ef6198c5b781ed100e1d1456848079bc61d1443d8ca30a72370a3bdc65b1602198e37b81310b1645aa330c5bb10f1196e09885370cb619842c388068cc31d1455b83db1435196e09885871bc61d1443d86cf0e4a16be29988288a6f04c420985870ef5104e2ed87451b862c7c43d8fa703d9025e139939d012e2c8a098c5db0e3a029c098422585fa09cc91685af1c1600ac0c641318cb604c42098add0022089427e81f51d8e0bd43a389f112a62f92209c2250262104c29b84fd03ea2d8c17a87451a0e31d2209c2250262104c29b84fd03ea1d1452b86b70e2250841ce8c69225e2e9a209c2250262104c29bc35916c5104e27e81f516c60bd44f8874518e1093e1278926844b1984098c7470262089427e871d06fa08543a2801111e235f4a698c130cda2532112c62f1146) (ReplayFast.packedGroup 6 0x746097940306a623845ee415d82ba04bc0fb415d83a229440ae8c5f041a0fc4118c7ff03d908360ae9597073a057462f83a316be1c040f686f503a2294427486d103ea029c5888b9f228614ccae29269129a0826a8f8da883a305740e880a7162107461048585041a1bdc0e88c270462057462f81ed16de186417e87c50f9e43544428dc30a6657147b38c490b224b942988c5a85fb05741188c5f032a0744acb84fd03ea44ccaef420d82ba317c0f683f10d3e278c104c15d18be06540e884fd03ea08c4619811106361f3440c95ed0c32083432194c707e22d7c0f685c90d3e456c7a783df23c60822106c15d18be06540e884fd03ea08c41ed85332b8a3124acb839d041907461918c510d4a1bd48bc82fd064631440ae8c5f1866161c1988643298e07448ad8b5f03ea0f7c17a871f2b310cc6118815d18be30cc2d783da85fb08c40ae8c5f07e20bf461983db09a6178a17ec3230c2e3142164c26704ab220c89b423182ba317c097835916bd08368978b9e8413194462441f796be0d6c5ed806b06ae2c420bdc6a70b923fc4139810906ea05ec1a841eb8b8e19a438593811222034416984251db505760f6870902ba2c440f583790a4907ae0ae8b1100d62f6c1b38b9f05fa1c240f686f31326315c0f590af28fa4ce484f81f5041a08242f8810d0c8614cc55786f1075a0b7425e95f916be419461984e310261eb20f5c15d06f22c420aec367173e05741ce8bda82bb057455794cd061e1ed20aec3b9299a0c3c38481ed0d4e1f4499c848702ba2914a848ee70d862444ab2415da99a07b43e8949d0462315c7788533267227746198b5f06aa0ee417a830f090e18642d8815d02c6059425f81f703d64b848fb87c514a24c747f8903683d707d412a8d6d018207ac22482c883ef088c17a8991131a0cc47f78f191dbe37447c18313082e03c408980dd00e207dc94247d183da277461994cd16be0d5417a866918ae0cc4a8090b114a10cc638282230f8a1f4419849dda99a2d7c0f685511de2190c3348c57044625041158aae92830d549af82dd2ad10d9e384836713a62f6a1b3d4cd16be141c588837f0e1207b41aa8a850f6a19a45578c572162474c52883670fa6570c87794c118651ed65af8b110e1207b49af81fb05ba2a143e586430cd21ebc8328c568c3318642838b0a8c3330fc30c89dd16b5186661f8619154e292c4a08a491875186661f894118761ed461e85c5149e2e5452586af0c9e18623daca3917a2293c1d3832318721a9c5ca82f51496250461d933b0fa643bc3da83130f5607d413294e1055a0b941584a4f94720e745e84a498c9e0b7c111956926bd25064a081ec93bf0b7c46b4941987e25044eec3a313bd25065278aa7187e29248988c410e922f440358b0b13ba0d4c16f89410d6e30f446b839d172929265248c3e949f30fc5278a498cd22922527c6a7187e171c4a085ff293a1d14620870b296e5592481c1ff27621ef43e4883d270a1b5c4814a4b825e0d5c5ad4941987e07b44a08a498e8a310246bc1fb11ad29164a081ec94731d2461f414d829a303c16f8a9a946336d47da84371f7128ae690826e9453352c6a882371a99289e0978a2596c20d5c5894a1f841e081c0174a1b825e46c20f2c1e51c592866031807d092e445a50bd4f715fa07ec54d47298e1619a439449bb8cd2553a37ecd450df908e611c89ba941301640298f9893fb041c00848a9a4da337c2f546eda45a1bb40ec4127840e1a942c58127023e22a24fcd075105a202c9fc49c7814e2baa4c7c11102e63884751921292f349ac212483b9c4620ec466451f8a3e1464855494daa5e0aa484a43258c424ad2063cdcd018e0c9246ac52124ed14363c387eb0a12127471f8d3288fb4ff4855436b88fa235208ac36b0a1a253411b81150a0a35da4a6cdbb0a0a35d2286c50d049a0904785492d819a56721b5c36b0a0a3c3466e8d78924b56ac4cd4327864e571c60048f59bbe401c219900290b31adc61b46fd92f24b9a326d3fd2a5515164ec836b085e3792224c0d122990fde91489848777088c50c433b802a0cea1b5c1151f690d9e5288c5716be2e7c6108c48864f0b84b024305895227e213dd275256a1d0a136c4a925cd053e7ec849d1fbd04be283812f074653340a7425391ea28220a7c5452b1e247a0a6c2dd21d104be09794cd014d04bea6683a3064e04bc1fb87e5124904be1a9814f04a615240a685a1025e53e487a4253a99a0e8c4fe814f125a24d413689c70a6a0ed41d983ad12f60eec1f393c5102e206c4a8874926261fe43e78f33160a38841298251089109b61fb94cd074624942e383270b0a153c1828e3907fe0d9c4b483bb005a17341b583df1ca2096642c8258829f0c9c1fb94cd07462494353835304da15240a6827b0dfa053c4d0816a84db0e8ca66894d138e0c1c49689fd082a0fdc492832706a624d4339864d04da0f7c9a6494d87ee53341d18925064e1a9c339898f293a5772492c925129909b6a4e946504d927f6a2a945893f3457497349c7a8a64f521b3c367292109b635385ff0b9609b2183c30728d2305249ac935283926a67228d2d085e39724d3c4f507f6047a136c6a70bfe181c372820f04d9263e353820f0806580a2e6c6a70b9a081c30245c18dd638e42e0498798b214d4647498188be3ea2451c6f31a1d)))) (q (q (ReplayFast.packedGroup 6 0x40405b802109fe148c28d8419078643aa010c10101d602ec05b8d6306920d3c834888b03ce42ac010856d27f9159e28f8fd9093e03b47e782bb01d6371c02e80e71cde01dc7be80d50ace1ddc3b58239081301640198da70bf61024a588283011e26f42378ed909e21f422b3cf7d036a156e2da8fde88131024714846f135e3b6228fc0ed1f9e0aec07580e71cde01dc7be80bf016e347c1e68a11216e13fc28f91930a2e14447ef8f15094222c411c80ef2156167a28fca11017e0f3485b80ed1f9e0aec07580e71cde01dc7be8d1f0ab6478478a851f09363f6c2cb908c8a3f13fc1e680b7116208e4077851f0b3d156e0758dc71efa13fc0768fcf057601740738e6f00ee035405d8fdf094206d43a68837032a06642aa82a51ea507860f094b689a333fc39c4457825e166438143dd85be07f432c875c86ef08541748fba86531d24653427f9c222cea101c2b10d8907e6a6087c521aa1f6490983dd242d067e48a899304fe33040538b35040629c40cf81f90d4e1bd4aed94b924c631cc6578c8f089e05cc90990d9226909fe0538b35033e07e435386f5040629c4aed94b9063e31cc6578c8f110e05cc89a87dd0fc220543cf882f2942068423892128407067c3f281f984fe2cd4101819f03f21a8c65c83a316fa476422b88490f9e1b0213fc203033e07e435186f9115d080e538827f014e2cd44438203195e323c0cf81f90d460e8c5be8cb902e63c7c1ab81ff0bca263c3308e7484ff067c18f81f88407067c0fc86a3040655046474203840613740cf81f90d460e8c5be89ff04fe160c74e85ab06ee0d4c19488cd0f96211422bccb9033e115c78f81ff11510ca60cf89ff021a3d54823427f89ba32e466181f907462df47828cdf06ae4d220fcccb906fe0e8c66081f9191e09fc22580a7166a156c2b386fb024615ec26883288af70e8c65c8cc103f2323c0538b3504fe112c1bf855b0ace048c657844f09a631ca2adc4c10ab632ba2b3ccc30b7e535441f8edc8ab712f425f8ca10e260ca68f894f30b521cd42bd83a70bb109fe66181f9191e32e4660827f195e0ca42be8cc10fba215c73886ad014e166c59a8881028509fe66084c104fe31cc194882b0ac205cc33f8a70865320f46ee8c5884ff13041f789f902e205cc53885890352069c043810d08ee4ef427241f9997233042df83a316fa0be40cf8cc3014e2cd4ae98c7329ba32bc5b78ca10246505426186c703f22622124c2df26be07ec2ad4203814e2cd20cfc32914e2029c59a82491972499c0cf8cc10406323c44293528407067c66080a7049232e456783a316fa2cd417a858518b2159c650827f195e080c4c94567913e268c993427f8e0e130c13f8f8c83f30fa462c419f814e092465c926707462df459a82f50652067c639880903f2537465741f986522b3c53880a7166a0e8c5be82f5049232e4933819f18e62024044839d178a05cc7b3854f1aba159c10a8e3a833f0e745e280a7049232e493383a316fa2cd417a832914e2198c0fc8caf02e6237c18c819f0f9a130c3cf928d1941237e2c38a71021a31647b3854f28d609fc8ac85670cd63d0472641f98cc60e7419481f8833f0c643e287cd21aa1e7c2b081a1033e112c0438ca48cc7029c1248cb924ce0e8c5be8b3505ea0ca44ff8c8f110e0c643e688191e0a198c6578ca1130e437a404c46f191e221c66f831923ae1f3432ac5e90abb20646924249873a237c66085c91322195465788091942130c1948a7107462df40538b35159e2f140b9824918e6572404489dd1ece16442ae898d105527766578a71178a05cc2618b35191e221c91380010f361e64a1a89a1102a435407c90df0aba140c71b42498652237c660880919420e8c5be80a7166a0d5c12442898512489a46fcacf065229c432a8caf014e2cd41d18b7d2bb631cc044844f11be4d7a4c8c655195e202465083a316fa029c59a82f5159e0ca4538869f0d4a33046398ed71325202632a8caf09a631cc4c98acf065229c404480a7166a0e8c5be8173139e16146479227131a1e6a32ac57d0caa537464783a316fa029c59a82f5159e0ca45388ca1130e07ec8fb4329865201ac59a43298cfe2b3c4c889dd19722b3c63983a316fa20245008ca10652323c66f84bf144a3eac1a9847927ee021c3e691fd103204342724a2593ba28046508329191e32e463983a316fa2b3c29990cd10361f3c9af49dd959e26443ff8cc1159e1f744b38993873a2f124c8c3a316fa26363e4935e84072b3c1338b3505ea132c2df926726e21f7442b82032ad90926538898d07be0ff464789870491263653881091b0a07d4657913302e6130c3e28e7521aa0cae132832b0ac1259e17b9482910b0fac62c488388f642340a4918b080a5444978925890f303743a647d18bf61012169c62305a64b0a3daca2f02222daa08ac11509211d6e58c81fb15691c7e2cd85870dc21b742ba9421037e0b544bd46d186ca2b82328c35706be2ca22f1c56f29f516be1e384710eb61496a1b808c89d3129ca24448780f646d220fcb830b322dda20bc9672a290dd68d3841f206618547eb436790f22a02109d57704250d461a8903903fe2a021a8d03915950c8e3a2815c83a3074403582fd06460cc6097836514490c8e17e81d100d6568217ec35311c108363a48af283a307440fbc74902b9) (q (ReplayFast.packedGroup 6 0x23e0478e6f006e4562047c3cd01f23c5407d8f53036e03bc0228fdd0ace04fc3c587a706e9011601b8d1f008a023c0588fd700ae13c41e680c5223652fc07e85870d4a116c8e785c71d7102c601081611b8e023c737803301ae01dc02e80451a3e16d42528f7d1fbe06d40588fdb09320f1c23880c71ea6020407a88030ee603843be40f59fb600dc2288555037e189a070d279056a0b6406981af1f9d031e0cc85ae8163096c022408f804200dc68f937f0aae1782027d55d1fbd01167ec803702c2371c2da8f7d1fbe01147eb84f102ae15242a98f150a1218640638439080a4a4c7f085f71ebd01167be85b51fbe05846e380dd1fb210cc01c8071011e1d7a01bc0371fae02c47378f7d03463d4c0d881950042347c0228dc7007203740e587a70ec601c421e8a051fba129425d848f03ad01160588e6f03463d4c0ca802102c23f7402284a502a63c5425d80f51a3e12042478fdb212a3f7c2ac850309324212022c1611fba00dc7eb80b11cde068c7a985891a3e3f6421780450902123c7ed909502a63f7c2bb85290a02342a022c0371fae0f140b08fdd00c602c47378f7d03463d4c0d88079009e06540108d1f0146038447482a3257242547ce8fcd1fbe01140ea917b0fda0a843a740e180423f3c07081cb0f4e44548bd8d491fbd00de0588e6f1efa068c7a981b1009e0654010848b256600dc143d0e11b8d00de7ec8d1f01ba072c3d387a90ec60a1c7ce8037049a10dc7e78fdd11d2075a143d11f0916347c7d2829f129a3f3c7e6814f238502c62048f531efa0a1c6e380b11fae347c20c8fdd09e2075c24484050bee17f4123441981020654010841925663f6421b91830ec21d943b587a914063f7c25390e513ce3f344df8fce883300cc06b8d1f08de122404690950ede3f7c3d48a0288133df41438dc70066035c0588fd70b12065401091090f4e1e943c5876b011a11bc2048d490b71102627885b5297e3f7c0ab83cd1e2a3f6407a8d32850f02c41298fd6816302c406c8f7c816302c47ee82871e2a058401f83df032a00846e38f7d1b3e1e9c3d287630ed6460c0468a05080311bc9594287880202c61438f150162148c1d4cf53087a460c3b287a906eb44247be434f8a5e149a058c2871e2a03e41ef81950042347c0de8f7d069e3f64217840908de11c47ed906b02a6371c3c791831fbe1d7c3b290950ade1fac3d487d7133e072c34380b107520dd427f91a4881300fc2038522869f3df404082871e2a03e401f81950042347c210846f011a1dbc3d481cb036a3f7c29084b111aa0d241a78137024a4fcc8ea88db1d490a1e14384ff0a0a3f6401f819508320234204876e883311c48548fda850f14cc7d5803f032a10643f8876f050e02347ec846f0843129420ec021097510660ca84098f52367c7be4287878a10bc01f841d0832539430480b1093e3f6c7f18f7d1b460a0c0828fcf050e35647e64407a306035c433440182ae3f721e5c06d02d90c862f08e6e85970c8469c42458cea340c7f040c79b8e122c737847b1fb6102421c8fe1092e0f2c06393550841031e6e380d7006611bc02b87ed0ed6217c0468283032a066412280c71ea5094e02b802121310316062805722360f342038e9f00d6100410584d5239e19a40cd82e91f9d031602b83cd080e446c01280830046031400d958726063f3474f84251fc219a403584d524820b2c00882528acf13fc281842509623f7a2a5c021236d148e0a98dc68a3f10dc204d15723050ef61a18f52854303d40a98f14847f06642aa86271ea5079e0ce9103299503560ad8f148043035468f80ed01ce03ac7e78e6f1efa371c03b803300ba00847f183bd049a01c47ce81e70a2a369c11f851f1fb2281420485fb05421dac33a8fcd11060adc7ed84970eed147e0108fe301da3f3c0758dc701ce39bc1de8da7006603540388515047e0c94310854b0ce5145621e8441086e3f5c7f081411fb10ef60108fe31efa079c0768fcf01d6371c3b287a91efa0ef46cd451182323d4a12dc5492151079e0da87411fbd023e28681571e2900860478fdd0ab603b47e782bb01d6371c02e80e71cde01dc7be80d5094206d43bb87fb0ed61e8c0108ed9033a26f416e81c880433df40da80e71cde01dc0758dc7094203b47e782bb011e3f740108fd700ba336c3b1825b1fc2079c5028239016e347c02a81571e2a148c27f85110a2a22c485580ef005e0f5428f91d48a47347c8458f6521520f5c30e851f9fb60c848ff828321ed079e8c18dc6811f00847eb80ed1f9e0aec0758dc700ba039c737803300ee3df406a843d073e1d7c0478fdf094206d43fd408f81aa03b407580e71cde3df40108fd71b8e00cc21e839f04721d843b5876300ba3f3c05f80bd1a3e023c7a98199036209f44df808d01161e0c66d8fdb1f9a11bc1418ed9093e15ac958894700aa3f641c686930d1633441ea886f0bfd023e3b0876b0ebe00847eb80ed1f9e0aec0758dc700ba039c737803300ee3df406a81e70ff606cc78a8101011e11c47ed856f29c6064c0ca89bf0a370e447e6408f811e02341438195256e3f320f3c0bb017a02dc24f849b1fb23f6c4bd92ee804303b47e782bb01d6371c02e80e71cde00cc03b8f7d01aa347c28f8fd9093e159c7ee8437073e1d7c3f587fb036a06c40d98fdf1ea63c5411c80eb02de) (ReplayFast.packedGroup 6 0x26fc1418e671f9d002e3b090ff0ebe1ecc3b180dd00363b6401a805d038e00842538d951f9a00ec7ed807f223e456460e84e913ce0a0c0ca8fe31caa0ad47e78227090e09ac93e800b03624612027d1e102d5011e8b18dc6807700ec0238085009d011e0238e6f1efa006c76c819d01fe3f5c021803b01f611bc0318dc7140a101a042cf7d036a011c737801b1db2036401d90a909fe145c0f38f14808f120407d403b803600ec737814f008e03540428fd7090a04fa042c0e1032a03541ea84ab010a3d4c0478fdf0372006c76c80f3007639bc7ee917f0f021e440bc855520b9038601d8e6f029e011c01080e081ab00ec737814f008e008406a80e18902028206ac08f1fbe3f747ec814f00363b640428f5301e6065402280f4811f00ec737848100363b6406a8fd7095a02147a9803b1cde3f740478019008e11946e38555087a0d0c7be408f81aa3f5c01d8e6f004202840ca8f7d00363b647ee80851ea603cc8bf878501c2071404740d5807639bc0108d1f258e120c9c993c6815b085c6294085807639bc2408085032a334c0a74085835e15c4010803b1cde03547ef84811fba02147708cd322b23df46e3878f1fad02160d785690036490c010803b1cde12042518fdd1db241ac04280a11aba456490280191fae13f423384df0c6a297a042c1af004200ec73780d51fbe12042518fdd010a06147be80ad08ce053c02394ad005e0b549bd40ad80363b641e183cf07aa3f5c7ec84df085e140405641af804200ec73780d51fbe12042518fdd00363b6497e852f08ca3f5c7ec83c301af137c217880081ab1204042856f0382178c15c802b003217543eb80a3042e486a01dcfdd00363b64043803b1efa03640ce80d71fbe03547a9856f211a3f5c26f81af22023c520d7d1fd29c503567be80d71fbe006c76c819d1fba03cc0d8808f038a03843c2917f01aa3f5c3d2908d0f26452a06bc14f00363b6401d8fdd004203640da819d2342072c23780d70f4e3f5c88a917b1fb212ac25d419981ba03646e391631cdd054e00d8ed9037a0ef47be414f803605ba0a4d15700e104fe1e78d190a5d04f600d8ed909fe145c4128f14826f006c0b540ff80420522077c47100b5018e00d8ed9090203bc737876d0ede1dac03b80d90f161ea48848f5300c6056c8548f1509fe532a031c5b500c503f6a658f1480c73f64031801b1db200847ef814f036a00dc3bb9475056a3c540de906a81f7128c20e40d580363b640cb80f31fba03548bf8dc701eb035c7eb40ef80363b642378481135e39ba070c02120d603841638fce81c3006c76c80f303621e540bc8555004241ac16a8fe3059a03847ec83d521724a3c2e791ce81c306c403c8063093e04f206bc3cf009a348a06ac01b1db2023c06e8a030f063f7c7eb91e1211a3f642aa8437068502c62aa908c811f006c98c4045a2f64f448bf403981e234ca01bc5010a1203547ee401b81623f6404780451a3e129400d80370b0a4c9c27a86e70dde338a01bc0e11e2a03e40478fd7008a3f740a98dc7087a035a00dc0b11fb212940708f1501f2023c7eb80451fba347c3b288230072109485b84ff0a3a054c6e3843d0a8200dc7f0801b21d6091a01bc08f008a00dc0708f1501623f6421293270a3a148407c8d1f10de0b2c27e85870b7100e63b087e901623f642528021078603bc7f084bb011e3f5c0708f15008a054c6e380391fba10f468f846f07ea176c84e40ef808a023c00c80e11e2a009c07c86430e6203bc20b824481df02c42108fd881c304ec070854b1b8d038602283ca81af00dc01091831cde4dfc07085e0818b00e41cf40b1811e3f5c0228fdd006e10bc05884dd0b0a13d407f80c51e2a1414a93881f0fd61e1c28694e51ee63f7c2888fda818b02c4047804524b613747eb8fdd085e00dc0108f171efa3d4c0a98dc70072037403887610eca1fa43d483f3221211bc19040b1806e008405880c51cde4dfc06b8f1501f203866788ea681af01147ee808f1fae10bc2828619008a04ec0588021006e0314737937f0d52104468f90950a5103160228fdd011e3f5c2178411006e031478a85050c3214a42cb85a30c4e3df40638f52818b02c404780870b0e01147ee8fd7085e031424986a503d902c60228fdd011e3f5c21780370042178473780b11fb611c406b8f1502a6371c13e91830a3e1d7c28087e71fbe46f47be81c5047d035e0588fdb092e008401b85e11cde023c7eb8471007e0f140228fdd085e14148d387fd0fda1fc42aa87e92166208c1fa8f730a823d4c04880fb0c4e0eac0c840b1804200dc2f08e6f082201147ee80c51e2a1414058814f1efa031cab18f52818f4a5488440c5808a3f740478fd7085e00dc0a98dc723061d7c3f5917b1fbe538c1d440b1804200dc2f08e6f008a3f740478fd7085e14148d387f10fea208c3b38541230613f48b98dc6811f01147ee80370042023c7ec91591cde02c47ed80c504a6371c8c1851f0eca13fc28085050f523f7c78a84a7038a3df474791091ea6020409b925c818b023c7ec80451fba10dc14340b1811e3f640228fdd21c2371c21b90e11b8e0f3c23d803722b239bc0478fd923061d943d4882301621374a5f40b1808a3f7401b95270a7a3c5428080f901623f7a047c08f008a00dc50892d1018a13b4210954d048902c608c83751ea5))) (q (ReplayFast.packedGroup 6 0x27e879839d011e15f414c8a7f01562c0404f81df15de51fc13380af14422bbc879857d01562c0404f83f1011e077c0fa8b170dea018c58f8a7f2536022414a8e810f7a1ee42f886cf0b360e8c6a387d9109623bc5748b2716660be425f92da815f2bbc0558b01011e027c0ef80af14fe51fc13380ab013e0fc404781df00c62c7c58b86f5115e17f42fc900507ce0572057c5830532023a055c08f0dea4f72050c5c903b2081c107958b08c600ba04fc5811ade023e59780a121e5018e49f806329ba2caa031d0f3011e027c5108b6f164e130c2c286f701562cbc057882b10fa018c6e180c5825e18b2031c08f0c860fc40319398815f2c5c2988b0120ea0e7424a40ab874604c204fd0f3013e2cbc050c3a30b31027e2c282992521023e047809f0d424762047c08f165e27f41d190f2813f023c59780910746509a047c98307fa162c37b871d1232023c084915b0a9e51ac09681272a9a44f48a086ef025619ca047c08507fa153c92d408584860ff4352858b0a9e04b42ee83ff00e3409404f90350681018e34f862b22b5013e34f860f16ae12d41b88f490a323852022ca65082a294a021d547069d00ee77395091e7601648c64037806e1d1401b845f006e380c01b90f3143600dc01d82151bc61d1c43d8dc30a6600fc761836320f900fe2c3858909f900eea068037833608541a888b4806b029c01b858f1c2619fc2aa846f092600d42d6856f01a606941d982e90022066c50d837d234a00ea01ac58f014e19fc50d803705d2384c2aa846f006a15d4373874305aa45c406983b500220df40cd803ba01a3a0c7c28f1b06da3d8a01ac1850b1e124c22c80371c2619fc0ca846f030e060406982b5006a029c50d82e90e221c54216801106fa05440cd900d1d063c6c7c29015201e3c7403b80d9007e06cc24e911c806f163c7098d61013a228c90089db014e061c0c08e8b01a655dc10c81e3058e3ab201ac3b322f9008616a9420803b19d46708d1d049a34aa00dcd871e8609047a3400f873a286a005c2eb078100267be80351fae002c0da803b1fb6006c76c800901de39ba004c00f001200d400581b500763f6c00d8ed9003a3f640cc8a1900861e2c01b401d801e002401d8fdb001612640da807d0042347c0278517027a3c54859805f003a02d2021c00900363b6401a8fd70086002c0da803b1fb6066450c91150ec601c4a7280451b8d013e8458019094a011c46184a5008e22bc0504047891e09749274037940a056c01b80fc803b0374023400f9fba00d47eb803b1fb6006c76c800b001e3d4c03e8499036a002400e8dc7026e013c2aa8f1722c647f2027cfdd00c6207c00d8ed900763f6c00580351fae003c7a9849909be0f1c0108137010a164c29e8835085e1fbc0274085837a164401d8d1f09fe140493b8fd9094a422c21583d724fe431ca9f829c80c700ec7ed80351fae002c24c83c700421fac3f3917b009f11442008fd8801f03cc0cb855922fe33ec8b040098042003c27f80091b8e011475f8fd8808b00dc005400980da003c27f80351fae00ec0108d1f008a10fc5028fe1094a10ac31084bb0c4a3f8c0048ce3057e47b47e64045806a01b400784ff056a006c7eb800b0042013c7ec84a52116009c069804502cd013e00d8ed9008602ac038875f056a00ec7ed849900423f4428686091e2a011402784a9040607b2027cfe30d660572022c03b1fb606f4a778152801f02ac00d8ed9006a3f5c021803b1fb6013c78a800f1b8e053c0228fd9140a0522022c2b50042129428b908b004e4712007c04f1e2a02147e782b5006a3f5c00585910076006c76c800f01e63d4c04081bd00c621840c991ef1fb2409c30c842f0189003e0278f15010a3f3c84d8f9d015e02ac01a8fd7001606d401d8fdb00363b6401080451f9a0afc0ea8fe3001e45c43d4808100fe54b40e54045809e3c540428fcf056a00d47eb800b00363b6404181c310c23f640478045018b056c7ee408f80363b640ca819d1dd239ba042c021056e0aec7e68fe3010645c2027c01b1db2532c3c587a701560ad400581b5009e073a01ac01b006a43840b340638102008415a80d309523f8c15f851a806b43846e380631ea6017401a803b1fb6002c24c81b500fa21e408081bd0102006c01082b501a612a47f182bb057e3f3c7e68391256e0a6c89c40639b8e037400d8ed900ba00d401d8fdb001612640da807d0ab245843c68791016a1e8c15a81c9009f0ee416d91c91f9d00d600d8ed9032a06748ac8e6e80173f7c2ad803b1fb6002c24b8fd909363f8c01a8fdd00363b640278fd709be04dc0e28521232a422c192872f00564c147f08c35298e054201acfdd0036013c7eb843b1fc20c94290816a803b017421e80dd21f60312005c55b003605bc00d8ed90ab63f740058fd709be3f7c01d8fdb004200747f189e1183a39bc040847119aa03cc7a9401d80363b640058fd700863f7c0e38021094e36547e6803b1fb60afc00e89e7010201fc7a981a5066e39bc447847110e1007601d8fdb1f9a19e47eb80211f9e45cc7ce927d0f6e200c8a9801c80170a1c7ef81c70042129c6ca8fcd0ab63f7401d8fdb00fa006c76c80dd001610dc28a8fd91fc628448f082bf09fe488c78a400b81ba006c76c80351fbe071c01084a71b2a3f341cf87610ed6002c737819d0116) (q (ReplayFast.packedGroup 6 0x8498486c3116e027ca8181bf12f5027e370803500424c24361859b116e15f44bd81bf06d615da01ac0b3006a25fc053859b00424c243618f7b1a421c4404f88b70afa139c82881bf01a645f488280cd23c656fc0d140cd804234842cd8f7b09ce1c440599051013e06fc8be88b726121b0c06980ed002249cc48588511bda00d44bf80a708ce4e3c79c802d00321bd439980e7003e0abc67c8d2919d6086c41c8366816700d40108711116e4c8404f859b0166033479a848102150336010803526121b0c2cd8f7b1a4222dc27381bf247d02ce010859b26121b0c45b857d0aee06fc01a8d21247d00d64bf80a700424c24361859b2b8a3484388809f116e15f4a9a80cd006a158c2bb8573037e034c0768105132e45f40b18157024a02ca082c1391d3e34e402481632782188c11c4035804203342e386f50afa166ca9a897f014e3decae287110a9e00d46f689a108fe0fda01ac59b00423deca8c95850afa273c06686f512fe3484388810507ee1a9425c8034820b0084984809f2b8a15f40668299020a273c854816302c2171c37a87110dde05141a387390c7a17e411c40cd819a15f42cd953512fe029c01093090d863decae28d210e22027c45b854f036e15dc2b981bf24e61b84069917d000a039c0c38d39055640220dbc0210b363dec0668711028a1b84377836b07ed05164bf80a700424c24361859b1ef65714388809f116e540c0df917d12f626b40e140cd92fe029c01093090d86166c7bd95c50e22027c45b857d076a0eb4515897b01ce214482889cf02c6055c09280b30ae642a44c2802d050250e44c2802d068e00dc6a983f6816708a46b5402192fe073c0e2859b00420334a8f86c508ba06da010c1cf0e7a22dc2be89cf0166029c0e2809f0b36008406980eb028a0edc88281512721051645b81c50042034c07381cb0b3607540e780050afa0eb44cc8d590d0e444c053809f028a52e20eac1cf116e02cc0e282d5247d073e2cd809f28421b9ca8181bf039e22542be86e70dba571476991da839f166c97380a701663ddc04f94210dce540c0df887f24ee15f42b983af20d6068e07593908317191c53240b3ab8a154c053818b0166068c0e78f050afa166ca9a95c50a9e4a4c69c951f021213f44cc866b1e3e007c34395e08317073c05981a31e0a179c04f868d1bda571445b83b1000a4ddc0ea86e10dce132cafd85070aa6502c0c541d5839e1a340d18ded03aa1bcc38486f083ab15f405981cf0b3615cc343923703463c142f388b7076200149bb809f0d1a5714a9a854f134200da059c59b013e073c34692e71eee508405386e72a0649cca7080b3006d073eae2857d039e12dc0e586e70dba3b4a0e7c1a3039e508425481ca839f57142cd857d0dce1c242b980a70387070c4c241cb80421b14a1041c38a9e4afa0d1d5c5013e166c2be81a30dce1b744fb857309463b4c39e93970975068eae281610afa166c45b80212842068c2b9846d12f6118492a84630d0e22bc8c389e30dea3c7c33594bf03da06e667081b19a7610cc69b41a3a84200842cd809f116e1b840d881bf0346061c98d800522fa118434f86892226141ca66803683631b84a1080210b3615f42bb84610d0e22ba0c5c109006d06063a3895e828b1bd401b4143984a2e4455189df160d033e053837c8183024422f409f813e06042cd83a3073a15f4ae280cf03624c240a183a726c20e940c584b901da03ac014814524e2538406041b1819e027c1ce859b0afa06e405d84b903623dec0a284e6836306e42cd84b910a2033c2be839d0176266405e95c5013e1b1434381b10aa6153c9ca41b1837202f407581b12b8a06041d180c180d6154c3358233042a03020dcc09f03024d820dbcf050d8906c60c086bc819f571404f8181116e0e9c9b083a5247e03b40e5409f8302166c1ce857d01a202fc06784a3096e12a404f89988303166c1ce857d036206040db8573094615f42cd839d036206040db8573116e070c0dc93930dba5084719869105ca039c8894181836222dc2798181074a071491f90490397058c1e041c58afa1154a5a41c38afa1c7c85041b98afa166c1ce81b1036e15cc233802b031602ec82341b789b24e0a0d8c59b0afa540c2bb81430dc2135c83d84af2726119a0d7c31b1c4204bc5a04199a47a32720c9c9ed03bd061623784fc82f312c494e4167aa0e43e41564153860a4b9a0a7c70922fa3fa42dc41498a5253e43108d7a828b07cc8ef4127825e049c580413f828a0224aba413d8b0a150c2dc413786921bc2098c2f50c1504aea408600824f0d5c5c040fd81fa43dc8e740ff8f6a2baa07ed1cf21260f6430240fb8b961812022ca5f14ca2964022906081eb05cc0fc40e1944629d45369561145d03561a88fbe815f1b8c1ca40ab825e271a023c1a90eaa039c023409f8e86131c373871a811f161c2ef406380c643ca027c6f50d6e0e947bd8711009d018e04780af0d3e02ac577809f16561bd445783a314422ba40b980c501562bbc17c80af00c62c7c04f8b2b09822cf41c285910fba3dec3ea933b166502be0628b0101562bbc04f8b2b011e018c58f80af144205cc06a882b2776576c58b40d587e2018c58f887d1b8614ec0ae40af87e22c040558aef013e023c37a88af1ac21a9c0ef952514fe51fc2fc8267133e402a055c39d21e5) (ReplayFast.packedGroup 6 0x626253834c814302841ce8bca814307140e6926911f2162464a80a1021a47f40d380e702e21524653815d226a1f7440a93c50cb631e2050cc95014a329c47c818917960e6c1cc897b18f205749e2881b0f9e042c1cb80a0831306240e6c06b0405062693481890a9e32520c4d2690a66008465a810b24f502962c4822e814323345c140979ece384203ed2bb102e13840bb93670a0e2cb47448a0114d101ee89986d3235d01e658c8a2301122a0203ad36d05d501a6034874700e901de050868e80eb01f403b89ef0a0e245c0ff807700d201d403e89ef020e141c48b812f00f201ec73a8397129501f637a8077004227942838917014a278c45789c504ee22f203bc74500d101d6034874512dd01a6283807500d223f4185892303fa234403b807b26be07ec8b4407580ea07f43a488ec80eb062403a81f503f6025c2a983790e5901d616e830b052a01d403c807700f60a343de87c10f921e7c03e922706c208f418d8929021a39840e6407d852a0b7403b807b051a1f043cf87b921aa01d403c807d0a0e0084484921303420a44483430ba99a062214ac18900ea0a54a6688a0852b01d40fe889b00d2229c283889d047b0d5417a807700f60b740fd823c84ef01e403e8077104d07f628380a503fa0624379926283fb0624010807500f201f403d82770f361e743cc87c910a643543ec82952426157c2b081fd0b221b54261890d25ce26dc4a186ad0a8e023c021868513810a560c48507004201d403488b312c624244dc81111cae533449542778a0e09dc03a806900f201dc45388fd244e257213bc07504ee1d2445e427784ee141c03c8077244e025a148c10d039909de3a489c4844b1c2c3348a8483fb141c48341cd8b0a153c8a794bd22b242342dc840f1c9101d603a818980d225d43a48a0c827b48b418583b1015902be01093a680eb141c03a40978e92245a034ce1b00d101d605293b480d301a44f986f500ea01e403e94b913d2025c41781cd0ac2157c4e484c30b2204f44eb40978fc209dc0fe406980ea01a4503893110b607344f189c880eb141c052406986820c3c052806911e6025c03a88c500f201f403b8739297216144f488271391025e03b807b0df21ccc37b86f5123a27244f981cd0f822362034c075118a01dc03d831f0d4627240e687e104ee253c04b827300d252e437c80af19d224740c48ea7022233d2034c9b3118a01e403e807713d2484c41887a1244e247411280690b7617240fa89f307de4af213bc07900f60e1a0e6c075118a01e403e80770f3e20bc9139213123a09dc4f4407580ea01e403e81cd0a0e24741488a07063e2c344e486df052a253c48687e1105e484c01089e8852b4e7435182730a6d0a46283891d052227cc498885d0fc624340fe42918fca073647981cd140e0d0403b807b03f60a443dc8294852301e43ec956f03fb0e744a741cd91e61ffc4f9807700f607f473383c106a6283416f865912060a4448e87bd24ca073441e89c909f226ca1a0c507123904ce26784cb099a09c4099802e8677085476a41618a0e0582021c2730d461c4c1c0869907621d0415280430dd90cce40e8af0866345141594271805a1a8c2eb8270864b020c18b427184e20c5a190c31304050c5e34b92d30d350c1ea1490c2855b541c6c782ac860b15e49fb42fb880a102c029944a85f307fc1f783170f961f34422865485470a8ca8842c38a6a48aa0f7c1ef058610f421b8fe4846b10a4215802d046903261ab80c885db0b7c4ca429b82d605bc93b91631a5904b600883530b0a07541f8871d24ca3d9c0e281eb2a3a04b48a4829b042a038c2ee81ed232219d44cd867b1d410a6e008951d021a0a6c0fa801124ca07541f8871d05d7370c43d90ef06361d1410141d583aa14e419141d585b60e8c45282db07e2161437b87391ece129c30c81d5016e09749b041d58b0a14cc2b28b39069607aca8e812d038a49940ea802d0bba25a41f641d58b0a14cc2b28b39069607aca8e812d1ece129c0e286f70e3a4644a62873f208e0e943a084b909fa42ac48884ed04fa19cc0ea42e387fe260c03842db86c62292038c58b0bba090c1fe86a5025a496c03840a9815221dc12682411d9d006e00d8d8d046e362216cc62123224b9a166c2df05c22a72165c15d05be4f6215fc2371b710ae60cf812f020e0c1a15bd01b1b010a8e014802328b60cea150c12f0da22dc214fc2f523e906de03585c70cd20e9475b803b0c0606dc434822c853b04440ff831b05c615743e6429ba67e077a143c5c92a950036006889284fb1b8470a41398e0204e2050d587014109ae1ab8a4883c335140f0425b861e0cc204bc31f012d094e8229312848f03e4adf4245804251ea11fc5c7137508e622b895084671634a36422992922412113c6bf05d9048e5b68122843704bc9d6420380c62cea006c6b9001907e60768dce83e7057c94141eb82ca11320f3c2fb232d07562998c2a839f173439141cb82224c2a0e2c5891dda51b20e1c37b0aa63eaa01dc66903d650fc87b86a7295600ea0dbc70b0cd2559430141a386f64e22027c39d009d0586ac68c4282af25b49724145881e0e4a09cc359066504963a28062821704bc1ab8b82814302840bd4105889254a2066cccb226502ce0fd8ccb2709027e1f4865f03fe3a54360403586ae088c0044021806a))))) (q (q (q (ReplayFast.packedGroup 6 0xbf41ab830f04360084055406580420192047c1fb05d90196032932d028e07f40558357030a0d7c0e08b210a6a023c0da8a23025e0d4c14d810d0312437a0e0c14700ca04bc1a98aba836b01941a98faa831320443ec839d051a0ccca8b414780ca4cb4055835f06ae247c1a98fbc8157019499680ab03fa04bc1a980c5047224ec7de40c5818a16cc4e740c586a657449968f670b721cdc1e0834b01da051c6fc84a51e4a26840b790e1064102ae032932d025e0d4c27f80ab1f560314517829b048e0d2a055c4ff265a04bc1a981d10a7214d455d8b6a80cb154c055825b06ca0d5c0328643025e153c2a48b6b03fa06244148b78831302ac1ab83650a9e152412d80650a6619cc2e386f5025e2dac49d808f074e0e741d287111a42034c4bc81890e823cf4326955e831312e47bd8b6503122e02055c0c50a9207f42a7818500ca14cc59086750ce6023c48f8d21208e02ac2c884b91ef609dc093818987ce113c03e40ab873a2bc404780ab253206242c48a22830b04bc56d835f144d01960c28353267207446818239047a06d41ab8b310a66153c2a48b2116520fac7d385f300ca398c3fb8b010572094422384112ab506d611c812f16f202ac0ff854f0a922dac73181fc830b15240c241898dea1ce4aed869f04ee254c0934185830a04bc2a782d121f254ac43493c0830b4ab40c281c10dea04bc0c483650369062637a818915cd070637a812f06be06d60cf81899a420e7438885c72501061695681fd06a618240c281d1082a0624765842b0b3a02fc353800a8313080c3a280aa830b023c299812f06a600d41b281d10ca6153c5b5839d074e0e945a082f7030a28bc0c78173084647da0c2c7e5139a0f02047c1850a0e023c1af8e1b05210616097808f1c362dd41b2820b15c5023e097808f16960d842838ae2811f0d6c1ab850715f501863a4808e80b7016c70d804900c2023a02dce1b011e154c39485b10186016c0478e1b299a062407985530e1222b4a668a850e520b443a48c07044610547f6853517da16140f581ef0bf622e2061ce1b125a035c05b80c305dd035e002904e811f53340248ca90a0e2cac5b9808f18160dec9c4810b1959023e0478c850aa6141c59581b516e601246548ef10e52190c65687050446250456180d701e2299a06bc049216232a2047cb73009232a42838b2b0e121bcc4d585511816508c3948643195a088c4a0820515850126a66818501ae141c59581b501e6012464283eb0772176c38486f316e62a14321866f013e0a74ab08c6914ce32c404786a1189a1adc81e8c36836b04bc1aa8b72830b1d2406bc04901e6141c06b8b2b190a302c32f81ff0d02398c64b40d78092035c384850713a62bea06bc0f30cae176c0e681ff07d617ac42487cf0d82386ca668b4a8093176c38480f3030a195c02480d70e1e26ac2a88ef10cde23c43a48b4b2ac2302206bc04901e6061432b85db0e12141c497870f135615441a982e901ae092c10a8fb90e922d2c54c82f527ee02cc3e5843d298501260c287090a0e26ac02441898e922d2a0c2c55116de141c5958ef10c86176c38480f30e1e2dcc337809f2ac231a465886bf0d42541c42c40f381e605720adc12f06b22dca0a5c0bd017e3b4208cc0ef022f1d2460640f381de573a078c111053d03be3a487092491035e16f82e1153101863a48c0480b71d245fc40498e922bea01cc0eb00d2458c7489099222247940248fbf20623b94079904300b640ec24e80390eda1e9c030904102b63c9c7848f8f2b5203c428480d903ba26f40e48775202e0a0c1dc82b505cd01861e280d680b703cc8219099009200c48f2911122c6399402d819500c1016e8188ee52082137c7488f8f2b5206d402d8da301de11bc0c28283207e14bc3988f131d65018603480f3208642640248ee523ca40c48888fbf006200648b18e910312109403984ff001201840e981192082056c7938f091f1e03c4a65918f0f121dac87f89af07ca045a08ccfbf1d22002411b9017208614cc7c7816b036a052c6d1877928f103ce84c8049003203cc81d91910a4222aa079d11122c6479484c8049023203cc9f78ee520623efc1b1853309be10bc7fd8b0903f62a9498881ec823356a477240f380d242640248ee523ca40c48888fbf006200640098017094e03cc81d84250a42144ca3184c91e4e41049e0807300be03c426f917f14b60024523878103a60f8c3a540f3a13247948188031002a458c74883c51f1e03640798f690382063408c8555207e125c238852508a103ce8b18e912132479481880491dca3e3c88880f3069e0d8e2da9040869f14cc26f842f0e6233540c28a52831342640249163034a034484c80491dca4794818801322c63a44252903b0312128c821903f08e200e43b689af1f1d00e688a878b22f641040ad80391e4d0d3638b930e86932c040ff8cbc868f1c44384819f0e2a141c1be810b85a200d204bc7090e2a2e0c388819f0446042c37d873f012e0a7a1a1c7090e2209ac0cf4341945e28741358a768643426cb01430b866a0c82150c6732a9d0a5628380c58e8a0312148c12f16ea0d5c596428d825e2d041ab8af084ef04bc58c835716c908f6085820283fb194415041cd990207f45d681cd025e0d5c5b341cd85ee36b46418745190e1c2c4e981cc83fb0e740e6c74917d9) (q (ReplayFast.packedGroup 6 0x576c35380210e3a19cc1d1816113620274083871d0ce6008414c95db0b0a00fc1ce8d0907461a9c0b0820728e604e40fa850716da05b41a985b72bc905b60ea81cc82c348d437a85070b92456c7a792c503ba08920adc7130b42084209dd51322dd04e68b1909b2a71041e1d18107073a1c844fd412d8ce6552a083c15b013a1bd4010850703be0e741d181070d3e172496e91bf04d242ac86495a6820f041c2a781070b0a2dbc1d1809d03be16e409691731d1d041e0ad94b5073a0e8c04e81df03ea056c37a80210a0e04e4910847d020e16241094139873a0e8c39083a7013a00840ef81f502b61bd428385c702da21fc11b912d2536001437f82a90782005c00a805500b20d4c18686f10a9205a40b0851d027604e2154c39d074605b404e86ff10fe0e9c39080050a0e00840ef85a1046e4a6c0ad912d0b8e0e940fa86f507820d4c48889cf0e6e16dc0fe82a90bf618840a4813b02c204e63e9874500c6057409c8d6514590aa62e3834d231a17fa11bc5891b5255dc927416d813a171c1ce83a303be056c37a802102d9041e28386cf020d05b6283921108fa08dc9f0415b873a0ac404e82a903be07d438a87130df61b9c01085070e42056c00b8019055a4fc4ad3810682b7027415481df0dca0084283815b0d3e43dc8a0831682b70ac42838715013a0aa40ef81f50e261bec3738021074e041c2c2854f24c22ce409690e102d9041e0ea874500c60cd415c810702b60d640558b688573018c0ea83f10e3a0bac8a192468563027415481df004216241ce9577074e493c96f42ad813a0aa40ef83a525610aa6aed809c839b1c9443d8161a1de1d1438e82ac820f018c1ac8a2c813b041c0b083a711f200841ce814b013a52d4823409d820e058427983a700420e746d48099013a0ac42c486dd039a038a0b0c10711f2141c11c89fb0989041e1ce81610746041c16d82b92ba60aa443f83888553141c11c850705b60ae4ae983a3020e0aa438e8f1f0e8a29ac03183db19110ae60b083a3020e141c16d82a90e3a3c7c43f82d505c208e415c42e1863e0e2216ac50703aa244c15c41aba6ba0bea0b0c2d5074e12a415486c507460c4416d83a3020e1a8c4f182a90e3a3c7c78080d312f603ac1588405057214cc1c4958302c206aa15cc4fd03ea0ae216dc2b10a0e0e8c08381ed00421c743a2841f14d632a4564806305ea0e745e08f0319362dbc0e58c8885530e8c1ce8021020e0b6c35b83f105523c0489692870e8a29ac6548bc119763cdc56442db820e0084283929f10fe16441ce874500c60cd45358ca917824f9464d42a99a421c4478083a305524a7c43f863b05b6075c1e0913f056a13f216dc10725d90aa61ce810725da1adc69083a50e82411c25c84fd220e0aa215cc507055f1c746e1887b0e8a43bc15642a99a421c440eb9047097213f40838507004244b40f683c11ece101400182af1a721ccc39b82a9139e16e44bc81651aca5012157d39b055d0ad669095d68563141c11c42ad8616018a14dcb7f0ce61c4442c42258742238a017c5cb0b9252743538a1f005e28243034105820a2ff43a48c9e820b386c0cf8745193d010eabf94cd044a2fc41568bf5179e0ad44e18bf7044a2fc45a385070e122bdc168822304d600d454a8a850e4e42c4082951f00862fac2d8841502a6169437f88b90fa207ba0a9c70925ce054c8be829b0561010e01085a11362010c8ba42b58d4a270c7b08bf6844b55fc5fa8bcf044a2fbc32b8065168e141c57b82f5056a2a54a038903013e2fcc13286bf17bd0ad6112850717de23c45f98af717ea2f3c32b9561168d0ab65f78065168e2fd42838af705ea36b214dc0e726ed096e3d480b4825704ac8a04251a4a243ca11bd0f72422136a08ec3ad046e3584092824710f643bc097811d03be07d4899949a823b0494097824710f643bc0ef81f5226604744098745175e2ee49e2815c846f0474092830f048e21ec877812f2bb6077c0fa913306361d14923411d824a171c38c824710f643bc097819303ea0474128831306360bcc086949f04b608dc121425b848e21ec87781f5025e0c6c899929b0e8a4114519912d06de390a128c125025e091c43d90ef0b8e064c0fa913304a21bd438c82070b824e2c37842518e8e0e8c49e411d8b1a04742e38193040e0494097824710f643bc0fa9133128a17042e386f50e3204bca4a82510de1047608e82378b8e064c38c869f0d7642a442a411d824a04bc123887b21de171c0c981f5023a267411b411d824a091c43d90ef0b8e064c0fa8719023a1634097949f0a16094208ec24710f643bc09285c7032604bc0fa830f133a1634908811c84a31bbc17989b509f5049628381248497083c72381de848f0e8c1d682470e8e1d14a63812f0a0e370c01080630a66302c16d8b6f0b86270c0e59424848f1d1c3a283a3171908de1fe914e840b277c51a41fd8dea1d620eed0c127720c320ebc2e5208d01a6034874a816b01a405a41d3a9c219d20e6c1d711124a2a0e4d0311d8a40ea0e0c5a51b2906d61f781ff00ca0be436b86d90bd23cbc27241898fb243540b9832b242d06166be82ac828f17044d384f681570444983831880cb141c0328507028e02ac1ad835f160a154c055835b028e0d7c9978b048157141c0108185015625420c2c12f06a6051c4708aea828f) (ReplayFast.packedGroup 6 0x50c09e8adb0042068c0798121161d04f606881ed03a2277c541813d03462aaa09ec121004203ca09cc15d03da1a9406887090cee4cb42a3854d00420e9430c81b701e60e7423084c317222e6c2c893f482631a9c0f6412b8d3e07b2068c3232b2e07440ae806b16260344529812b156204c461a81ed0042312c0e58ba1072e576c5b08c2901120922098c1ed004204c42e4839d174201ac58980d114a607446258173027227b40fa91330f8a1f340c4879f09864a3430c4139873a2e840958ab101a2294c0358b1303a20574614944d22ce023a098c06b16260e745d0812b156207440ae89df18b904ae095839d174104ae0688a5300d62c4c0e881ed00420a6462585852616044461a40d1846231741ce8ba10b1201ac58981d102ba07b414c89df156102b634f85c90e3a0c24339812a813301fc0498099027a060c0bf80ac813704c404d88f903be04e40ee83b5298e04bc2c4829900421c7404b81ed139e072433a81e71a1e22bc20280d1076634845158ed11eaa0c0c0b1815f1249034609c83b500420eb40a5825d01a2169423041e791f216244e7829903da025c69f862f02c605942028f5519c234dc515843304f634ea0efc0230262026c0ef858902c24e4c47882990e3a19ac73941df8b12058401188f105323d2a0eec5330b8607520e4c8f90b120a6404b81dd1a62343c20283ad0b12273c1da802102964b7c515827b22c607220eec589053219d209cc3ad076a00840a588ea8137026c5008130813704e40ee81df0e8a008c38e850700c624d4a16809b0e8e380ca698be727ee362c0f441df826204e40b080b98ffe02e209cc3ad0046141c879802303ce0844123887b21de04bc0ef81f50271084601183b5076625c44bd41e780460796283824710f6531c0978250826304c414a85070046008438e95970e8a1d1c87994d3284a270c60581110a7644920ccd13304a504e689990448263091c43d90ef025e008c38e8507138643cca1294c1075a094a05cc02308bd00d6a6980351825025e05c81990a0e1c2404b8b190e262ca4388819f0272080c589939f20ad02e601180970a0e43ca04bc0970dba02e46f481308173079405c809702721c5438887130dba084458684fd03ea079a108c1e50172008c09c87150e221c4c2838747142e079e3a3802303ce08445a28b4912422d3a108c74706b20bd494b89f10f9a2f944ac810483cf008c0108be3180a2d3494b87cd103221d40f641e5812e1b7434f88af026302e401181390042141c38487150e2650943a287471202534c0888935224a302a05cc7090262025c05c869f0e221b943398f4f0e7a1a52098d5db017302e43848711033e04e438a871303da425c78f84150332007c20290c52096205c95a8235108a41647f593370c2204c20ccc0970dba404a05cc7090e2600849b28711033e1c540cc8b70812f02e404b8453039b12dc3a840978e2a058404b81ed03ca1c24388819f039a0084389936502721bec00f822502632de40988c9c83cb1c2438a81610e22067c04b8713042604e205cc71502c2025c01087090e264d9438881390a0e1bec36e81e515be26040b0819f039a0084322821105ea4c7487e91230f8a0fbc100911903ce02e463b41e782c2141c68781e6842305845c541e58dba084483c87090e261c4438a8139004205849b280970442067c0e681e4844b192487e82f516a217cc5b8422182c2067c109c50704250846384871502c21c440cf80970e2604e4283821104272ca45988b010ef62c4a108c71502c21c240108711033e025c0e6871326ca04e428386fb198a32fc5c18ca7196a24d463c88e705ea113ca0a807d131221b48e6860d0639079e50d950114da192c07041e5997e2e0c6538c1b04422b520b0c0230021025e3848711033e058466285c50e120084389850704061c440cf93650e2a2e0c98e87c5012e4d7c56a40978a0e1c2410187e5012d0586aed870902c21c545a885071602079456987e511321c440cf86fb024e088c14f41618e12008438993650e22067c28387150df605845758b2d02422c620b0c5c502c20bd4436884d1c4505860108b7502c22d9205cc5c505ea1dfc4298eaf0e9202e20f2c0210e121c4c9b28711033e141c38a86fb03ca2bac5968b010b8a576c58c844f170a2bc41ce8ade83cb0084384871326ca1c440cf87150df60d0c5a88b7502c2576c5b241618d5e17144b5885710861d2417b8b55073a2d0209cc5070e121c54388813903ba067c5908b6b192a09ac55c413983ba07943f280210e2a1c4438987090dca141c0cf9365190e2c845b58c9514be576c6318065027204845d88c9303121f140b0930c83cb008428387090e2a1c4438981dd033e4d945908b6b247a322a0eec023138507362de85c5197905860fa82a0801f141c0074139873a0d1a083c37d0069035613a8832807f085406a4023813a041c14c803f040e576c0108161074654ac0f38161013a041c14c85c71a4200fc10782070dea008c09c8d67016e37e209cc09d02c2171c38886f500461bc40838299007e0e741d291072bb6348401085850fca0bc40eb939b2a71008e083809d053200fc1ce8161074a441c09c8d2107e2161438883a3040e1f9428385c70d4e07f40fa81e5061a008c0eb83c106a605a429982ae82db141ca874161873a041c04e82990b0a))) (q (ReplayFast.packedGroup 6 0x10c0478061152d064e60186cb0136300a026c04d1801060e3878b4882f7044426e809b0042300c01481cb171205ec18d87cb0f9a1ebc40c90df294214cc778864300822fec394803b020a533421e8261169105ee0fa8021005207fc0fd8bfb152e08fc0bd8059075a30040828bff17c204845a4416d804200a2000c00102d905fe000826882cf00049444145800205120a4c001029104de000813682bb0004ad5414b800225e20a3c0011619050e000901282730004b00413180021872095c00122d504660009076822f000487540f380024282078c001282103be000955e81db00046b940e98002555206fc001115d03560008888818b000485540c18002425205ac0010de1027e65e8b3114da2f0c8398aca80ef00049c9407580021ce2038c30300ed004602d9173000a1c7400886a507fa08a41ae829b02c101261ff807080230004002805b00ea17ec1fd85f50bfa027c14a85070e3a00ec2a780230022561c05a896909960ce4855866706fa42dc024904080eb000404f805b03ea0a5428380050e3a00ec2c2914f0a9e4c9c08684f524b61b9c37586ef099a24942fc80b503aa01d205ad587062e078c4b4409f80b600142018055229d016e00281610b92064c04d4049852a00ec299805b0091020e2a480c480e70004854919107ae18741c68ce4800b026c0028091111a08cc79f911e800b008c3a38b4d04162bf417a809b0076001454d8b6f1e062fea002c00100461d1c5a68005161a004202ec0011a1d016e011805b0e3a141c50d837d0071016e333803a809321946f98435088237c2014c0490052282c02d404980921d1c95180230093012402e8cab0a0e07fc596404981e6233c1ce804918d6017465583e9005232d432b8d17010e082202ec00100ba1a9c457802880bb017402480290792082202ec39d119d0126024805d235a00a202eccb5005228049b28c9900ba2dd41d1811680bb00040148d0f158a141c59680f30e0e35848098cab1966195c7c64049800200a46268d61195500a6014805d0092233a030c54f00e5012603080290106012460240838052017460694cd1696154c51e850715f601943948c070e0a088c02d8b6f01e10126014805d00923032039c271028501763a38029254101660009078809b07fc0984029874603cc0268e1b00b232ac014865700e62b14041805d1c36141c0268b2d00b232ac5628a69073a27ac5de824f003a32ca041c507165a080432b8a6918d60fa40448d1680e7013470d8059195601745ba8507165a574c04f8c6a80bb013470d8059195629a42838b2d190e0c04148829d07d603ca02cce1b0a0e01345968b7514d227ac0148059158a092404489fb18d501660008e1b009a576c63580f30d4e141c5968b7505ea29a44f582910456321c04b81112a020f9c3e5838b1e8a202c25e93650a6611e41ce887f1f7a1684295852703f2021c0b3815502b238944ea863e809b1d14014404187d600ea014ce1b004632d200ec54f28b6175c01480170b0e1a842b284b90826085c06a80d2800b0cb40604001803a001439980410002458c15940419a2a0072000c01d22c6007402e815f02b2059401d81190e6a1bcc37b81ad009a000402c8d0d19ce346c0ce8ec9008100060028cf319ee0a2c000404d8076007437a86dd0de61bdc37c86e115962ae41b383eb19fa33e429a804d223614b4560405d80e61bd437986750de61bd46818d3080b31bd437986f70df203ba00ec1a300b2001437a86f30039016602c803b2b120574ac4803b000a1bd437c84a503463384695818302fe18dc213842509fe144c28b8d411a0a017431982411a4d01760dd80051a56037c02e87350dbe1b743998d430c720aec2508139016a1344859947480b3016400286f50dee1ccc37c82150c6e480c206848b066101ce37c80050de60f0450d400580e6020c00284a9125a075ca64407381da00ec4be86f50de61be403986711e3e33846a180e923ce426469b8017003212342148d271a761854217819f1a7e08e40b28d3080e7562407686f50dbe1b743798639131601cc6818ce080e703a484c801900e503b60a380ed094a12ec0a3897d1eca03b404182b50255051e036803b0e6a1bd437b87332b12052c202848b00ca11bc0a381a31a7634c421b8d3f0b6a058c6a08d112af613420d1c6f50de6340a0a5c06d029606c20c1c441087a34da0bfcd35087e34fa0aec1b90297052c4398cd8829710c421c8cd6828f33bc6768439198d04f604d801e8107004c041802500fe354c7ae413980aa3af2095c2c705dd046637b809a81df026c1a8403b8a0e03bc01d815d02561fca01dc13d023203440f695090cd21c3401d40ef81a2386c06881ed02ba1d2401080ef0e12141c579895503a2182409c8bcd027a2d0c1688a850e0a09ac111812100122a4c5ec8727216209c451b814301e303c402141438b0a051a09ed4cd01a104e6068815d0e922d64068858702ba1d242838af30de609ac8508a928257386c068411982ba141c08c812b0419046606881f702561c240f6869f17b21a945e6873705322a4c0ae871d015e008408c844f05d20b2c54281fb0bf23eda098c06511f504ae09881390746034409581ed0d3e05745ae8aad04d6068c62a412b827201ac0958b008273057409c837f0cee0e8c035873701a207440f682990d4a) (q (ReplayFast.packedGroup 6 0x15e02880550b4e004c778800323f6438400d8d45265a0094018870902d2015c039807f06d2576ca5f407f8b4e3514283807f02ce17dc060407380424ffc254850700e601fc25d92eb016e4e3408f407fa1c200ec17483fd097219bca0984911172045421b8d4f11b901ce1b494bf0bde17dc6b081fc80ab004c8fd90e100a2006c778909f265a141c0a785b91ece0ec42c390c1297e3dfc003401b80763bc48fd80131a8a000c99682e9004a00c484f80210e121684500852921a645f4152815902aa0dfc88f8491117202a420d84371452006c09d910880a3004c0288ef100e6015433740738b664b9a02ac5f700e90146009872905460154975805080ab21fc97385a7002647ec39482a31efe000c99682e9007600941ef80311de2190c84f80210e12141c2c390e100a204349ff836901d203bc2dd85d300aa28c408a832680ab2a1c45d88e50c62232a028c01310fe4b9c2d38f7f1cf900960098ef102820f340a292e68027533477880030a0e004c01287410c4216e4337873701f900962528ef100061c24283887f25ce09ec845814b0b4e1ca40398027075e3b040604013a13e47e401d801300620144012833d0209014601d94cd002600c477892e71a8a0412012c03b1de2427c8fc80310026009402882b7299a190c99680030e12141c2d0810501d20b4430f80f1044e1ca40b4814d021a01542df807f14fe5584544407fa13e0d4c99680030a0e1d2470f8a7a80ab0b34568405180260adc0188ef1213e4cb402880e7030616e406d805500fe02fc1428fc1086e3f0a05fd001086e23d203fc055087a10cc47a82851f8d015603f8055050a377c2178dda80ff36e41428dd880a30adc028807f1b720a2c6aa407f80aa0a2c6ad842f1aad01566dd842f1b7d0146028843d08660cbc7e34051a17e10dc7e0828b1d25009601287970209004e778909f0e12004c0ac805104f648bc16c40518b42052443f4013a13e0084847815f01d600ec8b181590026005402a807f034a53340018507017e25942b284bb2bb6224402840bf8b6609b46fc40518006141c9969505007600c47788643213e0d4c2ef896500ea365425d80d30d42576c1d7813100a21d2450a405185d239a43a4805100860fac51f407f804206fca9d81ad031901560ca9091135101461748fb31f823c3c2828326806300c400185071de2427c10a803b265a0ba42fd85f90e5243dc908802122e6473c15b89e302324ed4a8f818d1c4e44fc6b2816903de0cfc02882dd05be2902028c3bb142500c60018507042a0144aed924e800702fc2a9932d213e3bc4001807f03060352001c03110fe4b9c0e380bf0aa6427c778850702a2000c7bf85a5227e030c38480c500aa05a2062c219018a09f4337415180624b9c057c5b3053100c63a085530b723bc484f91f90a0e02fc0a8910b0062161c2c286371d52275439b8331241254e40578589004224e416980c3265a0a0c014803b03de35940a9803b14aa064c021415382a63e4c3e3953d1d2d054e0a98d910ab237ea0a9c241203505462a985b90b0e427c8fc932d0e52547c1b98152828b16848c8413194d6288419a82c514e5030e8b980bf818605ec1558061017e308c06dc5a7038102fe07585531de205ec03080db0b724cb405f85df05561c2438e84b900765334a8381a30e5223c40d8814504fa47b409880b50ba2174c0d58104828b0aaca83803b0176018430d8621036e0a8c202815109ba4e1c0a28491083622e408a84370a7e28a400d8821259106de1559507020a00ea0d8c4b90aa6068c394932d299a23c40bd82ab2a0e00ec03080bf017a177c384850702960a048c581048347154c778817b00c20a6433740af8d2202ba0c9c74914b905ee2a98ef1213e4cb40bd80db030716242c38cd30a0e039c2f385b325ce12a48b8826f000d05ee2a980db0b72169c2d28183017a36540bd891b097505ee06d85b90b4e16940c183af02f600ea0c1c0e701a505ee8ac94cd0bbe141c38485b90b4a052c778932d0dfa458c082c1ef092222e42a289d9085e0afa030c737056501360328c0100c22fec01d86570a0e2be40828be1032607fc02687ad00b20c9c10a82e904c60ddc0368fb1007656bc393843d146228447d94105836201845fd803b0cae0fa40108029020a143c5ff410597f600ec1f48657020a2a5c100933d1b3a21245c487cf27ee0eb45a441058326542c3518a3b02f6278c0214061820a010c0c18be10a0e2be40c98c0100c22ffc057802102f600a451d803b089e42c433283e7152e0ba419381fb203a40a42fd8fb6820b060c5f0850715f201845ff81931802153439481050d5e15342c280210b7200a42c8896b2976215c25e86d90f923e2c8dd41838d4a141c57c8193180201845ff81a3147605ec02183fd04863b9c08681051076060a0d1c6a5276a064a030c1b10346018451d896102f6007402141a39ac20186030819314761a7c9da40618a0e2be40d181bb03261a7ca848105180225843878b4904d62a5c01080608347068c28387ad037206da0ddc17b008506e6107820715f225840bd8969008506de0c995ad032a2f8454b95c9011204140c9870903ea300487b82e9064e193c2598e8304c63a3474387270bf6407c01d41a3834606c62838af883471a7c0c981a3276a28ea0d1c7bb18022f844b0802102f6) (ReplayFast.packedGroup 6 0x26e17b82f50135064e40693f880fb1b1c0a4402180fa00ec2ed8b6f0a0e0084277818d0052051478f83eb266e211c40c8177294214cc2e18193029101f603e84d3006101f601d8b6f031a0fac43f86ad004200a401a844f2c1e01f432b85330b86062a0c9c7490249063602187490055062e01080290982141c10189350292030c999838b04a6060e1d680908063031c3a480d4800b0014018417d800a081201fc005007d01e6002807880fb001403e40a1800a02820bdc0050519059e002827682c30014194415b800a0d0207fc00501fd0566002823c82a700140d74151800a062a09fc005027d053e002836681c300140704045800a01120a6c0050f690526002827e828b00140cf4141800a0d4209dc0050eb504de002943a82670014a4c4131800a4de2096c0051c2103de00280f6825300144734127800a066a092c0051e65047e002944e823b001448f4115800a2302082c0051395040e0028a0e81fb001465340fb800a2eea078c005165103be0028b8e81d7001460d40e9800a318a071c00516c9036e0028ab481b3001458c40d7800a319a06ac00517d1031e0028c78818b001452c40c3800a29da060c005160902fe0028af08177001457540b9800a2c8205bc00516a902d60028ab8815b001456a40ab800a2a82054c0051751027e0028a90813b00145e5409b800a2d0204ac005176102460028b82811700145214085800a28d203fc005158101ce0028a8080cf00145114063800a299202bc005145d01560028a5e8097001404a8d61006100d6002805525523064283803505321614093804a806b00149548c190a0e049c01a804b8096018a01ac00515a64aa460c8055198a008401a8a750a0e2c040428c770746022402b4055800a141c0938349000a4aa460c805500c70e745e44055800a0084014803514ea141c8978b008097001401080290a0e2c0401a8a750396324a01ac0551ac2012c010803500c615fc263817d0489018e002802125523064662804b15a6141c5808035017636a404383a300af09245c04055800a012c66287491832037c33f86aa8097001400f8956806b001495340258b120ec41d7932480231a941fc80fa800b001403380570171001600884fd0136019c0028073040e1724125958712d10046008871d0ce6019c03982870135008e8b1909b0096451a002c5070e8a018c04d80670a0e008c10a84fd0d42004402b871d00763c7c3388005004a2b1c01a827903e20bfc55e8539082a153c82f4035875a0012012c5070046085427e802510f643bc002871d002219c478f805700ce0a540fd944d270a0c6c17983ad021a467c01d86a103e22efc7e4841500aa2ed2011c02300ce1a7c2e480110612141c87b871d01361c54096865d015a0c5a011c02300ce1d1428380110e3a0df430987470069004603f80110e3a141c011803680ff026c18f80668023019c00884ef02390046008809a80cf019c039c02300ae117a033c09b00ce01cc0fa8161048e21ec8778023052a1c741d68199024901ce38e872b09f9019e0b083ad235a026a02bc05700ce04bc039406780ce01fc04894c7048e21ec420809d011613f204ec091048e21ec42094c700fe25dc0fa80a90156027404d805700ce027c7c440ab8122091c43d884100fe36f401d40a980ce038a04fc4cb099a1bac04f40918136027426584cd0dd6019c02b89fd0122027e35183250265027602b80730a0e026c033809d09fa04a4054809f0136019c04e84fd048e21ec42094c72a660f7c8d481ff160102a604d8067013a13f42c6807700ad027e03f94c7048e21ec4208976813b01fca63824710f62104045c1f512ed01fe3a2874700ce008c5f3407393fa051c048406780b2015a02dc58f0255015e01180572522026a02bc0910bb6079202ac8d305fd00f6332803a80670f9c01d401f838607143f2805d0066027400f40338fca071402e84050386162414181950772340c33a8f9500ce01d43d2876b00aa47f474c80d9011600f40198fc503e6380202ad16301aa0a9c7008fc5049a408a028c535007500c6abc8055006219fc536403180aa161c01889cf193900c60188bc3004200a40b9850716620bdc0288acb00ae322c088803b0a6a0b0c055881110361f643d08289242d015e0108029098600c45e18173032a0154028850713ea00747b3809f0b2253c202ac3a318de0144565805714da022465f850700aa2cc202bc05100622b2c65f8507166200841d18b79049216241d3808725bd01460188507166227d45e1802100a200a4536806500ae35a42c281eb2a3a043498540578a0e2cc40e58c8a80ab09245bc4051806227d401091ad012e52d41d283a71da100c61ce9578805b02641a2402b81363252013c06505760b0412f4025848e016a00dc03b08223d9450884451f8a27443148fb304823e7a001c5530005004e0298000800f080418d40038e12141c996909f1de2004c8fd8025003600b4013802b00320f441e9815b21c2000c2c485851d3e04dc00340039de2004c01d8003223e47ec870801b005a0094013801902b6141c0158031265a00842b289651efe035c0b48051252225cca2d84bb017a08b424888b9022a0c9c20d84371bce36340638d5080a33a7c9da85f7238d006e028801b002647ec778870900aa169c02b8f7f2a36040c15185ef0169)))) (q (q (ReplayFast.packedGroup 6 0x41d1839d0e860c4404d83a504ae00bc36281f501f205e418c94a50f8a047c0918752804f3bcc77c85591d75006e01380590035009e0a280050b7a000400d8027018e141c0e28028804f001400d8145004e499403280011c3a00a2013c005003605142de8001004e141c0144027836a0714015401b8a0e3c7c3368145000200ec0138001000a05142de8f1f028249b4032801b1082218c01e93e700e500f62de89a50035009e0a0821500020ee47bc8005028249b442487b1042a16f40328027007e006c0aa86b11e22057c02f81b31b82366c06e825a803702b400d8202807719b478f8141067500e694f81448053007c07b40198b2200040b685a1073a113c00987c521aa00642af80fb00c5006e100890f000d0066000816d073a4b94751801381360c52005d3bb030d000600581e300d6386c00c80010026016407b811101d1004e0f18e1b000200640098111039a03a2009c06b1c36000408e89fb01b1000600c80010a9214cc03581e30016386c0a48013029e022400d80b901e200cc183401b8112044404782490f7a03fc3e4839701a20252009c46f003201ac0f18e1b0016019407b811102da0e7404a81732256002c0f1806b1c36006407b8111020a0e8c07f839d029207d40ff80050532016c009867305ca293200cc16d0016386c035806703c60154089810f022a00042a48533029200f400c80c500b2053c16f81fb0036021406880cd0f961f3403787af0f7e20640d58297051e05dc0ed808d03ae01a43b4401b9c36161c1cb95db0256038200cc05500c601ac0338149007a11bc01980452186051440b881b0ff2202c3e7803b27f211cc20880350896173c00c839703b203fc9af814e803338bcade400183c6002c0358e1b029200f4032810d003222fc02a8067022600a41b780ff00361cdc2c381c7018a00cc1ce80850362001404b80390002053c0ad817d028a079401a4001838e161c1df8283012e004c0fa820f261a44ac00087cb02ea3e1c4058da308f100e6035806700aa031401980850362001439b806505ae0b7ca6b801303ea4c343e587c510161f6423c85950f55004e04b87372c06004c030401b873a04340f1800b00d6386c0328149007a006445f802906de006c14c807701c1006e00c800b1c3616e4035806703c604340328149007a22fc014836f01fe0bd40a7815b05be02cc0be81fb26be051403680350f96050c02784ef0ff2101409e8675026a085400d40299c3605bc01c83c129d2426c8f3873726890066032810d003205ac0b79163066e020408081bd2a7653a200cc02903c6002c0358e1b021a0dbc07f80190ce6029405a80a305324b54353846b038e4ee4a95839d21824ee40c8823b2416014c92680bd1bfa4ba414040a383c6002c0358e1b0292053c16f813f049202e406c8033118e013c1ce880f006a02fc3e180a3291102d6aed8028814b386c00c867306de00a42fd85f9023207d42e3800b03c601ac70d80ff0292029405a811101ee036403c929b0066213c74240b58016078c03580ff007a019405c930d0f961ebc3ab81ab0d9a087c35680971a420e7443f814b0c8102960f1800b0292019416f80b5029d006600581e300d6386c1b780ff005201940528019016b0a6407b81c702224c343e287d9073a201c04a401986de029400c800b03c601ac70d80ff0052052401e814f21ee576c09f929b23463a641248ea109be02e2052c00b03c601ac70d836f01fe00a40a481f51ada00d402d814f016a07ecaed80a380d604ec01988c7100a05b486a93bb073a05cc05f405b9ada00d40f1800b00b20a6407b954f038e04442e380e902420512014c1e3001601ac70d8149007a019408680050cea00e41b78029028207fc07b4039807205ba014c06b03c6002c70d8149000a19d401e806501fe006410a805901ee04f417a88f68033078c005806b1c36052401e810d1ef2065c0ce8f4d1cd6458c0b481bd020249dca9d8d93005208ba00bc3050bd602e485380f08017070c2c480e5021a47f405281a703c61624073801f01be123c0518019002e54bc934800b02ca447cac284bb211612a4938805b0d5606bc301929f0ce5039608685b501c9074e25681d0835f06bc0ef405b80d6007c3ff805b03a6340c0a092c703cd02d605c81fb0169079e09e8fc483bf1aac01a85ed0fb631fc0ef92ae81cb47f4073858912ca12ec24780de80170f0403a80e5054e002a0f1c10d2a42453a0d7c1dd1a06171c0a240f78406066c0b6805901b2067c05f806702e603dc39b85850172025c0f18b01074607940a283a30176067c05f95170fba1f540d741e59a424ba40bfc17f2b81078e0cf80bf277620c43f183a32a2e02ea07bc19f017e05cc06c807705322c0400280f716de03c426186e913f103de06c80b901ee13044fc403b888600ea0efc433007501be037803a83bb194c01d41d787c200ea0eac657007507462aa8468831f15540c741c98aaa1f5a0c8c555032100a62cb8028830f061c01441c78afa00a2059c0650165033603280cc838b019470f41c180ca494a0ddc54f05c506e603288d6836f01944ef41b180ca4d220d7c065267506ae032825e834b01949c240d180ca5132022c04501a104fe141813e808f1cdc02341a38e2221520cfc203073a066e3a480c081f705cc07d4199840244cc3e287d912cd) (q (ReplayFast.packedGroup 6 0x5b4004880702b500be000816d06fe141c38886b71a42173c1d1825504ca05fc34e400f80120dfc283816d001e006c38886b709de4a7c1d180f10b2202ec0f284c3167a1cdc0b88173007e019a007c00102da141c06c807300120dfc3ff806700f205cc0d0879d1016003a00cc5070336002417b837f003200c43a4804b0156008c3218127034a1f2c3ab86cc80471a7c2e4816d1ada456c05892dc8033141c01b400f918e11d41ef86e90896113c00280352336042416788e28013002400c800f073a00c2007c02f0a0e008c056820303f6003c06189950f7a1f249af8182801f0e740b6850705d2008c017800f008a00d422780391a4207440234039875a0514283820306fa042c04840238a0e1d24011839d0181008e3a48023073a02aa011c02f03f6008a017c39d024d008e011814500720e740b6800f0a0e0ba403486b7006a00bc2278047808e4042034c00f0a0e4064023c3ad06f900e66908711001e01a428386ad073a0eb4174803706fa171c7d890f721f2397a011c74904d60e741d680b680330024054809f0a0e02fc0fd809d05be05ec129816d00020c6c3e587bf011e0a5c04280870b120e9c009c1a92bee0722004c06d0012094c283806d001202fc054803502da007c000844f02f60e8c00c80131ece1f2c04a880b004500261ce8035008e00241d68b6f0a0e067c018803d02da278c261844f0d4e00142df806f0e9202dc17a8707282a473403586ad0b2200e2037c09101d61c1c9914009808e2dbc283819f001200d408683ad006205b44f1844f0d4e00142df803d098601c43a4806f012101c60b684c313c61a9c00285bf021a141c0cf8009016e01be17a87070d0609942c2854f297a159437795e6808f05b40048035008e1a9c0028031089e16fc03786ad0cfa063442d83ef032501be2df80970a0e21fc3a18071023e16444158d13107a20540c68f5b00fa1392023c009075a141c0cf803500ea01bc227818d008e01dc3e6885b00fe1ab4038882b102a00ca03fc44f0a0e067c33e86d7001e0c5203bc507033e00241d68075008e01bc0c68819006700cca5040478a0e0524023814c80e3025c43f8743023e4efa037c0c7008e038a036c5070d4601b40cf839d00bf0c7c02f807480db05b4351850704a6278c04b83a303ca009a034c069073a2dbc0108005139e576c0304069875a0e745b78749016e273c023c587008d00569088b36801705b4237810d0b12005401a800b089e223444b8233034e021c25e83df02e211dc90c8560802b01142378147021a16240d681a7249e0054a8f81c880170434063802b0b1200d42278069001606b44168087101600cc23b4069818e00d4015810d013a141c10182f7291605c486d93ba8017011401a800b034d016e02d816d074621fc00080fd0122130c3838069028a53b401a87ff018605cc04481890f320682034c0010a0e013c01a81590591016e23782f7074600040b6850706fe001400d82010e22348418c87cb0f8a214c3ec91af070600d4132817f19c9012e0b686ad10fe016c000804b028a4a7c0278591006a113c03282f704aa0c5413387c520ce01fa02dc16d08de1ab41bf805b006a113c3578145253e08740e982e9024e1d247fa82670155016e237816d0d5a0dfc471869f11fe068c0a2874908de1ab41bf86af006a238ca70804b00b61c543a1856b01d9016e055826b016d012e35686af006a538413288e3089621fc0b683a30ffe056c2378173242e1f7c3f0880b105e11d42b084c302a101163ff8044808f141c02581c7065a141c04b85890e6e0bd402d8005008e01a401a80d5024a010c22784c100d605142e38d2103fa074450d837d1dc501ae2e28e071d5d016e01881c7031a1304283858907de1d2402d8125006a07549fd40698e9201862838589018e030c0158935040605240e3930b0982094c1d6809100660e2a02fc05b008e00142c48749005604a40c5405b8a0e011c002858901aa161409281b50085011e2c2804700a6016c39b85070b92162404b81fd0116049406a80ef00be5724ad280aa80bf17242838071243650c40f0805f016d016e02980470b92141c39b805b04a61d24038921b286202440f0805f820e051202dc0530e6e141c2e485890b0a025c0fe95c90e92031c061812d2b4a02b2029c5070095011e28380470097060406040478a0e286c0e385850b12011c02587490115012e0e3858501ea0632023c0c301ea00aa01fc755007d01162838009073a00da01fc589249e06a201ec161009900b600486a10095004687b8010804b1d240554023806611ca004c3ad00ba002439f83b1075e1f942c485a51e5223e406980931eaa06a41c781390b421cfc0ae94e70cea04d2004cf67012e1d0c356858911f216e43f2806501be05b400280090b7e273c08f811b027a101425495bf008e00940b8838f02c624dc0ae902d205e3c8c28480d68013141c3f28283032a00d43519431005a0eb413980991e3e0614336800f073a033c0048fff1d220af40ed8771004637da017c4af03a1002e0b8800a804f051433981dd0036576c353801f000205b44f18097005e00f41ce8743074e063c01384af1e56570201ec0af003500ee283802902da007c06280e902ce0e740e580a8805f006c14c85b300361a9c00f850713c6025c0fe85c90b7605b4014949d2bb6) (ReplayFast.packedGroup 5 0x3e0c68053000e094c187874900ba280405b80ab0266003c50d80070d4a02dc500804d0e0e05b4260805d0156026c00983df002e07d489987c529aa16ec2ff9355028a009c09381b90069005e30281090b76171c01a877f11920512009c4e110361f3c068400f861e0014032820103aa010400b400b89a6001e007800716de002c03089ce8017003c00385a1018e05b428382030012000400980a1015a030c403921d0d69001e00780c702da0024283820305ee03f4261801f015a001c0618019011205cc76b805b0002068401a86b70f32062400d4007801e031c005800f01fa007c056816d0a0e080c0638009000e008c02d87ff01421ab401a859104ce055a011c00f01fa007c05680090a0e080c17b8935226e1f143ec80230053520c01a4023800e003c07e801f00120dfc011802700120dfc00f86730045009e34f80cb0345001e00780fd003e02b40b684c30012141c10182f7018e00140328131000e01ec3e780350db605140178036803f003c0b684c30012141c10182f7018e004c49a8019028e1f9401a8005089e16fc00f91370f961f1442990d50ea639c497286fb2785007e00780130032002c0634019801e141c49a816d0986002410182f7018605cc98581490a9e16142dc859121b9004e007816d0a0e080c0048001003e056498580c2801f141c0078035002600c401480190d4e05b400f89e3004e025c69085c703a207f4019803b003e00040b68009007e0e8c01c403f80aa0194985403982da113c00f800100120dfc01c81731d6a06fc0c74039803e00040b6806300ae0194028912480671a9c4f1801f000205b40048507010644dc8aa87cd02e62064062803300a900660048507002600c4014800f006a006400240318026003c004803500620014283874900320302018c0310fca05b42838009006a286c07b87492b22022c0e5930b008604345b78585039e153c01e83df04b1006632c81c08027003c0098025006a00240db85070335004e0328019001e0024283803502da000401c8267007e0364009806700f21ad43ce87bf10a60a4c364907e802700d4004826702da0dfc2c483a705be011442e87c30526021c009404582da00d4283803f01b2113c004826706fe1cec0a28d21043a07447fe83bf1fe900fe00482670002095201cc00102da0024283807301b6012c89b844f0f961f14985885321aa535c33e85890daa15840b8803e80330024283800f006a0014355806502da000406f83dd00e64c2ca6b400f80ca003c0a3850701ee003c00c86a300bd006600780090a0e00a40178026801f00640078009000244dc3e2802f028a006c1d187ff0fb2))) (q (ReplayFast.packedGroup 3 0x7ec18d87cd10320024007812d005605b400590df00a203f2007c7490012141c02180c1024a05b400584c1007a003c009813321bd004e0b684c10a0e0304003881b10321f3c43580b7025e0c6c02c8016801f1b5c02884e310361f3c10d83148013001c0098253001e002409780df0d421aa4352803500a600140cc8024802f07ec055400f800e004c04e805d001d004e01680de801f02b40538203000e040c004812f05ee003c89987c50fb2256c014400f814e080c0fd80ac8013003c1bf80df005a0022007c053000e003c0158013000a017404880eb015a0084967816d007a1f342608051008224ca009cd61000d) (q (ReplayFast.packedGroup 2 0x252408b84eb00910006000800d006a002c00380090b1603cc0a080051a06249c42487cf043a085433a8faf026e03240a9400d800e00242c580f3001e2dbc006804f0ce9003e00d80090c2e001a005d2650013002c00481cd000d0026004800b80b2001a004c00f0012029c10140098012003c09680ad00ca) (ReplayFast.packedGroup 1 0x18007000200240dd80010012252400e4001800e016428380370012002c0078007001a00141ce8000800b162c07987111ac2005459b82430022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38136 : (runProg 6 (evenMask 217) (s38136,get4 s38136 0) p38136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h95 h100 h104 h112 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7660,(R u1 Z4 1)⟩,⟨Z882,(R Z4710 u120 120),Z882,Z882⟩,⟨Z1757,(R Z5622 u120 120),Z1757,Z1757⟩,⟨Z2608,Z6861,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,Z5206,Z1075,Z1075⟩,⟨(R u104 Z1954 104),Z5762,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6980,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5348,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z7181,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z629,(R Z4478 u100 100),Z629,Z629⟩,⟨Z1464,Z5504,Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z6760,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R Z7416 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,Z7709,(R u65 Z27 65)⟩,⟨(R u20 Z922 20),(R Z4949 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1791,(R Z5657 u100 100),Z1791,Z1791⟩,⟨Z2645,Z6888,Z2645,Z2645⟩⟩,⟨⟨Z295,Z4063,Z295,Z295⟩,⟨Z1109,Z5245,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5809,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2806 126),Z7032,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,⟨(R u64 Z3090 64),Z7246,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4524,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1585 95),(R Z5530 u100 100),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z6782 u80 80),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,Z7764,(R u1 Z43 1)⟩,⟨(R u20 Z976 20),(R Z4988 u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,(R Z5678 u100 100),Z1838,Z1838⟩,⟨Z2665,Z6921,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),Z4113,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5864,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2868 127),(R Z7070 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4379,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,Z5429,Z1375,Z1375⟩,⟨(R (R Z2267 u12 12) u48 48),Z6702,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7305 u80 80),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4575,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5574 u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6804,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3533,Z7539,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,Z7830,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z994 20),Z5021,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1911,(R Z5714 u120 120),Z1911,Z1911⟩,⟨Z2683,(R Z6944 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z342 7),Z4224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1200 20),Z5318,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6022,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z7126,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4436,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u20 Z1405 20),(R Z5452 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7341,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4635,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,Z5599,Z1714,Z1714⟩,⟨Z2576,Z6827,Z2576,Z2576⟩,⟨Z3595,Z7595,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z7671,(R u1 Z14 1)⟩,⟨Z899,Z4716,Z899,Z899⟩,⟨(R Z1761 u100 100),Z5628,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z6867,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1082,(R Z5219 u120 120),Z1082,Z1082⟩,⟨(R u104 Z1962 104),(R Z5776 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2749,Z6988,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z431 65),Z4283,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5353 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6266,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7200 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z644,(R Z4498 u100 100),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),Z5512,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6766,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3424,(R Z7437 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7721,(R u65 Z31 65)⟩,⟨Z958,Z4956,Z958,Z958⟩,⟨(R Z1815 u100 100),(R Z5661 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2649,Z6893,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),Z4072,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R Z5250 u100 100),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5825 u120 120),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2818 126),Z7055,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4331,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1339 u94 94),Z5388,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,Z6502,Z2237,Z2237⟩,⟨(R Z3118 u128 128),Z7268,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4535,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u95 Z1590 95),Z5540,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u127 Z2439 127),(R Z6787 u80 80),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3472,Z7502,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,Z7800,(R u65 Z63 65)⟩,⟨(R u20 Z980 20),(R Z4993 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1844 u40 40),(R (R Z5684 u100 100) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2669,Z6926,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z328 71),Z4191,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5300 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5958,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2887 64),(R Z7075 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4408,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u95 Z1379 95),Z5434,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6716 u80 80),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7313,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4583,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1669 1),Z5582,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2538 121),Z6810,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,Z7550,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5034,Z1046,Z1046⟩,⟨Z1921,(R Z5729 u120 120),Z1921,Z1921⟩,⟨Z2694,Z6955,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),Z4239,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5324 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2164,Z6054,Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z7149,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4454,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1421,(R Z5470 u120 120),Z1421,Z1421⟩,⟨Z2330,Z6737,Z2330,Z2330⟩,⟨Z3372,Z7360,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),Z4643,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5606,Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6833,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,Z7609,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7691,(R u65 Z19 65)⟩,⟨Z910,Z4921,Z910,Z910⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨Z2626,Z6878,Z2626,Z2626⟩⟩,⟨⟨Z285,Z3899,Z285,Z285⟩,⟨(R Z1099 u54 54),Z5233,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,(R Z5783 u120 120),Z1968,Z1968⟩,⟨Z2761,Z6999,Z2761,Z2761⟩⟩,⟨⟨Z459,Z4299,Z459,Z459⟩,⟨Z1302,(R (R Z5360 u100 100) u120 120),Z1302,Z1302⟩,⟨Z2217,(R Z6342 u80 80),Z2217,Z2217⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7213,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z650,(R (R Z4503 u100 100) u120 120),Z650,Z650⟩,⟨(R u95 Z1487 95),(R Z5521 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2401,Z6771,Z2401,Z2401⟩,⟨Z3441,(R Z7464 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7746,Z35⟩,⟨(R Z967 u84 84),Z4970,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1821,(R Z5667 u100 100),Z1821,Z1821⟩,⟨Z2657,Z6898,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),Z4086,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z5256 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5832 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2831,Z7060,Z2831,Z2831⟩⟩,⟨⟨Z483,Z4351,Z483,Z483⟩,⟨(R Z1363 u31 31),Z5406,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,⟨(R Z3123 u128 128),Z7288,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4544 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5549,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u112 Z2481 112),Z6793,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,Z7512,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,Z7807,(R u65 Z67 65)⟩,⟨(R u20 Z984 20),(R (R Z4999 u100 100) u120 120),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1893,(R (R Z5695 u100 100) u120 120),Z1893,Z1893⟩,⟨(R u20 Z2675 20),(R Z6932 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5307 u120 120),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),Z7084,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z545,Z4416,Z545,Z545⟩,⟨Z1391,Z5439,Z1391,Z1391⟩,⟨(R u76 Z2284 76),Z6720,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,Z7321,Z3321,Z3321⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4607,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u65 Z1694 65),(R Z5589 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6816,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7581,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3839,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1056,Z5049,Z1056,Z1056⟩,⟨Z1931,(R Z5744 u120 120),Z1931,Z1931⟩,⟨(R (R Z2716 u84 84) u100 100),Z6963,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5338,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u125 125),Z7160,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R Z4460 u120 120),Z599,Z599⟩,⟨Z1427,Z5479,Z1427,Z1427⟩,⟨Z2339,Z6746,Z2339,Z2339⟩,⟨Z3378,Z7386,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),(R Z4684 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1732,Z5612,Z1732,Z1732⟩,⟨Z2590,Z6841,Z2590,Z2590⟩,⟨Z3647,Z7630,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7696,(R u65 Z23 65)⟩,⟨(R Z914 u84 84),Z4932,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1787,Z5648,Z1787,Z1787⟩,⟨Z2635,Z6884,Z2635,Z2635⟩⟩,⟨⟨Z290,Z3966,Z290,Z290⟩,⟨Z1103,Z5239,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2769 u125 125),Z7014,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4304 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5371,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2226,Z6374,Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z7225,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4508 u100 100),Z654,Z654⟩,⟨(R u95 Z1581 95),(R Z5526 u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u112 Z2429 112),Z6776,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7489,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7751,(R u1 Z39 1)⟩,⟨(R u20 Z972 20),Z4980,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1828,(R Z5674 u100 100),Z1828,Z1828⟩,⟨Z2661,Z6909,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5855,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z2863,Z7065,Z2863,Z2863⟩⟩,⟨⟨Z491,Z4362,Z491,Z491⟩,⟨Z1369,Z5413,Z1369,Z1369⟩,⟨Z2250,Z6638,Z2250,Z2250⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7297 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4559,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5556 u120 120),Z1606,Z1606⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6798,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3527,Z7518,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,Z7817,(R u65 Z71 65)⟩,⟨(R u20 Z988 20),Z5010,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1902,(R Z5700 u100 100),Z1902,Z1902⟩,⟨(R u20 Z2679 20),(R Z6936 u80 80),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4211,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1183 20),Z5314,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7097,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4428,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1398,(R Z5444 u100 100),Z1398,Z1398⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3337,Z7332,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z821 1),Z4616,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1701 65),(R Z5594 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6821,Z2556,Z2556⟩,⟨Z3589,Z7590,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5193,Z1070,Z1070⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5750 u120 120),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2735,Z6969,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4260,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5343,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7170,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,(R Z4470 u100 100),Z621,Z621⟩,⟨(R u76 Z1436 76),Z5497,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2346 u125 125),Z6753,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7409 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z871,(R Z4699 u120 120),Z871,Z871⟩,⟨Z1744,Z5617,Z1744,Z1744⟩,⟨Z2599,Z6856,Z2599,Z2599⟩,⟨Z3656,Z7641,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,Z7663,(R u1 Z7 1)⟩,⟨Z883,(R Z4711 u120 120),Z883,Z883⟩,⟨Z1758,Z5623,Z1758,Z1758⟩,⟨Z2610,Z6863,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5210 u100 100),Z1076,Z1076⟩,⟨Z1955,Z5763,Z1955,Z1955⟩,⟨(R (R Z2744 u54 54) u61 61),Z6982,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4267 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5349 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z7184,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,(R Z4490 u100 100),Z631,Z631⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5506 u120 120),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2384 126),Z6762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7421 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z7710,(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z4950,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1805,(R Z5658 u100 100),Z1805,Z1805⟩,⟨Z2646,Z6889,Z2646,Z2646⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨Z1114,(R Z5247 u100 100),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5811 u120 120),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2807 126),Z7045,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z476,Z4319,Z476,Z476⟩,⟨Z1328,Z5382,Z1328,Z1328⟩,⟨Z2234,Z6422,Z2234,Z2234⟩,⟨Z3091,Z7249,Z3091,Z3091⟩⟩,⟨⟨Z683,Z4530,Z683,Z683⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5532,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u112 Z2434 112),(R Z6783 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,Z7766,(R u1 Z44 1)⟩,⟨(R u20 Z977 20),Z4989,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1839 u40 40),(R Z5681 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2666,Z6922,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z325 71),Z4114,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5289 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5866 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2869 127),(R Z7071 u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z519,Z4383,Z519,Z519⟩,⟨Z1376,(R Z5431 u100 100),Z1376,Z1376⟩,⟨(R u112 Z2269 112),Z6710,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7307,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4578 u120 120),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z6806,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3534,Z7542,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,Z7832,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z996 20),(R Z5026 u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1914,Z5715,Z1914,Z1914⟩,⟨(R u20 Z2684 20),Z6946,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z361 71),Z4231,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z5319,Z1210,Z1210⟩,⟨(R (R Z2159 u46 46) u58 58),Z6030,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z7131,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4439,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1407,(R Z5461 u120 120),Z1407,Z1407⟩,⟨(R Z2321 u61 61),(R Z6733 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7343,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z5602,Z1715,Z1715⟩,⟨(R (R Z2581 u54 54) u58 58),Z6829,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3596,Z7596,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7676,(R u1 Z15 1)⟩,⟨Z907,(R Z4722 u120 120),Z907,Z907⟩,⟨(R Z1762 u100 100),(R Z5629 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2619,Z6868,Z2619,Z2619⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨(R u104 Z1963 104),Z5777,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2755,Z6989,Z2755,Z2755⟩⟩,⟨⟨Z436,Z4284,Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5354 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6286,Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z7202,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,(R Z4499 u100 100),Z646,Z646⟩,⟨(R (R Z1473 u31 31) u61 61),Z5515,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2391 126),Z6767,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R Z7442 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7728,(R u65 Z32 65)⟩,⟨Z961,Z4957,Z961,Z961⟩,⟨(R Z1816 u100 100),(R Z5663 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2651,Z6894,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),(R Z4076 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R Z5253 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z5826,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2821 u120 120),Z7056,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u76 Z480 76),Z4339,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1340 u94 94),(R Z5394 u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,Z6526,Z2238,Z2238⟩,⟨(R Z3119 u128 128),Z7269,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4539,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u95 Z1591 95),Z5542,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u127 Z2441 127),(R Z6789 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3503,Z7504,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,Z7801,(R u65 Z64 65)⟩,⟨(R u20 Z981 20),(R Z4994 u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1871,(R Z5685 u100 100),Z1871,Z1871⟩,⟨(R u20 Z2670 20),Z6928,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z329 71),Z4192,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2896 64),(R Z7078 u80 80),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4411 u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u95 Z1384 95),Z5435,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u76 Z2278 76),Z6717,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3317,Z7316,Z3317,Z3317⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4584,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1672 1),(R Z5584 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z7567,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5044 u120 120),Z1047,Z1047⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨(R (R Z2713 u100 100) u120 120),Z6957,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4242 u120 120),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5325,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2166,Z6070,Z2166,Z2166⟩,⟨(R u121 Z2961 121),Z7150,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4456,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u76 Z1423 76),Z5471,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2332,Z6740,Z2332,Z2332⟩,⟨Z3373,Z7374,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5608,Z1726,Z1726⟩,⟨(R (R Z2586 u54 54) u58 58),Z6835,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,Z7610,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7693,(R u65 Z20 65)⟩,⟨(R Z911 u84 84),Z4922,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1770,(R Z5644 u120 120),Z1770,Z1770⟩,⟨Z2630,Z6879,Z2630,Z2630⟩⟩,⟨⟨Z287,Z3931,Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5235 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1975,Z5784,Z1975,Z1975⟩,⟨Z2764,Z7009,Z2764,Z2764⟩⟩,⟨⟨Z460,(R Z4301 u120 120),Z460,Z460⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5361 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2220,Z6354,Z2220,Z2220⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7216,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z651,(R (R Z4504 u100 100) u120 120),Z651,Z651⟩,⟨Z1490,(R Z5522 u100 100),Z1490,Z1490⟩,⟨(R Z2423 u48 48),Z6772,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3443,(R Z7465 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,Z7747,(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z4976 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1822,(R (R Z5669 u100 100) u120 120),Z1822,Z1822⟩,⟨Z2658,Z6899,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z4091,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z5265 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),Z5833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2832,Z7061,Z2832,Z2832⟩⟩,⟨⟨Z484,Z4356,Z484,Z484⟩,⟨(R Z1364 u31 31),(R Z5409 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨(R u126 Z3204 126),(R Z7293 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4547,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5551,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6794,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3517,Z7514,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z7812,(R u65 Z68 65)⟩,⟨(R u20 Z985 20),(R Z5000 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1894,(R Z5696 u100 100),Z1894,Z1894⟩,⟨(R u20 Z2676 20),(R Z6933 u80 80),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z333 71),Z4204,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z5308,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),Z7092,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4422 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1394,(R Z5440 u120 120),Z1394,Z1394⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6721,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3323,Z7322,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R Z4610 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5590 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z7584,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3840,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1058,(R Z5051 u120 120),Z1058,Z1058⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5745,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6964,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5340 u100 100),Z1235,Z1235⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7161,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z4462,Z609,Z609⟩,⟨(R u76 Z1430 76),(R Z5485 u120 120),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u125 125),Z6748,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,Z7393,Z3380,Z3380⟩⟩,⟨⟨Z859,Z4687,Z859,Z859⟩,⟨Z1734,Z5613,Z1734,Z1734⟩,⟨Z2592,Z6844,Z2592,Z2592⟩,⟨Z3649,Z7633,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7705,(R u65 Z24 65)⟩,⟨Z915,(R Z4934 u120 120),Z915,Z915⟩,⟨Z1788,(R Z5650 u120 120),Z1788,Z1788⟩,⟨Z2640,Z6885,Z2640,Z2640⟩⟩,⟨⟨Z291,Z4055,Z291,Z291⟩,⟨Z1105,Z5241,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5804 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2770 u125 125),Z7018,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),Z4306,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5373,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2228,Z6386,Z2228,Z2228⟩,⟨(R u121 Z3060 121),Z7238,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4514,Z657,Z657⟩,⟨(R u95 Z1582 95),(R Z5527 u100 100),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6777,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,Z7752,(R u1 Z40 1)⟩,⟨(R u20 Z973 20),Z4982,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1832,(R Z5675 u100 100),Z1832,Z1832⟩,⟨Z2662,Z6918,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z320 71),Z4108,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5277,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z5857 u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨Z2864,Z7066,Z2864,Z2864⟩⟩,⟨⟨Z493,Z4364,Z493,Z493⟩,⟨Z1370,(R Z5415 u120 120),Z1370,Z1370⟩,⟨Z2256,Z6646,Z2256,Z2256⟩,⟨(R u127 Z3254 127),(R Z7299 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4566,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1623,Z5557,Z1623,Z1623⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3528,Z7520,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3808,Z7821,Z88⟩,⟨(R u20 Z989 20),Z5015,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1903,(R (R Z5702 u100 100) u120 120),Z1903,Z1903⟩,⟨Z2680,(R Z6938 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),Z4215,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1187 20),(R Z5315 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2131,Z6006,Z2131,Z2131⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7100,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z581 76),Z4430,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u20 Z1399 20),(R Z5445 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6727,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7333,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),Z4627,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R Z5595 u100 100) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6822,Z2560,Z2560⟩,⟨Z3591,Z7591,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z5195,Z1072,Z1072⟩,⟨(R u104 Z1951 104),Z5755,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2738,Z6972,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),Z4262,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5344,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨Z3018,Z7175,Z3018,Z3018⟩⟩,⟨⟨Z625,(R Z4471 u100 100),Z625,Z625⟩,⟨(R u76 Z1439 76),(R Z5500 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2347 u125 125),Z6754,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7412 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z875 20),(R Z4700 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1746,Z5619,Z1746,Z1746⟩,⟨Z2602,Z6857,Z2602,Z2602⟩,⟨Z3661,Z7645,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7665,(R u1 Z12 1)⟩,⟨Z895,(R Z4712 u120 120),Z895,Z895⟩,⟨(R Z1759 u100 100),Z5626,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2611,Z6865,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5214,Z1077,Z1077⟩,⟨Z1957,(R Z5765 u120 120),Z1957,Z1957⟩,⟨(R Z2745 u61 61),Z6984,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4271,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5350,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6226,Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z7186,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R Z4491 u100 100),Z632,Z632⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5509 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6764 u80 80),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3415,(R Z7434 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7714,(R u65 Z29 65)⟩,⟨Z928,Z4952,Z928,Z928⟩,⟨(R Z1813 u100 100),(R Z5659 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6890,Z2647,Z2647⟩⟩,⟨⟨Z297,Z4068,Z297,Z297⟩,⟨Z1115,(R Z5248 u100 100),Z1115,Z1115⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5812,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2815 126),Z7050,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4322 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1336 u94 94),Z5385,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,⟨(R Z3095 u58 58),Z7250,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4531,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5533,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z6785 u80 80),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3470,Z7499,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z7768,(R u1 Z45 1)⟩,⟨(R u20 Z978 20),(R Z4991 u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1841 u40 40),(R Z5682 u100 100),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2667,Z6924,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z326 71),Z4115,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5290,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z5869 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2874 u120 120),(R Z7072 u80 80),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z522 76),Z4384,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1377,Z5432,Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z6713,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7308,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4579 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6807,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7544,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨Z1919,(R Z5722 u120 120),Z1919,Z1919⟩,⟨(R u20 Z2685 20),Z6948,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z363 71),Z4232,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5321,Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z6038,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7135,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4440,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u20 Z1409 20),Z5462,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2323,Z6734,Z2323,Z2323⟩,⟨Z3355,Z7346,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z4639 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,Z5603,Z1717,Z1717⟩,⟨(R (R Z2582 u54 54) u58 58),Z6831,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,Z7605,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7689,(R u1 Z16 1)⟩,⟨Z908,(R Z4723 u120 120),Z908,Z908⟩,⟨Z1763,Z5630,Z1763,Z1763⟩,⟨Z2620,Z6870,Z2620,Z2620⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨(R Z1097 u30 30),Z5226,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z1965 104),(R Z5780 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2757,Z6990,Z2757,Z2757⟩⟩,⟨⟨Z440,Z4291,Z440,Z440⟩,⟨Z1282,(R Z5355 u100 100),Z1282,Z1282⟩,⟨Z2213,(R Z6294 u80 80),Z2213,Z2213⟩,⟨(R u121 Z3047 121),Z7204,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z647,(R (R Z4501 u100 100) u120 120),Z647,Z647⟩,⟨(R u95 Z1484 95),(R Z5518 u120 120),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2393 126),Z6768,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R Z7446 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z7741,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z4963 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,(R Z5664 u100 100),Z1817,Z1817⟩,⟨Z2652,Z6895,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z4080,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z5254 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5829 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7057,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),Z4340,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,Z5395,Z1341,Z1341⟩,⟨Z2239,Z6542,Z2239,Z2239⟩,⟨(R Z3120 u128 128),Z7270,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4540,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5543,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2443 127),(R Z6790 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3509,Z7508,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,Z7804,(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R Z4997 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1873,(R Z5693 u100 100),Z1873,Z1873⟩,⟨Z2672,Z6930,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z330 71),Z4196,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5304 u120 120),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2117 121),(R Z5970 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2901 u40 40) u54 54),(R Z7079 u80 80),(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4412 u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u95 Z1385 95),Z5437,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 Z2280 112),Z6718,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,Z7318,Z3318,Z3318⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4599,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u65 Z1689 65),(R Z5587 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z7568,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1053,Z5045,Z1053,Z1053⟩,⟨Z1923,(R Z5740 u120 120),Z1923,Z1923⟩,⟨(R (R Z2714 u84 84) u120 120),Z6960,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4243 u120 120),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1232 u120 120),Z5327,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7155,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4458 u120 120),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1424,Z5476,Z1424,Z1424⟩,⟨Z2334,Z6741,Z2334,Z2334⟩,⟨Z3375,Z7375,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),Z4679,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1728,Z5609,Z1728,Z1728⟩,⟨Z2587,Z6837,Z2587,Z2587⟩,⟨Z3644,Z7614,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7694,(R u65 Z21 65)⟩,⟨(R Z912 u84 84),Z4924,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1773,Z5645,Z1773,Z1773⟩,⟨Z2632,Z6881,Z2632,Z2632⟩⟩,⟨⟨Z288,Z3935,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5237,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z5786 u120 120),Z1977,Z1977⟩,⟨(R Z2766 u125 125),Z7012,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4302 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5368,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7217,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z652,(R Z4506 u100 100),Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5523 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6773,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3445,(R Z7466 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,Z7748,(R u1 Z37 1)⟩,⟨Z969,Z4977,Z969,Z969⟩,⟨Z1826,(R Z5670 u100 100),Z1826,Z1826⟩,⟨Z2659,Z6900,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),Z4092,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5835 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2851 u63 63),Z7062,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z485,(R Z4358 u120 120),Z485,Z485⟩,⟨Z1365,Z5410,Z1365,Z1365⟩,⟨Z2244,Z6614,Z2244,Z2244⟩,⟨(R u126 Z3205 126),(R Z7294 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4548,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5553,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6795,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3524,Z7515,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7813,(R u65 Z69 65)⟩,⟨(R u20 Z986 20),Z5006,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1899,(R Z5698 u100 100),Z1899,Z1899⟩,⟨Z2677,(R Z6934 u80 80),Z2677,Z2677⟩⟩,⟨⟨Z334,(R Z4206 u100 100),Z334,Z334⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5310 u120 120),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),Z7093,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4424 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1395,Z5441,Z1395,Z1395⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨Z3324,Z7325,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5592 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,Z7586,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3841,Z194,Z194⟩,⟨Z1062,Z5052,Z1062,Z1062⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5747 u120 120),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6965,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5341,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z6122,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7167,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,Z4463,Z615,Z615⟩,⟨(R u76 Z1432 76),Z5486,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2344 u125 125),Z6750,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R Z7398 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨Z1735,(R Z5614 u120 120),Z1735,Z1735⟩,⟨Z2596,Z6845,Z2596,Z2596⟩,⟨Z3651,Z7637,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7706,(R u65 Z25 65)⟩,⟨(R Z916 u84 84),Z4935,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1789,(R Z5653 u100 100),Z1789,Z1789⟩,⟨Z2642,(R Z6886 u80 80),Z2642,Z2642⟩⟩,⟨⟨Z293,Z4059,Z293,Z293⟩,⟨Z1106,Z5243,Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5805,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2771 u125 125),Z7020,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z469 76),Z4307,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨Z2230,Z6394,Z2230,Z2230⟩,⟨Z3071,Z7241,Z3071,Z3071⟩⟩,⟨⟨Z663,Z4515,Z663,Z663⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5528 u100 100),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u112 Z2431 112),(R Z6779 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7753,(R u1 Z41 1)⟩,⟨(R u20 Z974 20),Z4983,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1833,(R Z5676 u100 100),Z1833,Z1833⟩,⟨Z2663,Z6919,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z321 71),(R Z4111 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5279,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5858,Z2083,Z2083⟩,⟨(R u127 Z2865 127),(R Z7068 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4372,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1372 95),Z5421,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6666,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z7300 u80 80),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4567,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1626 64),Z5564,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2509 57),Z6800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7521,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,Z7827,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z990 20),(R Z5018 u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1905,(R Z5703 u100 100),Z1905,Z1905⟩,⟨(R u20 Z2681 20),(R Z6939 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4220,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),Z5316,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u121 Z2949 121),Z7104,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4431,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1401,(R Z5450 u100 100),Z1401,Z1401⟩,⟨(R (R Z2318 u46 46) u61 61),Z6728,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z825 1),Z4628,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R Z5596 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,Z6823,Z2563,Z2563⟩,⟨Z3593,Z7593,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5200,Z1073,Z1073⟩,⟨(R u104 Z1952 104),(R Z5758 u120 120),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4263,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5346,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z6154,Z2188,Z2188⟩,⟨(R u57 Z3020 57),Z7176,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z626,(R Z4474 u100 100),Z626,Z626⟩,⟨(R Z1442 u84 84),Z5501,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6756,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3390,(R Z7413 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z877 20),Z4703,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1755,Z5620,Z1755,Z1755⟩,⟨Z2605,Z6859,Z2605,Z2605⟩,⟨Z3663,Z7646,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7669,(R u1 Z13 1)⟩,⟨Z897,Z4715,Z897,Z897⟩,⟨(R Z1760 u100 100),Z5627,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2612,Z6866,Z2612,Z2612⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨(R u104 Z1961 104),Z5766,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2748,Z6985,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z430 65),Z4275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5352 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R Z6234 u80 80),Z2204,Z2204⟩,⟨(R u57 Z3034 57),(R Z7194 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z635,(R Z4496 u100 100),Z635,Z635⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5511,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6765,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3422,(R Z7436 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7716,(R u65 Z30 65)⟩,⟨Z943,Z4953,Z943,Z943⟩,⟨(R Z1814 u100 100),(R (R Z5660 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2648,Z6891,Z2648,Z2648⟩⟩,⟨⟨Z298,Z4071,Z298,Z298⟩,⟨Z1118,(R Z5249 u100 100),Z1118,Z1118⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5814 u120 120),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2816 126),Z7054,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4328,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1337 u94 94),(R Z5387 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2236,Z6442,Z2236,Z2236⟩,⟨Z3117,Z7255,Z3117,Z3117⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4532,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5539 u120 120),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z6786 u80 80),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3471,Z7501,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,Z7799,(R u65 Z62 65)⟩,⟨(R u20 Z979 20),(R Z4992 u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1842,(R Z5683 u100 100),Z1842,Z1842⟩,⟨Z2668,Z6925,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5298,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u57 Z2099 57),Z5954,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 Z2883 64),(R Z7074 u80 80),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4403,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u95 Z1378 95),Z5433,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u112 Z2274 112),Z6715,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7309,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4580 u120 120),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1666 1),(R Z5581 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,Z7548,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5033 u120 120),Z1032,Z1032⟩,⟨Z1920,Z5723,Z1920,Z1920⟩,⟨(R u20 Z2686 20),Z6953,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4236,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1229 u84 84),Z5322,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6046,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7145,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4451,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u20 Z1412 20),Z5465,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2325,Z6735,Z2325,Z2325⟩,⟨Z3359,Z7349,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R Z4640 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,(R Z5605 u120 120),Z1723,Z1723⟩,⟨(R Z2584 u58 58),Z6832,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3620,Z7608,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,Z7690,(R u1 Z18 1)⟩,⟨Z909,(R Z4724 u120 120),Z909,Z909⟩,⟨(R Z1764 u100 100),(R Z5640 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2623,Z6872,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3898,Z270,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5232 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),Z5781,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2758,Z6994,Z2758,Z2758⟩⟩,⟨⟨Z450,Z4292,Z450,Z450⟩,⟨Z1288,(R Z5358 u100 100),Z1288,Z1288⟩,⟨Z2216,(R Z6318 u80 80),Z2216,Z2216⟩,⟨(R u121 Z3048 121),Z7207,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z649,(R (R Z4502 u100 100) u120 120),Z649,Z649⟩,⟨(R u95 Z1485 95),Z5519,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2394 126),Z6769,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7451 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7745,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4964,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1820,(R Z5666 u100 100),Z1820,Z1820⟩,⟨Z2655,Z6897,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z312 7),Z4082,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1126 u94 94),(R (R Z5255 u100 100) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2826,Z7058,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z482 76),Z4348,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1349,(R Z5405 u120 120),Z1349,Z1349⟩,⟨Z2240,Z6554,Z2240,Z2240⟩,⟨Z3121,Z7275,Z3121,Z3121⟩⟩,⟨⟨Z705,(R Z4543 u120 120),Z705,Z705⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5548 u120 120),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2444 127),(R Z6791 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3512,Z7510,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,Z7806,(R u65 Z66 65)⟩,⟨(R u20 Z983 20),(R Z4998 u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1879,(R Z5694 u100 100),Z1879,Z1879⟩,⟨(R u20 Z2673 20),Z6931,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4202,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5305,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z7082,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4415,Z535,Z535⟩,⟨(R u95 Z1386 95),Z5438,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6719,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3319,Z7320,Z3319,Z3319⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4603,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1692 65),(R Z5588 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z7578,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3837,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1054,(R Z5048 u120 120),Z1054,Z1054⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6961,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z387,(R Z4244 u120 120),Z387,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5337 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2173,Z6094,Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z7156,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4459 u120 120),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u76 Z1426 76),(R Z5478 u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2336,Z6745,Z2336,Z2336⟩,⟨Z3376,Z7380,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R Z4683 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5611,Z1729,Z1729⟩,⟨Z2589,Z6840,Z2589,Z2589⟩,⟨Z3645,Z7616,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7695,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z4931,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1779,(R Z5647 u120 120),Z1779,Z1779⟩,⟨Z2634,Z6883,Z2634,Z2634⟩⟩,⟨⟨Z289,Z3955,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5238,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5793 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2767 u125 125),Z7013,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4303 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1312 u58 58),(R Z5370 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2224,Z6370,Z2224,Z2224⟩,⟨(R u121 Z3058 121),Z7220,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,(R Z4507 u100 100),Z653,Z653⟩,⟨(R u95 Z1580 95),(R Z5524 u100 100),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u112 Z2428 112),Z6775,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,(R Z7484 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,Z7750,(R u1 Z38 1)⟩,⟨(R u20 Z971 20),(R Z4979 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1827,(R Z5672 u100 100),Z1827,Z1827⟩,⟨Z2660,Z6901,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),Z4100,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5274 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z5854 u120 120),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u127 Z2862 127),Z7064,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z486,(R Z4360 u120 120),Z486,Z486⟩,⟨(R Z1367 u31 31),(R Z5412 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2245,Z6622,Z2245,Z2245⟩,⟨(R u126 Z3207 126),(R Z7295 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4555,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1600 95),Z5555,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6796,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3525,Z7516,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z7815,(R u65 Z70 65)⟩,⟨(R u20 Z987 20),(R Z5009 u120 120),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1900,(R (R Z5699 u100 100) u120 120),Z1900,Z1900⟩,⟨Z2678,(R Z6935 u80 80),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z335 7),(R Z4208 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5313,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z7096,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4427,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u20 Z1396 20),(R Z5443 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2306,Z6724,Z2306,Z2306⟩,⟨Z3335,Z7330,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z819 1),Z4615,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R Z5593 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6819,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,Z7589,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R Z5054 u120 120),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z5748,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2719,Z6968,Z2719,Z2719⟩⟩,⟨⟨Z410,Z4254,Z410,Z410⟩,⟨(R u57 Z1242 57),Z5342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,Z6126,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7168,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4464,Z620,Z620⟩,⟨Z1433,(R Z5496 u120 120),Z1433,Z1433⟩,⟨(R Z2345 u125 125),Z6751,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R Z7400 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z866 20),Z4695,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1743,Z5615,Z1743,Z1743⟩,⟨Z2598,Z6846,Z2598,Z2598⟩,⟨Z3653,Z7639,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,Z7708,(R u65 Z26 65)⟩,⟨Z917,Z4946,Z917,Z917⟩,⟨Z1790,(R Z5655 u100 100),Z1790,Z1790⟩,⟨Z2643,Z6887,Z2643,Z2643⟩⟩,⟨⟨Z294,Z4060,Z294,Z294⟩,⟨Z1108,(R Z5244 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5808 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2803 126),Z7023,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4308,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1317,(R Z5379 u120 120),Z1317,Z1317⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨(R u64 Z3088 64),Z7244,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4523,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1584 95),(R (R Z5529 u100 100) u120 120),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u112 Z2432 112),(R Z6780 u80 80),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7493,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,Z7757,(R u1 Z42 1)⟩,⟨(R u20 Z975 20),Z4985,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1834,(R (R Z5677 u100 100) u120 120),Z1834,Z1834⟩,⟨Z2664,Z6920,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),(R Z4112 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5282 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5860 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2866 127),(R Z7069 u80 80),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4376 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1373 95),(R Z5428 u120 120),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2265 u12 12) u48 48),Z6694,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7303 u80 80),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4571,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1637 95),Z5572,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2512 57),Z6802,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7529,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,Z7828,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z992 20),Z5019,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1908,(R (R Z5705 u100 100) u120 120),Z1908,Z1908⟩,⟨(R u20 Z2682 20),(R Z6942 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1195 20),Z5317,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z7105,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4434,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u20 Z1403 20),(R (R Z5451 u100 100) u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6729,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7339,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z827 1),Z4631,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨Z2570,Z6825,Z2570,Z2570⟩,⟨Z3594,Z7594,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z5205 u120 120),Z1074,Z1074⟩,⟨(R u104 Z1953 104),Z5759,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6978,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4264,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5347,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z7177,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z628,(R Z4476 u100 100),Z628,Z628⟩,⟨Z1447,(R Z5503 u120 120),Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6757,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3408,(R Z7415 u80 80),Z3408,Z3408⟩⟩,⟨⟨(R u20 Z879 20),Z4704,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1756,Z5621,Z1756,Z1756⟩,⟨Z2607,Z6860,Z2607,Z2607⟩,⟨Z3665,Z7650,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38136 ok38136)
