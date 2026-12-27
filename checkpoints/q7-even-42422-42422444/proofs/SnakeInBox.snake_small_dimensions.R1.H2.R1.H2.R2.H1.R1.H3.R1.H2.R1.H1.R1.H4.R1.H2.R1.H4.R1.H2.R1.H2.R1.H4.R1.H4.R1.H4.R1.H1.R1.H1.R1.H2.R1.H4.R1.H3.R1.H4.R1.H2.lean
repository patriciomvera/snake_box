import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s28855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807749643) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 963870381587251254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745044) (lf 9150612004428334268512) (lf 1745044) (lf 1745044)) (node (lf 3178773) (lf 855766398478565398) (lf 3178773) (lf 3178773))) (node (node (lf 1269899) (lf 1117012563415990362) (lf 1269899) (lf 1269899)) (node (lf 4362477585) (lf 126450682822714) (lf 4362477585) (lf 4362477585)) (node (lf 105785658228184424664121374) (lf 6493920521460625080328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260743) (lf 828755800930730020) (lf 3260743) (lf 3260743))) (node (node (lf 46731190509587) (lf 1026904284635545624) (lf 46731190509587) (lf 46731190509587)) (node (lf 5033746499) (lf 1026940568519524416) (lf 5033746499) (lf 5033746499)) (node (lf 1621361844068073572) (lf 6272559594774731063308) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3506547) (lf 7674737344151785357360) (lf 3506547) (lf 3506547))) (node (node (lf 119857371897994) (lf 116553870163996) (lf 119857371897994) (lf 119857371897994)) (node (lf 100344827939109294114947140) (lf 8855401042256591503444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507124760752) (lf 693635712381304852) (lf 132507124760752) (lf 132507124760752)) (lf 125353654517788))) (node (node (node (lf 1204359) (lf 136347495432203) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7822338321638029361206) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 9372026978707803340900) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 385055) (lf 1053967666459263076) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1117010363385823290) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918370892693662) (lf 7010456377123196321800) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3375445) (lf 792724799788285990) (lf 3375445) (lf 3375445))) (node (node (lf 47832447000599) (lf 9150503878454858579992) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369543813) (lf 1144039658134208576) (lf 15369543813) (lf 15369543813)) (node (lf 7315742821) (lf 6051225687487578062860) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 111063023157322) (lf 3506557) (lf 3506557))) (node (node (lf 6375612447) (lf 136347495432220) (lf 6375612447) (lf 6375612447)) (node (lf 5436465223) (lf 8855464092651374805076) (lf 5436465223) (lf 5436465223)) (node (lf 2039991) (lf 7674611227969055965204) (lf 2039991) (lf 2039991)) (lf 918834388870463542))) (node (node (node (lf 2483200005) (lf 1144026464867303500) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279309082636) (lf 8486466144289054965814) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 52232909840411) (lf 792710508083281932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 8191264180520473935898) (lf 3195179) (lf 3195179))) (node (node (lf 1695919) (lf 1144040758518464614) (lf 1695919) (lf 1695919)) (node (lf 136901614297241) (lf 1080990361923141690) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101198496) (lf 828753600028393480) (lf 15101198496) (lf 15101198496)) (node (lf 3490139) (lf 8191246172719034187814) (lf 3490139) (lf 3490139))) (node (node (lf 18143619768329) (lf 8412697165899917639704) (lf 18143619768329) (lf 18143619768329)) (node (lf 13960265924) (lf 9150539935839179931724) (lf 13960265924) (lf 13960265924)) (node (lf 61030076833839) (lf 6494001588452941152268) (lf 61030076833839) (lf 61030076833839)) (node (lf 83571943931928) (lf 8781560015069509140550) (lf 83571943931928) (lf 83571943931928))) (node (node (lf 14966841503) (lf 1080980466318344220) (lf 14966841503) (lf 14966841503)) (node (lf 14966972615) (lf 8855446079352376918102) (lf 14966972615) (lf 14966972615)) (node (lf 1711434936395595868) (lf 6125012669280108625942) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1144014369970962486))) (node (node (node (lf 581639) (lf 1008923973335646294) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 9150611981338590085174) (lf 11879702695) (lf 11879702695)) (node (lf 6241869853) (lf 96764875702320) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8781442900588476366880) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 1035911484024258584) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 963886874261880896) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3228009) (lf 7674701312056231444522) (lf 3228009) (lf 3228009))) (node (node (lf 101715631349909) (lf 8855491081263790243864) (lf 101715631349909) (lf 101715631349909)) (node (lf 129206509461699) (lf 8486529206778466173004) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 101164465717260) (lf 131407411994799) (lf 131407411994799)) (lf 1143997876691730443)) (node (node (lf 123156108132504) (lf 1117015860944044060) (lf 123156108132504) (lf 123156108132504)) (node (lf 14027432081) (lf 8412724223781565628506) (lf 14027432081) (lf 14027432081)) (node (lf 3383707) (lf 6494019608349008805910) (lf 3383707) (lf 3383707)) (lf 131950724382778)))) (node (node (node (node (lf 548871) (lf 123154631229504) (lf 548871) (lf 548871)) (node (lf 1035927981531652230) (lf 1035927976698921014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1761367) (lf 9371981940512506298464) (lf 1761367) (lf 1761367)) (node (lf 3326229) (lf 909809594007109654) (lf 3326229) (lf 3326229))) (node (node (lf 5167521805) (lf 1035951068658057312) (lf 5167521805) (lf 5167521805)) (node (lf 131953275027600) (lf 1008918473160097850) (lf 131953275027600) (lf 131953275027600)) (node (lf 123710025195727) (lf 5903633718300100444168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 792723700276658212) (lf 3195211) (lf 3195211))) (node (node (lf 83418980732527781374738436) (lf 1116976278525132824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 1117012562409111616) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 7231790286609372577804) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 8781560002974881234992) (lf 3408249) (lf 3408249))) (node (node (lf 18143888236557) (lf 131948912001052) (lf 18143888236557) (lf 18143888236557)) (node (lf 100344827939109294114897932) (lf 8412697198885266473044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958515) (lf 828750302298767380) (lf 958515) (lf 958515)) (lf 131950455947292))) (node (node (node (lf 1335435) (lf 139647305891904) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 8855355989767643299894) (lf 95668988559498) (lf 95668988559498)) (node (lf 53332287348761) (lf 9150666050922397696102) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440925) (lf 8191102050933888303130) (lf 3440925) (lf 3440925))) (node (node (lf 1187975) (lf 1117018060974129252) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 1144034160575987770) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690018337) (lf 6493974564656153624584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 909828290939273254) (lf 3490133) (lf 3490133))) (node (node (lf 84023517546408279848181766) (lf 8486457120597125791768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12027664488512300269574) (lf 1080992560946430016) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194637) (lf 7010456379322219577356) (lf 7584194637) (lf 7584194637)) (node (lf 3408255) (lf 122058139484248) (lf 3408255) (lf 3408255))) (node (node (lf 4228112407) (lf 1008918473160097820) (lf 4228112407) (lf 4228112407)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 1892567) (lf 792714904183635988) (lf 1892567) (lf 1892567)) (lf 981884783653765174))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265060569100) (lf 8412697182392592056374) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 104576584825608357357895706) (lf 720658411603361814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457325) (lf 7010501426313609642016) (lf 3457325) (lf 3457325))) (node (node (lf 2214731789) (lf 1117024658043895920) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 1144042956669141050) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 747672310840082440) (lf 7181492323) (lf 7181492323)) (node (lf 3244383) (lf 8781650069469870669862) (lf 3244383) (lf 3244383))) (node (node (lf 48930482233365) (lf 8486511163792654336024) (lf 48930482233365) (lf 48930482233365)) (node (lf 13960265864) (lf 8486466156383682871372) (lf 13960265864) (lf 13960265864)) (node (lf 110621361578709332299202606) (lf 828755799320117260) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 963853892201398296) (lf 8781587038866296668234) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 53328528777241) (lf 1026938369496236060) (lf 53328528777241) (lf 53328528777241)) (node (lf 53331750412365) (lf 8855464093750886432854) (lf 53331750412365) (lf 53331750412365)) (node (lf 1720444884832075838) (lf 828750302432985110) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 9328656442))) (node (node (node (lf 1630343) (lf 1035945568885194763) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 9371981917422762115126) (lf 12819226795) (lf 12819226795)) (node (lf 6241820749) (lf 114361558327376) (lf 6241820749) (lf 6241820749)) (node (lf 3473729) (lf 7305766425083811184672) (lf 3473729) (lf 3473729))) (node (node (lf 11879587985) (lf 819738698957897752) (lf 11879587985) (lf 11879587985)) (node (lf 139650796011678) (lf 1035944469373550656) (lf 139650796011678) (lf 139650796011678)) (node (lf 15503777959) (lf 855758701897170952) (lf 15503777959) (lf 15503777959)) (node (lf 3457387) (lf 909820589123387434) (lf 3457387) (lf 3457387))) (node (node (lf 720660063086346376) (lf 100059450884124) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8634004080183119200394) (lf 9371972922318135263308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762365821102) (lf 5903633724897170210836) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3892543499)) (node (node (lf 2617548835) (lf 1080989262411497500) (lf 2617548835) (lf 2617548835)) (node (lf 16174948497) (lf 8486529214475047567450) (lf 16174948497) (lf 16174948497)) (node (lf 3260681) (lf 792716003695263766) (lf 3260681) (lf 3260681)) (lf 139647037456442)))) (node (node (node (node (lf 286739) (lf 126452897726528) (lf 286739) (lf 286739)) (node (lf 319525) (lf 954863182198341686) (lf 319525) (lf 319525)) (node (lf 52232641372183) (lf 8634112179761805312100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 6051252716781923729434) (lf 3277079) (lf 3277079))) (node (node (lf 918813498284261508) (lf 1080987064931844192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1008922871206674490) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862815) (lf 828744803935240200) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457357) (lf 828755801064947750) (lf 3457357) (lf 3457357))) (node (node (lf 117108257235091) (lf 1008889885857677336) (lf 117108257235091) (lf 117108257235091)) (node (lf 11953940565910645915652) (lf 1053965465221333056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 109412288176133265261412394) (lf 666609716570521612) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539321) (lf 891817192172601406) (lf 3539321) (lf 3539321))) (node (node (lf 10478164982626875818004) (lf 116553870213148) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912724033677) (lf 8412724220483030745172) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 720657310145576980) (lf 679987) (lf 679987)) (lf 136348770959388))) (node (node (node (lf 1597603) (lf 1008918475777507404) (lf 1597603) (lf 1597603)) (node (lf 1053937981793255562) (lf 8043735279319965663286) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426865689) (lf 9372026982006338224234) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 8191120065332397817882) (lf 3178785) (lf 3178785))) (node (node (lf 1302667) (lf 1053968763756265483) (lf 1302667) (lf 1302667)) (node (lf 12416639143) (lf 1117015860944044090) (lf 12416639143) (lf 12416639143)) (node (lf 12986944728738600517664) (lf 8191075019440519381000) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178841) (lf 1071957877524906022) (lf 3178841) (lf 3178841))) (node (node (lf 7895918115861830975622) (lf 8043744270026546003992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821735768159698950) (lf 1144050653250650176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 6125039685380314759180) (lf 893005) (lf 893005)) (node (lf 9328361479) (lf 8191246185913173721150) (lf 9328361479) (lf 9328361479))) (node (node (lf 10805829783) (lf 1117004865827602460) (lf 10805829783) (lf 10805829783)) (node (lf 7449862223) (lf 9150666041026793046100) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7453340371076686266388) (lf 2039929) (lf 2039929)) (lf 1035927976698888203))) (node (node (node (lf 11074117765) (lf 1080980466318344199) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 9371927874227233570870) (lf 7449485359) (lf 7449485359)) (node (lf 14899962058) (lf 909815093511405600) (lf 14899962058) (lf 14899962058)) (node (lf 3408183) (lf 747685504979615776) (lf 3408183) (lf 3408183))) (node (node (lf 3288473609) (lf 1144050653250650119) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 954875276826345536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876164) (lf 828755799051681800) (lf 1876164) (lf 1876164)) (node (lf 3408225) (lf 7453277332776530870314) (lf 3408225) (lf 3408225))) (node (node (lf 10330573015638421438472) (lf 8634103130781108699160) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 58829174317131) (lf 8486484170782192386124) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090831) (lf 828759097855049740) (lf 132507192090831) (lf 132507192090831)) (node (lf 1035911484024225803) (lf 8781650092559614853200) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 87045020344130017658339344) (lf 1026940568519524380) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12396716473473078771728) (lf 8855473100950141190230) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773386943) (lf 7010501420816051503126) (lf 140203773386943) (lf 140203773386943)) (lf 119856096297018))) (node (node (node (lf 10268844169) (lf 1117010364661170262) (lf 10268844169) (lf 10268844169)) (node (lf 16040583343) (lf 9372026953419035902006) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 8781587015776552484896) (lf 3178821) (lf 3178821))) (node (node (lf 1543675923) (lf 8486322012608304431128) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 1144030862041055296) (lf 35738356162593) (lf 35738356162593)) (node (lf 843877) (lf 8191246156226359771144) (lf 843877) (lf 843877)) (node (lf 3309935) (lf 891813893100847152) (lf 3309935) (lf 3309935))) (node (node (lf 828750302635262088) (lf 981884780365135900) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1679437) (lf 8855491109851092566092) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 7674521155976508391444) (lf 7584211025) (lf 7584211025)) (lf 9328656412)) (node (node (lf 11476983971) (lf 1117019159478976540) (lf 11476983971) (lf 11476983971)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 891813891356016662) (lf 3244301) (lf 3244301)) (lf 112155286831115)))) (node (node (node (node (lf 1204357) (lf 128652189450304) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 1026920777310011446) (lf 3288637449) (lf 3288637449)) (node (lf 122609976533143) (lf 8855491123045232099428) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522841) (lf 7010483408616565243930) (lf 3522841) (lf 3522841))) (node (node (lf 253969) (lf 1117015862219309152) (lf 253969) (lf 253969)) (node (lf 12416491669) (lf 1144030862041055290) (lf 12416491669) (lf 12416491669)) (node (lf 9371954918371161194702) (lf 8191029983444245594120) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244369) (lf 828759099599880230) (lf 3244369) (lf 3244369))) (node (node (lf 14295441557) (lf 1116976278525181976) (lf 14295441557) (lf 14295441557)) (node (lf 125908377182403) (lf 1035953265466703936) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973834922) (lf 5903633720499123699724) (lf 15973834922) (lf 15973834922)) (node (lf 3391869) (lf 1071961177267748926) (lf 3391869) (lf 3391869))) (node (node (lf 1302559) (lf 125351036977180) (lf 1302559) (lf 1302559)) (node (lf 112713499443340) (lf 9150593983432754987092) (lf 112713499443340) (lf 112713499443340)) (node (lf 958549) (lf 7010510426915794632724) (lf 958549) (lf 958549)) (lf 100059450884107))) (node (node (node (lf 2483101701) (lf 1053954472319729740) (lf 2483101701) (lf 2483101701)) (node (lf 2885984269) (lf 8855392018564662329398) (lf 2885984269) (lf 2885984269)) (node (lf 12691900407449987498008) (lf 666609718919331852) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326241) (lf 936849887898239002) (lf 3326241) (lf 3326241))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 12282290327) (lf 1080989262411497530) (lf 12282290327) (lf 12282290327)) (node (lf 15101313232) (lf 7010501413119470108680) (lf 15101313232) (lf 15101313232)) (node (lf 3359067) (lf 8191210143922015158310) (lf 3359067) (lf 3359067))) (node (node (lf 1253401) (lf 8855401009271242670104) (lf 1253401) (lf 1253401)) (node (lf 14027382981) (lf 8412670172889455689804) (lf 14027382981) (lf 14027382981)) (node (lf 69826572574823) (lf 7453205258689818394636) (lf 69826572574823) (lf 69826572574823)) (node (lf 83572212072472) (lf 8781587032269226901566) (lf 83572212072472) (lf 83572212072472))) (node (node (lf 12819095707) (lf 1008922871206674460) (lf 12819095707) (lf 12819095707)) (node (lf 16040730831) (lf 8486484176279750525014) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 7674755343157132083220) (lf 1007723) (lf 1007723)) (lf 1080963973643681803))) (node (node (node (lf 13221798021) (lf 1117009265149542484) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 9371954895824997842998) (lf 4228243495) (lf 4228243495)) (node (lf 122060489179290) (lf 101166210785318) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391803) (lf 7010555469509138186272) (lf 3391803) (lf 3391803))) (node (node (lf 5436219409) (lf 819738698689249304) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956091) (lf 1053954470104891456) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 828759097586614280) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 936849888971980842) (lf 3539297) (lf 3539297))) (node (node (lf 88520954929289) (lf 8634112137980363456536) (lf 88520954929289) (lf 88520954929289)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 792710506137124876) (lf 132507192058031) (lf 132507192058031)) (lf 1080947480969019403)) (node (node (lf 123705863954585) (lf 1026943867054456860) (lf 123705863954585) (lf 123705863954585)) (node (lf 15101206735) (lf 9150639020528540401750) (lf 15101206735) (lf 15101206735)) (node (lf 3449251) (lf 7010510428015306260502) (lf 3449251) (lf 3449251)) (lf 126450682773515))) (node (node (node (lf 221195) (lf 1026940571136852058) (lf 221195) (lf 221195)) (node (lf 62126769446959) (lf 117653516058682) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690001951) (lf 5534689829625983565832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3342661) (lf 828753601907441700) (lf 3342661) (lf 3342661))) (node (node (lf 10403094675) (lf 83567179153432) (lf 10403094675) (lf 10403094675)) (node (lf 175926222913568) (lf 1035945568885194816) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121098341) (lf 5682263784414951669772) (lf 8121098341) (lf 8121098341)) (node (lf 3482023) (lf 7674701315354766327856) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 6272586620770541846548) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 116557561364508)) (node (node (lf 15369281669) (lf 1117024657037197340) (lf 15369281669) (lf 15369281669)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303)) (lf 116557561364544))))) (node (node (node (node (node (lf 155653) (lf 119856096297024) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 981884780365168694) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295793812) (lf 9371972933313251541088) (lf 14295793812) (lf 14295793812)) (node (lf 3195157) (lf 8191210135125922136086) (lf 3195157) (lf 3195157))) (node (node (lf 1400971) (lf 1117012563684425818) (lf 1400971) (lf 1400971)) (node (lf 7583834161) (lf 131948912050234) (lf 7583834161) (lf 7583834161)) (node (lf 105785658228184424395685918) (lf 828743704423596040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293511) (lf 7010528450110397169700) (lf 3293511) (lf 3293511))) (node (node (lf 46731190542357) (lf 1035911484024504344) (lf 46731190542357) (lf 46731190542357)) (node (lf 13356277955) (lf 1035947767908483136) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227)) (node (lf 3539315) (lf 891809489148756016) (lf 3539315) (lf 3539315))) (node (node (lf 119857170497674) (lf 119852807700508) (lf 119857170497674) (lf 119857170497674)) (node (lf 100344237589254090412032012) (lf 9150548947436481200212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507124760752) (lf 6051252713483388846100) (lf 132507124760752) (lf 132507124760752)) (lf 126452897726492))) (node (node (node (lf 1335431) (lf 136348770959424) (lf 1335431) (lf 1335431)) (node (lf 7181131819) (lf 8043699250522946633782) (lf 7181131819) (lf 7181131819)) (node (lf 66526426882133) (lf 9372063007504822370404) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326235) (lf 7010510430214329516058) (lf 3326235) (lf 3326235))) (node (node (lf 647199) (lf 1080989262411497479) (lf 647199) (lf 647199)) (node (lf 1396149973036711974) (lf 1144031961552699450) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 9371950412022486253726) (lf 7305604282303086018568) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391829) (lf 855785095410728998) (lf 3391829) (lf 3391829))) (node (node (lf 84022336846697872777953286) (lf 7896161310237346398232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377247941) (lf 1080990361923141696) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742797) (lf 6125012663782550487052) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 999910180299456586) (lf 3539325) (lf 3539325))) (node (node (lf 2080595991) (lf 139646432968732) (lf 2080595991) (lf 2080595991)) (node (lf 6376005711) (lf 9150611997831264501844) (lf 6376005711) (lf 6376005711)) (node (lf 2089191) (lf 828759098391920660) (lf 2089191) (lf 2089191)) (lf 954863185621057590))) (node (node (node (lf 4630683653) (lf 963886877550231636) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265060618276) (lf 8855401025763917086774) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 50033349713947) (lf 792710508485935116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 6125057710773940551712) (lf 3260715) (lf 3260715))) (node (node (lf 7600842271574581133446) (lf 1080992562758418538) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622809) (lf 1117019159478976570) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 7010510420318724866056) (lf 6913040483) (lf 6913040483)) (node (lf 3539291) (lf 8781559997477323096102) (lf 3539291) (lf 3539291))) (node (node (lf 48930482233367) (lf 9150566928849641881624) (lf 48930482233367) (lf 48930482233367)) (node (lf 114362498449544) (lf 9371900864724097204300) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438324303) (lf 828753600296828940) (lf 69826438324303) (lf 69826438324303)) (node (lf 83567178874891) (lf 8781587036667273412678) (lf 83567178874891) (lf 83567178874891))) (node (node (lf 1318945) (lf 1117009263874179100) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087)) (lf 1144014369366392843))) (node (node (node (lf 1122439) (lf 1008923973604081750) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 9371972910223507357750) (lf 12819243183) (lf 12819243183)) (node (lf 6510321749) (lf 96765278355504) (lf 6510321749) (lf 6510321749)) (node (lf 3375425) (lf 855785095008075808) (lf 3375425) (lf 3375425))) (node (node (lf 10805715081) (lf 1080947480969052184) (lf 10805715081) (lf 10805715081)) (node (lf 69823216672815) (lf 981901273039798336) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040911047) (lf 101164197281800) (lf 16040911047) (lf 16040911047)) (node (lf 3359083) (lf 855777393594843178) (lf 3359083) (lf 3359083))) (node (node (lf 101715094446217) (lf 9150638986443679940632) (lf 101715094446217) (lf 101715094446217)) (node (lf 129207314800843) (lf 8634103159368411021388) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485263) (lf 7453340366678639755276) (lf 140203773485263) (lf 140203773485263)) (lf 100064618266652)) (node (node (lf 123156108132496) (lf 1144037459110920220) (lf 123156108132496) (lf 123156108132496)) (node (lf 132506252353741) (lf 8486511200076538052698) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 828759098526138390) (lf 3178761) (lf 3178761)) (lf 136348502523962)))) (node (node (node (node (lf 155659) (lf 125353386082368) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1080963973643714614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232775721031) (lf 9150639026026098540640) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 8781587010278994346006) (lf 3162391) (lf 3162391))) (node (node (lf 5167620109) (lf 1035951066443415563) (lf 5167620109) (lf 5167620109)) (node (lf 131953275027600) (lf 1035940071326974010) (lf 131953275027600) (lf 131953275027600)) (node (lf 140202833862875) (lf 6051207670890045292552) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244363) (lf 855785095276511268) (lf 3244363) (lf 3244363))) (node (node (lf 10182981044251920580612) (lf 1143997876692008984) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55531042086981) (lf 1144034160575987776) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7305577262904345001996) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 936845485422542896) (lf 3424633) (lf 3424633))) (node (node (lf 15944730714125) (lf 136347495383068) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082885) (lf 8486484175180238897236) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 7010483405318030360596) (lf 1007699) (lf 1007699)) (lf 131950724382748))) (node (node (node (lf 1597579) (lf 954875280248963148) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 9150503894947532996662) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426882073) (lf 9372026979807314968678) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473693) (lf 6494019610548032061466) (lf 3473693) (lf 3473693))) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1026943867054456890) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332689952801) (lf 828750301493461000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 936849888703545382) (lf 3539285) (lf 3539285))) (node (node (lf 84023517546408279781031942) (lf 8855392002071987912728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736546106338197510) (lf 1117021358502264896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 925805) (lf 7453178237092054122508) (lf 925805) (lf 925805)) (node (lf 3441023) (lf 1071978769453793374) (lf 3441023) (lf 3441023))) (node (node (lf 6375596055) (lf 1026932871938015260) (lf 6375596055) (lf 6375596055)) (node (lf 7449731147) (lf 9371981933915436531796) (lf 7449731147) (lf 7449731147)) (node (lf 1892535) (lf 855785094202769428) (lf 1892535) (lf 1892535)) (lf 1008906381149601846))) (node (node (node (lf 11074084997) (lf 1008922874092453972) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8486484158687564480566) (lf 1433647) (lf 1433647)) (node (lf 104576584816600607743361050) (lf 792721503199559712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3506477) (lf 738678305724858400) (lf 3506477) (lf 3506477))) (node (node (lf 3288473613) (lf 1117024657037197323) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 1117024657037197370) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 828759099868315690) (lf 3277151) (lf 3277151))) (node (node (lf 48929945329673) (lf 9150593950447406153752) (lf 48929945329673) (lf 48929945329673)) (node (lf 13960249480) (lf 8855401037858544992332) (lf 13960249480) (lf 13960249480)) (node (lf 110621361574202983892762670) (lf 7010528436916257636364) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 981868290979348504) (lf 999910174259609674) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 35736342732817) (lf 1035945568885194780) (lf 35736342732817) (lf 35736342732817)) (node (lf 62128917192781) (lf 9150611998930776129622) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884831944766) (lf 720658409657204758) (lf 1720444884831944766) (lf 1720444884831944766)) (lf 112159514787898))) (node (node (node (lf 1122313) (lf 1035945571368353878) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 8855491097756464660534) (lf 16040452267) (lf 16040452267)) (node (lf 6241820701) (lf 12348989528) (lf 6241820701) (lf 6241820701)) (node (lf 3506497) (lf 855771896036704288) (lf 3506497) (lf 3506497))) (node (node (lf 14027071633) (lf 819738699360550936) (lf 14027071633) (lf 14027071633)) (node (lf 139650795946142) (lf 1053958868151468096) (lf 139650795946142) (lf 139650795946142)) (node (lf 130857387475110) (lf 8191210127429340741640) (lf 130857387475110) (lf 130857387475110)) (node (lf 3162479) (lf 8781587021274110623786) (lf 3162479) (lf 3162479))) (node (node (lf 828750302635278484) (lf 100059853537308) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8634058124478226456714) (lf 8634112166567665778764) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372026984762097385646) (lf 6493929535256949604372) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 9328607260)) (node (node (lf 2886000675) (lf 1117018059967332380) (lf 2886000675) (lf 2886000675)) (node (lf 8855446076609906966672) (lf 8855464095949909688410) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326217) (lf 8191147084731138834454) (lf 3326217) (lf 3326217)) (lf 139646432919563)))) (node (node (node (node (lf 548883) (lf 126450682822667) (lf 548883) (lf 548883)) (node (lf 3288653833) (lf 963870381587300406) (lf 3288653833) (lf 3288653833)) (node (lf 12617996333166656897094) (lf 8855473108646722584676) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463))) (node (node (lf 112159850864778) (lf 1117015860944044039) (lf 112159850864778) (lf 112159850864778)) (node (lf 3691405331) (lf 1035944469373550650) (lf 3691405331) (lf 3691405331)) (node (lf 140202699612375) (lf 7010438362724686807048) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490125) (lf 7010528451209908797478) (lf 3490125) (lf 3490125))) (node (node (lf 14295408787) (lf 1026904284635594776) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565911115702276) (lf 1080987063388209216) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 109412288167125515646877738) (lf 8191020978444014092300) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 909831590682116158) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 117653516058652) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 114362968260804) (lf 8486511196778003169364) (lf 114362968260804) (lf 114362968260804)) (node (lf 13651140117477859147826) (lf 7010501419716539875348) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 139647037456412))) (node (node (node (lf 7158066364012550996100) (lf 1008918476045942860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288686629) (lf 8265096208204882935862) (lf 3288686629) (lf 3288686629)) (node (lf 66526963769369) (lf 9372063010803357253738) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 828759098794573850) (lf 3211553) (lf 3211553))) (node (node (lf 1433739) (lf 1053968765970890854) (lf 1433739) (lf 1433739)) (node (lf 12416639127) (lf 1144037459110920250) (lf 12416639127) (lf 12416639127)) (node (lf 12986944728738600452128) (lf 6125057697579801018376) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227993) (lf 7305766428382346068006) (lf 3227993) (lf 3227993))) (node (node (lf 7896026202252887867526) (lf 8265105198911463276568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15503843527) (lf 7896161338824648720460) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 6272613637970259607564) (lf 1957999) (lf 1957999)) (node (lf 9328656391) (lf 8781541996272953114686) (lf 9328656391) (lf 9328656391))) (node (node (lf 12819112095) (lf 1144026463994478620) (lf 12819112095) (lf 12819112095)) (node (lf 14027448523) (lf 9372026969911710318676) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144792) (lf 7674701299961603538964) (lf 206716307144792) (lf 206716307144792)) (lf 1035927979182309430))) (node (node (node (lf 13221601413) (lf 1080980467862077524) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8412724203990356328502) (lf 3154468903) (lf 3154468903)) (node (lf 14899962010) (lf 792723702625468452) (lf 14899962010) (lf 14899962010)) (node (lf 3424567) (lf 7453250305681208459296) (lf 3424567) (lf 3424567))) (node (node (lf 5435957257) (lf 1144050653854679160) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 963882476215304256) (lf 1564735) (lf 1564735)) (node (lf 1876132) (lf 7010528434717234380808) (lf 1876132) (lf 1876132)) (node (lf 3440993) (lf 7674638261661448142890) (lf 3440993) (lf 3440993))) (node (node (lf 88520954929301) (lf 8855464059666025971736) (lf 88520954929301) (lf 88520954929301)) (node (lf 58829979623499) (lf 8855419052257054507084) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 7010555458514021908492) (lf 132507192090799) (lf 132507192090799)) (lf 1035911486507892760)) (node (node (lf 87046200935750735069642768) (lf 1035947767908483100) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12396716473473078755344) (lf 9150621006130030886998) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203706269886) (lf 738672808166719510) (lf 140203706269886) (lf 140203706269886)) (lf 123154631229498))) (node (node (node (lf 684626317392527492) (lf 1144031962157006934) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 9372062982216054931510) (lf 1450033) (lf 1450033)) (node (lf 69825498701915) (lf 5903588682303826657288) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 999887084515426336) (lf 3195205) (lf 3195205))) (node (node (lf 1812111379) (lf 8855256894083166552088) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 981902372551442496) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121098343) (lf 8781541966586139164680) (lf 8121098343) (lf 8121098343)) (node (lf 3342703) (lf 936849889374634032) (lf 3342703) (lf 3342703))) (node (node (lf 1269787) (lf 1008906378532012060) (lf 1269787) (lf 1269787)) (node (lf 44535388921925) (lf 9150639015030982262860) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 675621313871790100) (lf 7584210993) (lf 7584210993)) (lf 112159246352412)) (node (node (lf 1351717) (lf 1144040757645852700) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 9371981937213971415130) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 909828289865531414) (lf 3326221) (lf 3326221)) (lf 112159514787904)))) (node (node (node (node (lf 1335429) (lf 131950455947328) (lf 1335429) (lf 1335429)) (node (lf 401445) (lf 1035927976698970166) (lf 401445) (lf 401445)) (node (lf 14967038103) (lf 9150639028225121796196) (lf 14967038103) (lf 14967038103)) (node (lf 3162395) (lf 7453205266386399789082) (lf 3162395) (lf 3162395))) (node (node (lf 385041) (lf 1144037459715145824) (lf 385041) (lf 385041)) (node (lf 1351829) (lf 1026938369496236090) (lf 1351829) (lf 1351829)) (node (lf 8265145767599913156766) (lf 5903651732698609958920) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260753) (lf 7010555472807673069606) (lf 3260753) (lf 3260753))) (node (node (lf 14295408773) (lf 1143997876692058136) (lf 14295408773) (lf 14295408773)) (node (lf 14295867589) (lf 1053967664244621376) (lf 14295867589) (lf 14295867589)) (node (lf 130857655943338) (lf 6051207673089068548108) (lf 130857655943338) (lf 130857655943338)) (node (lf 3416479) (lf 999907981276201030) (lf 3416479) (lf 3416479))) (node (node (lf 2214846491) (lf 126450682822684) (lf 2214846491) (lf 2214846491)) (node (lf 114362968211596) (lf 9371954912317672259668) (lf 114362968211596) (lf 114362968211596)) (node (lf 2089209) (lf 747678907909849108) (lf 2089209) (lf 2089209)) (lf 100064886734902))) (node (node (node (lf 4630585349) (lf 1080976070084001868) (lf 4630585349) (lf 4630585349)) (node (lf 7315218469) (lf 9150539923744552026166) (lf 7315218469) (lf 7315218469)) (node (lf 12691900407449987481624) (lf 693631316683603980) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227943) (lf 1071957876719599642) (lf 3227943) (lf 3227943))) (node (node (lf 1695879) (lf 1117019159478976523) (lf 1695879) (lf 1695879)) (node (lf 855785096552431766) (lf 1117018059967332410) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101313184) (lf 738665111585325064) (lf 15101313184) (lf 15101313184)) (node (lf 3391835) (lf 8781505954281794551846) (lf 3391835) (lf 3391835))) (node (node (lf 18143619768341) (lf 9150548914451132366872) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277897) (lf 8486457149184428113996) (lf 13356277897) (lf 13356277897)) (node (lf 62129856897071) (lf 7674566187574735667212) (lf 62129856897071) (lf 62129856897071)) (node (lf 819738704125280280) (lf 999903577189843006) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 14966579355) (lf 1026937269984591900) (lf 14966579355) (lf 14966579355)) (node (lf 13893198023) (lf 9150566962934502342742) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 936830092259754004) (lf 1007707) (lf 1007707)) (lf 1080963975456096310))) (node (node (node (lf 73735) (lf 1144030862645379156) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 101166210834470) (lf 6510321755) (lf 6510321755)) (node (lf 3440955) (lf 7305703374689027883040) (lf 3440955) (lf 3440955))) (node (node (lf 9731940489) (lf 963853888912588824) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211759) (lf 1080976068271767616) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449927751) (lf 7010555456314998652936) (lf 7449927751) (lf 7449927751)) (node (lf 3391845) (lf 101166478983210) (lf 3391845) (lf 3391845))) (node (node (lf 101715631349911) (lf 8855473066865280729112) (lf 101715631349911) (lf 101715631349911)) (node (lf 113813212455107) (lf 8486511192379956658252) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735759) (lf 8781442889593360089100) (lf 140203907735759) (lf 140203907735759)) (lf 1116976279532273688)) (node (node (lf 123705863905425) (lf 1035951066443415580) (lf 123705863905425) (lf 123705863905425)) (node (lf 16174948559) (lf 9150666042126304673878) (lf 16174948559) (lf 16174948559)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023)) (lf 126453166161978))) (node (node (node (lf 352267) (lf 1035947767908483083) (lf 352267) (lf 352267)) (node (lf 532529) (lf 119852807749690) (lf 532529) (lf 532529)) (node (lf 69825364451415) (lf 5682263782215928414216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162439) (lf 7010510435711887654948) (lf 3162439) (lf 3162439))) (node (node (lf 10403111059) (lf 918817891968040984) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 1080981565829988416) (lf 1597507) (lf 1597507)) (node (lf 925797) (lf 5903624713299868942348) (lf 925797) (lf 925797)) (node (lf 3359091) (lf 855780692129726512) (lf 3359091) (lf 3359091))) (node (node (lf 85232590957989897410068490) (lf 1144014369366392860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 51132727140365) (lf 8265105231896812109908) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507191877809) (lf 828747003763834900) (lf 132507191877809) (lf 132507191877809)) (lf 119856096296988)) (node (node (lf 125355399856260) (lf 1144050653250650140) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726246480931749908) (lf 9372063002007264231514) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260687) (lf 1071957876451164182) (lf 3260687) (lf 3260687)) (lf 117656804573248))))) (node (node (node (node (node (lf 548869) (lf 123154362794048) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1008906378532044854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295793812) (lf 8855473106447699329120) (lf 14295793812) (lf 14295793812)) (node (lf 3227925) (lf 891795195497594902) (lf 3227925) (lf 3227925))) (node (node (lf 1663115) (lf 1144034161180262490) (lf 1663115) (lf 1663115)) (node (lf 11879694480) (lf 136347495432250) (lf 11879694480) (lf 11879694480)) (node (lf 105785658223678075989245982) (lf 7010429355525432049672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663))) (node (node (lf 46731190509573) (lf 1053925882802421784) (lf 46731190509573) (lf 46731190509573)) (node (lf 13624713411) (lf 1053962166686400576) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084331) (lf 828743704692031500) (lf 61030211084331) (lf 61030211084331)) (node (lf 3252619) (lf 8191246178216592326704) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 123151745237020) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 100344827939109294114947084) (lf 9371909876321398472788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16174940336) (lf 6125039689778361270292) (lf 16174940336) (lf 16174940336)) (lf 126450682527755))) (node (node (node (lf 1597575) (lf 139647037456448) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 8412634131997808754742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106603545) (lf 8855491124144743727206) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375389) (lf 7305658335394219212826) (lf 3375389) (lf 3375389))) (node (node (lf 81605370723245044590002182) (lf 1080989262411497483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396149973036711958) (lf 1053962166686400570) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1843297) (lf 6051252706886319079432) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 882806693175001126) (lf 3424597) (lf 3424597))) (node (node (lf 84023517438318590189256710) (lf 8265096191712208519192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412670172895966150788) (lf 1117019159478976576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893035) (lf 6272586616372495335436) (lf 893035) (lf 893035)) (node (lf 3359103) (lf 999913478834339920) (lf 3359103) (lf 3359103))) (node (node (lf 4228112411) (lf 954875276826345500) (lf 4228112411) (lf 4228112411)) (node (lf 7449747535) (lf 9371972926716181774420) (lf 7449747535) (lf 7449747535)) (node (lf 2089175) (lf 7010555462912068419604) (lf 2089175) (lf 2089175)) (lf 954863185889493046))) (node (node (node (lf 4630814725) (lf 963886877818667092) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265060618252) (lf 9150548930943806783542) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 104576584825608357357961290) (lf 101164466003980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375405) (lf 6493992592248802672672) (lf 3375405) (lf 3375405))) (node (node (lf 1187857) (lf 1117021359777448042) (lf 1187857) (lf 1187857)) (node (lf 136351858475160) (lf 1144040757645852730) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939)) (node (lf 3162463) (lf 999890383050309670) (lf 3162463) (lf 3162463))) (node (node (lf 48929945346057) (lf 9371927857734559154200) (lf 48929945346057) (lf 48929945346057)) (node (lf 114362498449544) (lf 8265105227498765598796) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438291503) (lf 7453232280287582666764) (lf 69826438291503) (lf 69826438291503)) (node (lf 918817896196046872) (lf 1071965570348023878) (lf 918817896196046872) (lf 918817896196046872))) (node (node (lf 35736342749213) (lf 1144030862041055260) (lf 35736342749213) (lf 35736342749213)) (node (lf 16040845519) (lf 9371954913417183887446) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 8191048005539336503318) (lf 69826438225983) (lf 69826438225983)) (lf 1144014370239397942))) (node (node (node (lf 1237127) (lf 1026938372113596502) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 8855473083357955145782) (lf 16040468655) (lf 16040468655)) (node (lf 6510321741) (lf 104465953677374) (lf 6510321741) (lf 6510321741)) (node (lf 3408193) (lf 936849888300892192) (lf 3408193) (lf 3408193))) (node (node (lf 11879456905) (lf 1116976278524887064) (lf 11879456905) (lf 11879456905)) (node (lf 105015575691422) (lf 1008922871206674496) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911015) (lf 7305766411889671651336) (lf 16040911015) (lf 16040911015)) (node (lf 3391851) (lf 8781505956480817807402) (lf 3391851) (lf 3391851))) (node (node (lf 101715631349897) (lf 9150666008041444212760) (lf 101715631349897) (lf 101715631349897)) (node (lf 129207314768067) (lf 8855464088253328293964) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485231) (lf 8781587004781436207116) (lf 140203773485231) (lf 140203773485231)) (lf 100059182235659)) (node (node (lf 1008894837821472912) (lf 1035953265466703900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16175079633) (lf 9150593986731289870426) (lf 16175079633) (lf 16175079633)) (node (lf 3211529) (lf 7010555464011580047382) (lf 3211529) (lf 3211529)) (lf 136347495383051)))) (node (node (node (node (lf 286731) (lf 125351036977163) (lf 286731) (lf 286731)) (node (lf 3288653861) (lf 1116992771199549494) (lf 3288653861) (lf 3288653861)) (node (lf 52232775720983) (lf 9150666047623862812768) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 999881586957287446) (lf 3211543) (lf 3211543))) (node (node (lf 81000833945388945089052676) (lf 1035951068926492768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275027600) (lf 1117004865827602490) (lf 131953275027600) (lf 131953275027600)) (node (lf 123710025195679) (lf 6124994647185017716744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342667) (lf 936849888569327652) (lf 3342667) (lf 3342667))) (node (node (lf 10182981046451145187332) (lf 954846689523925016) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11953868503918561476612) (lf 1026943867054456896) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 109412288176133265261609034) (lf 7453151215494289850380) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3449251) (lf 8781587024572645507120) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 139646432919580) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724082829) (lf 9150566961834990714964) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7453205263087864905748) (lf 811091) (lf 811091)) (lf 136348502523932))) (node (node (node (lf 1335443) (lf 954875280517398604) (lf 1335443) (lf 1335443)) (node (lf 128654538793098) (lf 9371864823832450269238) (lf 128654538793098) (lf 128654538793098)) (node (lf 66526963769429) (lf 9372063008604333998182) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 828755800259641370) (lf 3490077) (lf 3490077))) (node (node (lf 1433745) (lf 1144039658134208523) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 1035951066443415610) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287299617) (lf 7010483398720960593928) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424599) (lf 101166210547750) (lf 3424599) (lf 3424599))) (node (node (lf 100615582834835) (lf 9150539907251877609496) (lf 100615582834835) (lf 100615582834835)) (node (lf 12027736550504384708614) (lf 1117024657037197376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693645) (lf 693631314334793740) (lf 7315693645) (lf 7315693645)) (node (lf 3506559) (lf 7674737351848366751806) (lf 3506559) (lf 3506559))) (node (node (lf 6375858207) (lf 1035940071326973980) (lf 6375858207) (lf 6375858207)) (node (lf 6375989319) (lf 8855491114249139077204) (lf 6375989319) (lf 6375989319)) (node (lf 1761463) (lf 936849887495585812) (lf 1761463) (lf 1761463)) (lf 1008906381418037302))) (node (node (node (lf 13221568645) (lf 1035944469373550603) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 8855419040162426601526) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825607806998102042) (lf 792721503602212896) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522861) (lf 6494001599448057430048) (lf 3522861) (lf 3522861))) (node (node (lf 5435957261) (lf 1117024658312331376) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 1144046255204073530) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 8781397851398063046664) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 7010555475006696325162) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 9371954879332323426328) (lf 48930482233353) (lf 48930482233353)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 7305676342096147333132) (lf 132507192090855) (lf 132507192090855)) (node (lf 1026904286984699928) (lf 1071967769371279434) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 53330676293661) (lf 1117010363385823260) (lf 53330676293661) (lf 53330676293661)) (node (lf 12396644407632502292496) (lf 9371972927815693402198) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114718431) (lf 8191075027137100775446) (lf 17114718431) (lf 17114718431)) (lf 116557292929082))) (node (node (node (lf 9739988966106397196292) (lf 1080981567373705302) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 9150639002936354357302) (lf 12819226791) (lf 12819226791)) (node (lf 6241755165) (lf 936859781019861066) (lf 6241755165) (lf 6241755165)) (node (lf 3522881) (lf 891800693055733792) (lf 3522881) (lf 3522881))) (node (node (lf 14027202705) (lf 7822239225953552613400) (lf 14027202705) (lf 14027202705)) (node (lf 1144019320927797406) (lf 1080980466318344256) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7584145509) (lf 8781505937789120135176) (lf 7584145509) (lf 7584145509)) (node (lf 3244399) (lf 1071950177185234986) (lf 3244399) (lf 3244399))) (node (node (lf 828746454143238280) (lf 918834384642424860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8634058123378647646346) (lf 8855473095452583051340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9372022478413690945710) (lf 828744804740546580) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9060220956)) (node (node (lf 11208532131) (lf 1144039658134208540) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 9150612001129799385178) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 8781442895090918227990) (lf 3178765) (lf 3178765)) (lf 139647305891898)))) (node (node (node (node (lf 1106053) (lf 126453166161984) (lf 1106053) (lf 1106053)) (node (lf 401447) (lf 981884780365217846) (lf 401447) (lf 401447)) (node (lf 12617996333166656897046) (lf 9150621013826612281444) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3326231) (lf 6272613645666841002010) (lf 3326231) (lf 3326231))) (node (node (lf 112159649513604) (lf 1117015861950873696) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515685) (lf 1080980466318344250) (lf 1515685) (lf 1515685)) (node (lf 122610245099679) (lf 7453160220494521352200) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178833) (lf 7453250308979743342630) (lf 3178833) (lf 3178833))) (node (node (lf 10268876933) (lf 1035911484024553496) (lf 10268876933) (lf 10268876933)) (node (lf 14295802051) (lf 1117015860944044096) (lf 14295802051) (lf 14295802051)) (node (lf 131407411765419) (lf 8781316788803793485836) (lf 131407411765419) (lf 131407411765419)) (node (lf 3219847) (lf 936853188446388286) (lf 3219847) (lf 3219847))) (node (node (lf 10478164980977407000588) (lf 119852807749660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 936861435992506508) (lf 8634085149367948017748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 991349) (lf 6494001592850987663380) (lf 991349) (lf 991349)) (lf 139647305891868))) (node (node (node (lf 872488965) (lf 1026932874555457612) (lf 872488965) (lf 872488965)) (node (lf 3288686605) (lf 8412670160794827784246) (lf 3288686605) (lf 3288686605)) (node (lf 12691792317210438565912) (lf 9372063014101892137072) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244321) (lf 855785094605422618) (lf 3244321) (lf 3244321))) (node (node (lf 1695883) (lf 1080990361923141643) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1035953265466703930) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944727638820388896) (lf 6493992579054663139336) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277145) (lf 7453340380972290916390) (lf 3277145) (lf 3277145))) (node (node (lf 7896026205551489900678) (lf 8412679151501408124952) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15503909063) (lf 8043735291414593568844) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929895) (lf 828750301761896460) (lf 62129856929895) (lf 62129856929895)) (node (lf 126452897726475) (lf 909831584239665214) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 14966595743) (lf 963886874261880860) (lf 14966595743) (lf 14966595743)) (node (lf 14027448519) (lf 9372062998708729348180) (lf 14027448519) (lf 14027448519)) (node (lf 2039992) (lf 855765298966937620) (lf 2039992) (lf 2039992)) (lf 1053942377691824182))) (node (node (node (lf 11074183301) (lf 1080980466318344203) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 8486511180285328752694) (lf 4228243499) (lf 4228243499)) (node (lf 122060489179290) (lf 101166076616740) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522871) (lf 7674611234566125731872) (lf 3522871) (lf 3522871))) (node (node (lf 3288604689) (lf 1144050653250650123) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 981896874993221696) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369535652) (lf 7305676339897124077576) (lf 15369535652) (lf 15369535652)) (node (lf 3490145) (lf 8781442906086034505770) (lf 3490145) (lf 3490145))) (node (node (lf 84122774184073) (lf 9150611964845915668504) (lf 84122774184073) (lf 84122774184073)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 7305703363693911605260) (lf 140203907735783) (lf 140203907735783)) (lf 1053925885017407512)) (node (node (lf 87046201075363972919820304) (lf 1080983764853276700) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027448525) (lf 9371981935014948159574) (lf 14027448525) (lf 14027448525)) (node (lf 3318163) (lf 6494001593950499291158) (lf 3318163) (lf 3318163)) (lf 125351036928011))) (node (node (node (lf 1138699) (lf 1144031961552699403) (lf 1138699) (lf 1138699)) (node (lf 401455) (lf 112155286831162) (lf 401455) (lf 401455)) (node (lf 53332690001999) (lf 6124949611188743929864) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227973) (lf 1071944679627096096) (lf 3227973) (lf 3227973))) (node (node (lf 1812127763) (lf 9150404799263056248856) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 1008923970718318656) (lf 175926223028256) (lf 175926223028256)) (node (lf 925799) (lf 999873890375893000) (lf 925799) (lf 925799)) (node (lf 3408241) (lf 101166881636400) (lf 3408241) (lf 3408241))) (node (node (lf 50031738724379) (lf 1026920777309929500) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921869) (lf 9371999943915899535436) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 6051225691885624573972) (lf 62129856716849) (lf 62129856716849)) (lf 112159514787868)) (node (node (lf 827429) (lf 1080992560946429980) (lf 827429) (lf 827429)) (node (lf 48933972254741) (lf 9150639022727563657306) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383)) (lf 116557292929088)))) (node (node (node (node (lf 1597573) (lf 131948912050187) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 1080963973643763766) (lf 303113) (lf 303113)) (node (lf 14430036119) (lf 9371999957110039068772) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 720660608680460314) (lf 3195163) (lf 3195163))) (node (node (lf 647185) (lf 1035953265466703883) (lf 647185) (lf 647185)) (node (lf 12349374612) (lf 1035945568885194810) (lf 12349374612) (lf 12349374612)) (node (lf 9371954918371161194654) (lf 6125012661583527231496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293521) (lf 7305703377987562766374) (lf 3293521) (lf 3293521))) (node (node (lf 954846693886673028) (lf 7896125281440327368728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15369609413) (lf 1080989262411497536) (lf 15369609413) (lf 15369609413)) (node (lf 15772237994) (lf 6493929530858903093260) (lf 15772237994) (lf 15772237994)) (node (lf 3441021) (lf 1071965575314260038) (lf 3441021) (lf 3441021))) (node (node (lf 2214846487) (lf 128649974513692) (lf 2214846487) (lf 2214846487)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 2040039) (lf 6494019607249497178132) (lf 2040039) (lf 2040039)) (lf 100064618348598))) (node (node (node (lf 1409392645) (lf 1117004866834595916) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 9371900852629469298742) (lf 7315218445) (lf 7315218445)) (node (lf 1794139) (lf 720652914045222924) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 7453340374375221149722) (lf 3260711) (lf 3260711))) (node (node (lf 1433759) (lf 1117019160754192486) (lf 1433759) (lf 1433759)) (node (lf 12416639129) (lf 1144039658134208570) (lf 12416639129) (lf 12416639129)) (node (lf 123709957996704) (lf 6272640657369000624136) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440987) (lf 7453376409769309945894) (lf 3440987) (lf 3440987))) (node (node (lf 13745439023113) (lf 9371909843336049639448) (lf 13745439023113) (lf 13745439023113)) (node (lf 14027382921) (lf 8634031101774372962380) (lf 14027382921) (lf 14027382921)) (node (lf 69826572574767) (lf 720652912099065868) (lf 69826572574767) (lf 69826572574767)) (node (lf 819738698689216523) (lf 1071961172301512766) (lf 819738698689216523) (lf 819738698689216523))) (node (node (lf 12819095703) (lf 1035944469373550620) (lf 12819095703) (lf 12819095703)) (node (lf 14966972619) (lf 8412724221582542372950) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 8781587009179482718228) (lf 1007675) (lf 1007675)) (lf 1116992772206690358))) (node (node (node (lf 188423) (lf 981902375839809622) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 8634103147273783115830) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 101166881873968) (lf 6241869909) (lf 6241869909)) (node (lf 3506491) (lf 7674638256163890004000) (lf 3506491) (lf 3506491))) (node (node (lf 10805715085) (lf 1008889885857382424) (lf 10805715085) (lf 10805715085)) (node (lf 35738356211743) (lf 1117004865827602496) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927719) (lf 792708307113869320) (lf 7449927719) (lf 7449927719)) (node (lf 3424613) (lf 999900283755282474) (lf 3424613) (lf 3424613))) (node (node (lf 101715094462601) (lf 9150620972045170425880) (lf 101715094462601) (lf 101715094462601)) (node (lf 129206375243971) (lf 8634085144969901506636) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735727) (lf 855785093665898508) (lf 140203907735727) (lf 140203907735727)) (lf 1116976279800709144)) (node (node (lf 88521290481808) (lf 1053965465221333020) (lf 88521290481808) (lf 88521290481808)) (node (lf 15101206733) (lf 9372026971011221946454) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 747680007421476886) (lf 3514795) (lf 3514795)) (lf 128652189450298))) (node (node (node (lf 614411) (lf 1053962168901124186) (lf 614411) (lf 614411)) (node (lf 925745) (lf 123151745286202) (lf 925745) (lf 925745)) (node (lf 69825364451359) (lf 5903624711100845686792) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211591) (lf 747687704002871332) (lf 3211591) (lf 3211591))) (node (node (lf 84672462880915) (lf 954846689523875864) (lf 84672462880915) (lf 84672462880915)) (node (lf 4765294659) (lf 1117010363385823296) (lf 4765294659) (lf 4765294659)) (node (lf 991333) (lf 6051198665889813790732) (lf 991333) (lf 991333)) (node (lf 3391859) (lf 8191210149419573297200) (lf 3391859) (lf 3391859))) (node (node (lf 120407194820755) (lf 4295442460) (lf 120407194820755) (lf 120407194820755)) (node (lf 59928820162573) (lf 8412679184486756958292) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175186128) (lf 7010456383720266088468) (lf 16175186128) (lf 16175186128)) (lf 123154631229468)) (node (node (lf 1368103) (lf 918834384642457654) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400518164) (lf 8486529217773582450784) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293455) (lf 7305766419586253045782) (lf 3293455) (lf 3293455)) (lf 117653516058635))))) (node (node (node (node (node (lf 155655) (lf 123151745286155) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 1026920777309962294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295793812) (lf 9150621011627589025888) (lf 14295793812) (lf 14295793812)) (node (lf 3277077) (lf 8781541974282720559126) (lf 3277077) (lf 3277077))) (node (node (lf 1155085) (lf 1026943869403299936) (lf 1155085) (lf 1155085)) (node (lf 16107577518) (lf 981896874993221690) (lf 16107577518) (lf 16107577518)) (node (lf 123710025195735) (lf 666607517547266056) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 7010555471708161441828) (lf 3162443) (lf 3162443))) (node (node (lf 10182728842672787832836) (lf 1080947480969297944) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13624729795) (lf 1080983764853276736) (lf 13624729795) (lf 13624729795)) (node (lf 59930565173291) (lf 7010429357724455305228) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375481) (lf 8781541988576371720240) (lf 3375481) (lf 3375481))) (node (node (lf 18143888236565) (lf 125351036928028) (lf 18143888236565) (lf 18143888236565)) (node (lf 100344827939107644646129676) (lf 8265123246295321624660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958563) (lf 6272613642368306118676) (lf 958563) (lf 958563)) (lf 128652189450268))) (node (node (node (lf 1204363) (lf 139646432968715) (lf 1204363) (lf 1204363)) (node (lf 129204361715875) (lf 8486421108292781178934) (lf 129204361715875) (lf 129204361715875)) (node (lf 66526963769431) (lf 9150639029324633423974) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391773) (lf 7453232287984164061210) (lf 3391773) (lf 3391773))) (node (node (lf 1187979) (lf 1080989264223535204) (lf 1187979) (lf 1187979)) (node (lf 1396149973036613654) (lf 1117012562409111610) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 53332690018385) (lf 6125039683181291503624) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473749) (lf 891813892429758502) (lf 3473749) (lf 3473749))) (node (node (lf 84023517546404981246148614) (lf 8412670144302153367576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1630279) (lf 1144040757645852736) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 828747003226963980) (lf 7584194661) (lf 7584194661)) (node (lf 3383707) (lf 1071971072872398928) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 981896874993221660) (lf 6375596059) (lf 6375596059)) (node (lf 5302214727) (lf 8855473099850629562452) (lf 5302214727) (lf 5302214727)) (node (lf 2089143) (lf 7674638249566820237332) (lf 2089143) (lf 2089143)) (lf 963870384875814966))) (node (node (node (lf 9463472261) (lf 981901276328181844) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264657915916) (lf 9371909859828724056118) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 104576584825608357357961242) (lf 909804098797781004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391789) (lf 828752502127362080) (lf 3391789) (lf 3391789))) (node (node (lf 1140957193) (lf 1144042957541720170) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 1117021358502264890) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806307) (lf 7453232278088559411208) (lf 6778806307) (lf 6778806307)) (node (lf 3211615) (lf 1071947978161979430) (lf 3211615) (lf 3211615))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 13289160840) (lf 8412679180088710447180) (lf 13289160840) (lf 13289160840)) (node (lf 110620845065368920025317422) (lf 6494019602851450667020) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954846692946640920) (lf 8781650087062056714310) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 35736342732825) (lf 1008923970718318620) (lf 35736342732825) (lf 35736342732825)) (node (lf 1712209) (lf 8486529212276024311894) (lf 1712209) (lf 1712209)) (node (lf 1720444884832075870) (lf 6493974572352735019030) (lf 1720444884832075870) (lf 1720444884832075870)) (lf 9060220986))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 9150620988537844842550) (lf 11745452199) (lf 11745452199)) (node (lf 6510321693) (lf 114361558278224) (lf 6510321693) (lf 6510321693)) (node (lf 3440961) (lf 101165807894560) (lf 3440961) (lf 3440961))) (node (node (lf 14026940553) (lf 1143997876691763224) (lf 14026940553) (lf 14026940553)) (node (lf 139650796011694) (lf 1026937269984591936) (lf 139650796011694) (lf 139650796011694)) (node (lf 131407143297191) (lf 7453340364479616499720) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 891806190613872682) (lf 3441003) (lf 3441003))) (node (node (lf 6789122479188201341064) (lf 9372062965723380514840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 5682272796012252938260) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 100064886702108)) (node (node (lf 123156108083344) (lf 1053967664244621340) (lf 123156108083344) (lf 123156108083344)) (node (lf 15101206673) (lf 9371954915616207143002) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 7674638250666331865110) (lf 3227913) (lf 3227913)) (lf 136348770959418)))) (node (node (node (node (lf 548875) (lf 125353654517824) (lf 548875) (lf 548875)) (node (lf 2617548809) (lf 918834384642506806) (lf 2617548809) (lf 2617548809)) (node (lf 48934106488855) (lf 9372063005305799114848) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 1071939182068957206) (lf 3227927) (lf 3227927))) (node (node (lf 79174300680324) (lf 1053965467436007520) (lf 79174300680324) (lf 79174300680324)) (node (lf 16107577488) (lf 1144026463994478650) (lf 16107577488) (lf 16107577488)) (node (lf 140202833862871) (lf 6493929528659879837704) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391821) (lf 855774095059959844) (lf 3391821) (lf 3391821))) (node (node (lf 10268876947) (lf 963853888912883736) (lf 10268876947) (lf 10268876947)) (node (lf 11953940561512599404548) (lf 1035951066443415616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 109412288176133265261609002) (lf 7674512144379207122956) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506553) (lf 1071953475720118320) (lf 3506553) (lf 3506553))) (node (node (lf 85837127537679366701088780) (lf 112155286831132) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 112713566560397) (lf 9371927890719907987540) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 7674566191972782178324) (lf 811059) (lf 811059)) (lf 136347495137291))) (node (node (node (lf 1597587) (lf 981896878281670732) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 7896161326730020814902) (lf 128654337392778) (lf 128654337392778)) (node (lf 53332287332377) (lf 9150666053121420951658) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522845) (lf 7010528444612839030810) (lf 3522845) (lf 3522845))) (node (node (lf 1695889) (lf 1144039659006836836) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1080987063388209210) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517712) (lf 720650713075810312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490135) (lf 999900283486847014) (lf 3490135) (lf 3490135))) (node (node (lf 6715326495144419672198) (lf 9371900836136794882072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12027736550504854511622) (lf 1144046255204073536) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 893029) (lf 6051252709085342334988) (lf 893029) (lf 893029)) (node (lf 3539327) (lf 891817185730150462) (lf 3539327) (lf 3539327))) (node (node (lf 10805829787) (lf 1080976068271767580) (lf 10805829787) (lf 10805829787)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 1144050660230742198) (lf 101165002588180) (lf 1144050660230742198) (lf 1144050660230742198)) (lf 1026920779927552054))) (node (node (node (lf 10000375941) (lf 1053958870366240852) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 9150566945342316298294) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 101165808132128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 828753601639006240) (lf 3359031) (lf 3359031))) (node (node (lf 2214731785) (lf 1144046255808168048) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957843482) (lf 1144050653250650170) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 6494019600652427411464) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342687) (lf 7231916403891613597738) (lf 3342687) (lf 3342687))) (node (node (lf 10330573015638421454868) (lf 8486529178191163850776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 50033081294923) (lf 8412697194487219961932) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735787) (lf 7453250294686092181516) (lf 140203907735787) (lf 140203907735787)) (node (lf 1035911486239457304) (lf 1071971067906162768) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 53330676293657) (lf 1008926169741606940) (lf 53330676293657) (lf 53330676293657)) (node (lf 12396716465226540220432) (lf 8634112172065223917654) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114587327) (lf 6493992586751244533782) (lf 17114587327) (lf 17114587327)) (lf 117656804573242))) (node (node (node (lf 10268778629) (lf 1117010364392734806) (lf 10268778629) (lf 10268778629)) (node (lf 16040452263) (lf 9150666024534118629430) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 909815091565248544) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 8412535036313332006936) (lf 1204243) (lf 1204243)) (node (lf 1144019320927797406) (lf 1117009263874179136) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8121016421) (lf 891787498916200456) (lf 8121016421) (lf 8121016421)) (node (lf 3285391) (lf 855785096081817648) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635278472) (lf 954863182198259740) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8634058124478159274122) (lf 9150621000632472748108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7010438369321756573716) (lf 1974385) (lf 1974385)) (lf 4295196683)) (node (node (lf 11476967587) (lf 1080990361923141660) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 9371972930014716657754) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 855785094336987158) (lf 3195149) (lf 3195149)) (lf 112159246352448)))) (node (node (node (node (lf 1138821) (lf 128649974513675) (lf 1138821) (lf 1138821)) (node (lf 319497) (lf 1008906378532094006) (lf 319497) (lf 319497)) (node (lf 14967038151) (lf 9371981942711529554020) (lf 14967038151) (lf 14967038151)) (node (lf 3490073) (lf 828750302701420570) (lf 3490073) (lf 3490073))) (node (node (lf 139275) (lf 1117015860944044043) (lf 139275) (lf 139275)) (node (lf 1515669) (lf 1117009263874179130) (lf 1515669) (lf 1515669)) (node (lf 140202699612319) (lf 675614716802023432) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211601) (lf 8191120071929467584550) (lf 3211601) (lf 3211601))) (node (node (lf 117108257235077) (lf 1080947480969347096) (lf 117108257235077) (lf 117108257235077)) (node (lf 15369543875) (lf 1144037459110920256) (lf 15369543875) (lf 15369543875)) (node (lf 15973834954) (lf 5682272791614206427148) (lf 15973834954) (lf 15973834954)) (node (lf 3375485) (lf 104465953390654) (lf 3375485) (lf 3375485))) (node (node (lf 10478164982626875768844) (lf 123151745286172) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 114362968260748) (lf 8855446078252865290324) (lf 114362968260748) (lf 114362968260748)) (node (lf 958565) (lf 828753600833699860) (lf 958565) (lf 958565)) (lf 100064618299446))) (node (node (node (lf 1409359877) (lf 1035940071326973963) (lf 1409359877) (lf 1409359877)) (node (lf 7315267627) (lf 8486457137089800208438) (lf 7315267627) (lf 7315267627)) (node (lf 12691900403601495457816) (lf 792708309462679560) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089))) (node (node (lf 1302663) (lf 1080990363735162982) (lf 1302663) (lf 1302663)) (node (lf 12819292327) (lf 1053967664244621370) (lf 12819292327) (lf 12819292327)) (node (lf 123710025113761) (lf 828752500516749320) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342681) (lf 855775194571587622) (lf 3342681) (lf 3342681))) (node (node (lf 7896026205551422750854) (lf 8486466127796380549144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8486466157489704943750) (lf 8265096220299510841420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574827) (lf 7010483400919983849484) (lf 69826572574827) (lf 69826572574827)) (node (lf 83571943637016) (lf 936853182003937342) (lf 83571943637016) (lf 83571943637016))) (node (node (lf 10671579287) (lf 981901273039798300) (lf 10671579287) (lf 10671579287)) (node (lf 14966989007) (lf 8412697199984778100822) (lf 14966989007) (lf 14966989007)) (node (lf 1040507) (lf 7674737328758622568468) (lf 1040507) (lf 1040507)) (lf 1080963975187660854))) (node (node (node (lf 13221666949) (lf 1117009264881107028) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 9150593966940080570422) (lf 7449468971) (lf 7449468971)) (node (lf 14698496154) (lf 855774097408770084) (lf 14698496154) (lf 14698496154)) (node (lf 3359035) (lf 765699903489130528) (lf 3359035) (lf 3359035))) (node (node (lf 5436088337) (lf 1144050654123114616) (lf 5436088337) (lf 5436088337)) (node (lf 35738356244527) (lf 1035940071326974016) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369535652) (lf 7453250292487068925960) (lf 15369535652) (lf 15369535652)) (node (lf 3514795) (lf 855785095679164458) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 9371972893730832941080) (lf 101715094462613) (lf 101715094462613)) (node (lf 99740291179273090748661770) (lf 9371927886321861476428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 7453277316283856453644) (lf 132507192058063) (lf 132507192058063)) (lf 1080947482513244184)) (node (node (lf 87046201075363972919787536) (lf 1117012562409111580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 132505178595533) (lf 8855491115348650704982) (lf 132505178595533) (lf 132505178595533)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935)) (lf 125353654517818))) (node (node (node (lf 106507) (lf 1008926172627337306) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 116553870213178) (lf 4362477615) (lf 4362477615)) (node (lf 69825498701911) (lf 6493884492663606050824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260741) (lf 6494001601647080685604) (lf 3260741) (lf 3260741))) (node (node (lf 10134659219) (lf 9371765728147973521432) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047604256) (lf 1026938369496236096) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 991335) (lf 5534689831825006821388) (lf 991335) (lf 991335)) (node (lf 3457393) (lf 1071957878195994672) (lf 3457393) (lf 3457393))) (node (node (lf 85231410240267290920763402) (lf 1080963973643681820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 6125012668180596998164) (lf 7583965233) (lf 7583965233)) (lf 116557292929052)) (node (node (lf 15369281699) (lf 1117021358502264860) (lf 15369281699) (lf 15369281699)) (node (lf 102762974726248130400632900) (lf 9150666044325327929434) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211535) (lf 101165136805910) (lf 3211535) (lf 3211535)) (lf 116553870213131)))) (node (node (node (node (lf 1138823) (lf 136348502523968) (lf 1138823) (lf 1138823)) (node (lf 401417) (lf 1116992771199598646) (lf 401417) (lf 401417)) (node (lf 122060220711062) (lf 9150666049822886068324) (lf 122060220711062) (lf 122060220711062)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315))) (node (node (lf 385035) (lf 1035953267949748324) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1080981565829988410) (lf 1499191) (lf 1499191)) (node (lf 9371954918371161129118) (lf 828747002958528520) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342673) (lf 7453277330577507614758) (lf 3342673) (lf 3342673))) (node (node (lf 1237015) (lf 8412634115505134338072) (lf 1237015) (lf 1237015)) (node (lf 15369674949) (lf 1117018059967332416) (lf 15369674949) (lf 15369674949)) (node (lf 7584194667) (lf 8781325796003048243212) (lf 7584194667) (lf 7584194667)) (node (lf 3473789) (lf 936859785516154954) (lf 3473789) (lf 3473789))) (node (node (lf 4228128799) (lf 131948912050204) (lf 4228128799) (lf 4228128799)) (node (lf 5436465227) (lf 8634103163766457532500) (lf 5436465227) (lf 5436465227)) (node (lf 2040023) (lf 7453250299084138692628) (lf 2040023) (lf 2040023)) (lf 100064886784054))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 4630618117) (lf 4630618117)) (node (lf 3288637453) (lf 8412679167994082541622) (lf 3288637453) (lf 3288637453)) (node (lf 51133398212635) (lf 720652914447876108) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309863) (lf 8191210137324945391642) (lf 3309863) (lf 3309863))) (node (node (lf 1695903) (lf 1144040757645852683) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 1053968763756265530) (lf 16711622839) (lf 16711622839)) (node (lf 123709957996704) (lf 6494001586253917896712) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473755) (lf 891803991590617126) (lf 3473755) (lf 3473755))) (node (node (lf 48929945346069) (lf 8265123213309972791320) (lf 48929945346069) (lf 48929945346069)) (node (lf 14027366537) (lf 8855392030659290234956) (lf 14027366537) (lf 14027366537)) (node (lf 69826438324327) (lf 7010501415318493364236) (lf 69826438324327) (lf 69826438324327)) (node (lf 83571943882776) (lf 909835982286176326) (lf 83571943882776) (lf 83571943882776))) (node (node (lf 14966579351) (lf 1053958868151468060) (lf 14966579351) (lf 14966579351)) (node (lf 16040714443) (lf 8486511197877514797142) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 5903651740395191353366) (lf 893021) (lf 893021)) (lf 1116992772475125814))) (node (node (node (lf 319495) (lf 1008923970718318599) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 6241869901) (lf 855780694075883568) (lf 6241869901) (lf 6241869901)) (node (lf 3522875) (lf 792721501253402656) (lf 3522875) (lf 3522875))) (node (node (lf 11879456909) (lf 1026904284635299864) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 1144026463994478656) (lf 69823350956087) (lf 69823350956087)) (node (lf 6912794663) (lf 855785093397463048) (lf 6912794663) (lf 6912794663)) (node (lf 3457381) (lf 7453340383171314171946) (lf 3457381) (lf 3457381))) (node (node (lf 88520954912905) (lf 9371981900930087698456) (lf 88520954912905) (lf 88520954912905)) (node (lf 129207314784459) (lf 9150593979034708475980) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994831) (lf 936849886958714892) (lf 131407411994831) (lf 131407411994831)) (lf 1143997877296545816)) (node (node (lf 1008894837821472912) (lf 1080987063388209180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16174948557) (lf 9372062999808240975958) (lf 16174948557) (lf 16174948557)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567)) (lf 131948912001035))) (node (node (node (lf 1155211) (lf 1080983766665396314) (lf 1155211) (lf 1155211)) (node (lf 7583834161) (lf 125351036977210) (lf 7583834161) (lf 7583834161)) (node (lf 105784551419033653416149022) (lf 6124985639985762959368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 6494019616045590200356) (lf 3227975) (lf 3227975))) (node (node (lf 1220629) (lf 963853888912834584) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 1144031961552699456) (lf 5033730115) (lf 5033730115)) (node (lf 991345) (lf 6124985642184786214924) (lf 991345) (lf 991345)) (node (lf 3424627) (lf 8781505959779352690736) (lf 3424627) (lf 3424627))) (node (node (lf 86871821664394) (lf 112155286781980) (lf 86871821664394) (lf 86871821664394)) (node (lf 59928551661581) (lf 8486466160781729382484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175186096) (lf 7453178241490100633620) (lf 16175186096) (lf 16175186096)) (lf 125353386082332)) (node (node (lf 6912663591) (lf 954863182198292534) (lf 6912663591) (lf 6912663591)) (node (lf 1745092) (lf 8855464099248444571744) (lf 1745092) (lf 1745092)) (node (lf 3326223) (lf 7674701301061115166742) (lf 3326223) (lf 3326223)) (lf 117657073008704))))))
set_option maxRecDepth 524288 in
private def p28855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc35a46378dde18da339c7150ce5170639185c08e3f1c842e047198e32170238bc7170b811c7638f85c08e071c742e045938e06164a380c7010b253fae07a805d1fd505de0cd8176a0f3036c0238fe8a047019c81145cb8b6e172a809c06320253ec60418fb09f67020c7d94fad81063eb21b3c08506cd025603f80948407019c1014369810a0da21b6c08506d9082e033820a840f019c103420580ce0812104c067041108a604182288457020c115422d810608b27b4c0831ed108be041822e825f0194097413580ca04d209bc065026d024603f8090812701fc049413380ca04ca098c065026105fe040817e830702040c1507780ca06c40ad812e8c7b06c403281530c7905de03c80f3030e05da324c6f90c9136360d881dc811f01fc0474d399a7206240c38d0c9a7334e40c58d8c9f1b12dc7c6507580a241ce03f80dd011d0cde0348336a0e3115c24f506f8a9e174a836cea9054237ca346c6610d193ea60258fa880e70124039506b87be0e4a30dc7130c3541a6078813b0245419e0178324a0cb02040dd905ea0c706c40614f6b83da07ea320c64104491bee0418f6a8bf72a0c59782e11439110e221843f0df502962fd80a49f0f012c7c3506181da0ed4061505f81da0edc061496992d20b7c4be407382aa01ca303c6ef0c0d074617881d0a0bb01ec805505b8cf6178a82cd02903ad415e180904aa0ab19f4344c7150d113fc6041825f01850dae042836a8cff171424245f9814a3fc409245f5814a17d42fc87130e0a178c33f806d000a0ca21b7c08506dd414e03382610185403680681d6a0a3069403c80f50542402a827c695079d17fe2ff80a4a09b016c0a08124a097142c1ac504989563dea823c5e70d3141162fa80a48dfb1c6c37e8592a087016c01d806ca08312ac1e8503f85b2280a118c083046140f6132856c8ceb1c1433a46858cc21a122fbc5f701493dee05283d11ef617d281dc2650af940e601b805b019e061c03690378c06041a81ad02505f13fb60f68feca067179c2f8503188e2300a37bc0670ded40be13d82f8a05b0b64179502b8e52196638d8658a053183c31a50278d3e19842f9500380fe037c80150258e16199a811c261040540862e087090e361c627fac0ab016e3fd237bc2610ded407e39486bb8e361aea80ec28305e53f3e151821505e5195e32b87271f9d1c2e386870a8bfb17f4052501b8d5e1b5c39646a38e361a8a80cc2f30bc3178432b45cb88ee172a80bc29105c20b3280ac0dd1fad1c9639387251f81180e30187150bc9404e071815900e540461dc80c2a01f036c7ff4fe781c60772320c0a51fce190231dc7050c75403631a85e78e0a179a805c05d014a3fc40954f6d8e4e195a2f7c7150bdd1bee2c985c11eda1bea804c595200f3f04802c5c11eda1c92801c051011d400638a86408bdb066c0c480a5011a17d438985ec9fff01fc023808e8baf1a1405285d70bfd3ff62fc80a49ff7029419585f91ff31c1433f4ff7860210441984ff5809201ca7f9c0850766030a7f7cfef0149183e382860e9fe3183c38285f89fdf17ec7ce81229faf01fc7eb460b8e26182a7ecc0a51fb2178a7f6c26d00ce0aac10146218dde18827f5c1a302453fa603180728c3b1c5430e423183de08c233dc7130cf53f9e38a85f69fcb18c40e94181810206027f1c0ab050918f607b812e8c231844377863c9fc3182c38985e29fbf07440838fdd8c663e5e38a86028c7f02147cb45d58baa18fa7edc7290dcb1c6c3724185810203ec0c24fd98e2617d27ebc04f011d3f56033826d0def07b410145db8bb61bda7e9c31f07fd0ba6040818485cf0ba405e82e68cab0c6c1ff45df8bbe19527e8c467039212c27e7c66305e93f360ba81909f733ee432b4fcb818212827e1c5c109663f0c38c4fc98cd60bd22f0c5e10cc53f1e17a82a51f8b198c327c7270c9d3f0e38d86d09f8316dc2e54fbf82420a9237fc6ff0b251ae631486a58e1a1a9230bc6b90e4e18922eec5dd0c2d3ef636086d70cb91a863508fbb8e4e1ae27dcc7270e0d3ede07482848bb3176432982a49f6b111c2c986bd0e1a1bfa7d9c26904513ec6133822a9f5f12bc385870d0da53eb60f782289f57106407e4fa980c603940394f79860e3de27d3c08507760c1c1b74fa5968213f459c4fa389ee2b027d0c3c1037e106424d4f9f8d023e7637786109f3706d47c585a5093d3e662e086dd0e1a1c727cbc3bd06dd3e56034859d0b3e0cda7c9c0e3036205640ee4f918afa16141328f8f878a030a7c6c3b71f1706d424d4f8981c606c40ac81de9f0f038c031816500e51b1638986c49f0b054c07b811c83cf02a405b81e283c3079c05581e09f0702f40f14f8181d20a327bfc3cd1efb19ec7bdc7130d293de604283bb06cd3dde19c841e893b02141828f768933127405f84989eef0e2c1d983669eeb170417987190e3619927b9c1f903ee00ca2d9c4330b653dc622f85bb06a6148c2228f6f8b821ae47b6c7270e2d3dae135822c9ed307c411446db8e361b6a7b3c2431ecb170432486f90e3d3d8e2dd845f06a6112a7b0c45b088d0f661ec83e701853d7e3838f5d8e4e1c927adc595085616ca5e0cf5b172e108c5e04f5b884e10b45c04f598b2a16ca7abc5bd05220b541654f5588b616ec23883f108890e06294846507013d4e13f852b0485) (ReplayFast.packedGroup 6 0xe0a35ed109109a1af42199116831f063c3c246bda212213403b86bd10f644c423784ab07fe114c228913321da34f2899c0f900ae0e3c04880ab02fd44c6884884d1eb21c3c36a87851fa2445a35ec44d117e01e403e84730d7a1122897c30907fd44a62398448a23322c42928512a2171a941fc510981fe01e403b90fd0e12189c881c1950f0943f62168f588da7440c36946c388ce442a226c44d0d7e1924361912b11691b0e89788b12212222c894887b09161134361865f00f201ec87e91190ba544be884888b225221ec245844d0d86197c03c807b224220dc897911920dd44be45a8529225d44a689488b5089a1afc324912b8a5644aa897c44d0d7e1924895c07700f609f41225129a2524424445912b106e44b61f1857ca25711342dd845f0b3622ec2ca85311edd44a62a788b121fb113435f86e90a4a43f288cc2d32231449e0dc817ea1f7117487d51259eb2409417a510187c612e2226d10911161134880911f87ca12e2882c3c7038612f2880d109111611348829101223e21ec8909113106d448e13f8244a2430d7c228444d80f201f4237848b091e21ec43483f10899447e2308784a2330b3c3ec5101916216fc2d2859b10d222ec88c884d08463d6438486590dca4402889c46d0f09441645a91091116444c43d848b223221342cc9105106e14a4884888b223e16f43ec511f80f201f403b871f0c5a1a4c1c283c70f0a12f488ec1c30325446e2119115a0423d62882d119109a4424445848b116a14ac22885a50b3621a445d8423220a445288cc8b50b3622ec27c8fd31139445e08c8750a22b16541af88b10b724404374871ca20301f403d85130b1e44043ec511380f201f422583f10b4a21a2888c52f1139443e7b68624a21b0b443ec510b80f201dc88351098b4a21a42cd88bb084e169c3d8807b10263d6438486591eae1f62883c1cd03251af688186bca20b196c881c70b1eb1440603c807b05a143f603e807b0a66153c87e50ff898a144a87ec511116143ee1f7844a9c7f014c0484dc586d60dbc182839a9b87370c0d190fa9b8737146e181ab1c7d37160d481a5035a3712843c0eb210d43ee0d381a51c053bf62f7867c9c7b06b40d58de49bd73bf40d48dea8e2b017420887151f3e04aa6d8d05b00d9358e71e8db10316358a87cc047012143de0db90f581f605fa879c57109b6151a878c1a90542048a877c48708a143b607c90eb835e05fa874c4510301439e0d881e4a1bb02f486e50db84ca436a872c02f09c60cda871c13921c303a40ee50df817a077286ec0ed21b715ec14650d9891e12e2320c07b04aa0b1c320506da0da3c4a7f1c0bd1fc5435e1e08336a1ab0e8c36b50d381be3f5a868c065037a030a867c03500d9433625b81e4a19701b4819d0330119432634f83d0a18f3f1417950c58a3a1e1a861c0e502c5430600c8fe8a12706f41319092a17f153c28d41638092058a85ec15d1f5142ee1328284a0c7019483150b984ae3ff201cc03900d942de1d286d6a16b098c0e0905ea16707047c750b1895a0f32857c2fd065115462a880c2a15b098c14250ab81ee04da854c1d3011a17bc31950a788d2170284bc3c5212d3e3e1388f8ea14b18142f850978ba2425a84ed09d020d428e0798106a1430de4046509f895a074a814c4a9081a074c8148124a13b182c300509b882204aa7f2c6d71fc9413e36b904ea133197c2c9509784e215aa84ac3f50211058e0b18fe8a1270ab4172509186060cda847c46d20a1423620484d9066d422e0258fe8a1130bf41955087896e078a842c3b5066d420e07b812ea1030f942c2507f8786030a83ec3df0b0941ee34a83cc9f333e6426750698bce01b2830c5df0b25415e0708391012141462e0904d8cda0bd2825c1a70dad4116071904182be40e60248fe8a02f1c7c36a84aea0131a4c38f500780a2023a7fbc0dd03b93d862db90068bdb03242f6472781a60f32391c3a320811c8603e904a8e3701f482b467f876219fa38cc25920a11c561d48ff68e2703cc81c470d8b6e4022382c19d20d11bfe03490608df3067482646f38b7a405a036c05b00d914462dc85108a2716e4289450f8b72143a286c5b90a1911362dd844c889316ec22444458b761112267c597099d05e603c817882f701e40bd432d80c20cb2195c06106550d5e03e835686530184194433180c20cc2197c061065d080602f820082570174095412580ba0492093c05d024d04a602e812882470174091435580fa0d52046c07701190e061e5838087fb16641fe43fb8b320fea1fcc59907f1089603d822486b301f41ac45c78b6e171a165c5bd0595112e2dd844a888f16ec22346f18b763d82168c5bd05a10b3e2de82ce859b16f416643f78b320fda2e4c5b70b9101ce03280728ddf1c3437f46ad8e1a1ab2329c70d0ca51b7638686dc8dd71c6c38c468f8e361a3a323c71b0c8d189e38d86268dc31c1437046b38e0a1aca302c7050c091b5e38990448d0f1c4c375466f8e261a1a336c66f0cd9197e337865e8c9b19bc326462f8cde18ba30cc66f0c311b5636b86d48d831b5c36046af8dae1aba354c6d70d511a4e36b86928c5b1b5c31646e98df21ba2348c6f90d211b7e37c86de8dc71c9c37146618cc21bca367c6610d9d1ade33086b68d3f198434f46798cc219e2366c6cd0de11b2e37786ca8d6b)) (q (ReplayFast.packedGroup 6 0x1ed616a82e110511e8616a87a08f4b40142e447678a3a20e2249c0850102124c22c4733810a020c85f46fd8b7a456a32dc07f010211f637e87b4832345bc0c8847d0cb51bf68b48d8b031634da32dd1630ef61ea4148811f016602c403f82e510060b547e382a522d20b34283c6590ca111f60588027026e06442009163016601fc04082e508fa1d9c3cf81750b4a1f1416c8d7d1a52063470c90771c6911f601380b1025e04e409b847d05aa0b843d2447d823e141c0ba84610522021403f8075010602046b182cd1afa38bc694865b0cba00f40c686530d823f1c70c82a90ff21ccc7c9825307de169465084471052031c03683a908fa3f62283c2910b2a16f404280830ef21dc41f7845d05aa0a9432886590dfa1bac7ab8507218917662ec872a8f6b45ac70c45df854a3d642ef8710832302c405982e5032110fe354870f1eb106468b79173087e064404280830a4a14743da443f804e02c4097815722c6047c21f817522da06423d2c5a5105106460588027032204ba21fc771052216542de808500fe020c04082d51c6a0a9476b8d5d1e26194c21f823d0e05064608c80b1004e04dc8b791730c7a04bc0ab80ff0b2a458c2de91610ece1e943cf846102ea0fbc38f862d0d82064422381cd08de12ec3d651618b2a16f408f829122c21de43b8845d05aa176438151618b2a16f48b084610ff20fbc8ba9165221545d62d284bb105211bc170870ca2e718f401380b1025e055c09b87a90ef64584401517188e6111a8b7c0850102115a8b6c07f01060204693823d1c59211e423842d10ed45963fc842d10113f1e14882d51f8d458e3b5916522c5442e88587028d1f1a3c1fb5165804e02c4097815702b61e6c09b80b300fe020417287c922ca16943f682df22d245ae6be818d1a5145a60c381891a0d45963e4807f010216943f682df22c9459e0c58d3ca2cb34dc70c818b1b15458e3e4879b004e02c409b80b305ca45843e4879b0162009c09b80b305ca01fc040863d0b4a1fb416f8e351aba062c6d5516180fe458c8b08d5d0312398a8b1c0811c6a458616a82df0b4a1fb28afc26703e208128aec26122a9456e29282230e2e3db416551598d761b44258515780f609342fe515583da08128a9c0ed07d545461d5830109c20cc28a7c4e1065d453607a85f8a297114c1b7514980fa0ea436b5147894e120a8a2c0e90366030a8a1c0e9228306d4061513f84be3eb2845c0e321151c963928706a21b0194886513d898a133a895c59f058944762ca9114a22f09fc7ba4db19b620ca2889cd11028a33da80fd01f088d444621c86b70bd54436034841e9c0f381c26e8ddaa21300d41ba808ca1fb11041aa509589ce082a772c50b06ad22fe13682e491771b5438f48b580864252458c08304d2030a44ec26d0405222e1fa84348c070fd4301806c90d303c407a8cf88c07180c084484d815a0b922fcc05d0bf120de1d784db0655204e0db80fb026d1e160dc826905c90a3e06f8090850f0a3c05682868ea3088c29b8ee48e6b0fb421083f88db311dc2e584b10c971b543964627828e33a2226c5370b91063e0c78627116218b403b878500f2064c0e1844d111644dc26088b507ba14a441b4627831e1a4c31688b10f0a01e403e80770326070c226888b09820f1c1ee8385106d11363168734831f2274426872d0c96222c39a862f0db21e140c788bb089a22fc2da859f10d211dc2e584210c4e3f443a84627831e22ec22688bf0582189a39ac8130f09192e325873500ea44ac45a8f919f2244da409c6c31025227644e8fd3222143be18d8406913b22c422688bf0b6e1c7c32e889c91631e14235846d21fa213244ec07900f61624886487b84d63eb23d8c0e101211a3e354871e8c4f44243d8444986be43ba0c7c18f09fa22720c7c18f223a1c2435d868f1116444c41b913d0e0e3d74313844d117e16542db807900fa01dc37587850a5614940c988b51162070c1f184bd08de171c224853310f60d7c88b513d8f0a11ac898884ca26b0b641675113a2264474384844d117e16542db85310dd51a3e347911986121342347c07d223a1c2435d8079031e44e442690fb10f6118c21687071eba1b94351844d117e01ec1fb858d0d1e20dc88c835f08a244d428b513b8a66171a347c18f223a1c243479139109a118c03e80770a620e1a288c5250e2e1b8c288511da23a222c0c78f59085a44e4426511d831e440c41b9139109a11a488e8784a2730c7c203511da20644727c8d08107ca03a425c81b51f21447641b844d117e16542db9139223a18b4298871ea27344dc27f88b4a26f0f9426051358a6611bc2e3511d80f201dc88e51338e3a1ba428951318646101a881c31d09a1063e0c79103109a11ac3c25103831e1e1423690fd8caa20da3ecc0f902fd063e07f807900ee063c88146bd87c613020c7c6251eda01e403d818f10f601f47dd844b0b2244320c7c18f01fe113445f85950b6e1c7c31686bc831f063c44580ff0fb2114c87680ff00f201dc25e8785032a18ac324912b116a0f8c29888368fb3113445f846f21fa1ca47e087d905b2204a88bc5250a2e22c2884c2df1025063e07f818f0e1243f631386bd80f201dc881418f831e43f442643838c5a1c7a0c7c18f0f0a072488b418f8d7a03fc03c8077031e01f403b862b0d2219541ff88370612) (ReplayFast.packedGroup 6 0x16e429084c5226544562139114a2ff11ac8bf518188da4602814c1a1205119060d286408217010c085514b877e452a8c8c0d32329358e17f91909a6f358c69b51478746451a38ac1ab0e2943ce1d790f2a1cb0f0c87251b581d2078a70ec5211c393e3e03f8f8ea32f03cc8da518b84c2465a8a7c1a7231545161d7914ea1430334850512984c6451271ec45b225137ae71e8dea8e47035c391472187561c8238dc3a70e3519fe0d6867e8e27051c38951db873e476a8ecc1bb23b148060dd8efca36f00f48db51898362462289ec521227942561379094a3ff0b7c7e0473588c61cd2843c1b5210d1c1602e87048b6716542d951fd84d23eb28b6c5bd22d93da61338f68a3f70f148fcc26b018547de0f68202a3eb3d9412251f38c8e09128f8c2610411042e1fa810a8beb17d4000800f1b6147be0f68206a3db0bf419651eb826a42ac0b851e981c2024a8f3c3bf04d614542b3518783d6461a8b3c6a307f1269e22e89a69c3b0c2c89e49a788d611a44d34d2d9a5a459c70e51e581ca0a327c7c06301b63e3a8f1c4ad07a143e606d90f8a3c3012407b81550239477e0f781faa3bb06ec3ec4fcd88c23f328edc2ff06e60d528a5c51522953ec60f88fb0808b0114266830ea3b30ef4227849ea3af0d7428b42b989d60ae42d48136a3ab098410251d3849e3dee06c85771ef54746029808ea39f1094214842b173147367fc8328a39710b42118860a39304943068f970215471e36884b4a38b171c8e1cf5f1eb1470615082f2917722ec25a51bf8a9a13aa8dec19d01aa17e2696c18d030e34b2795c2f9096a3c8e36a866a9dbb3cac791850b1db946ee0d591b9882204928dbc18d019202328dac03d03160422760c03d01923b028d9c66d05e546c61118f56a35f073425a51ad817202dc172514d817202a414650a58a2a08aa7a3c6811ff23e747fe800b02493ca605c80a905093c6e3c681cd103d3bf622782e88bdb01e42f64ec1831a3b0264dc35f0a2d31ee180835498e7068c8a64c7198e231f4637818918f531c66388c730316326a638c18d030e31c2760c08d214a0422739c03b00da0c3c33985e49bf33bf40464ddf87da0fda6e6c06900c60d2267ac28305f132c63fd828310d90b068d682c09933019c0328063199237740a08e50858332c40338ec50582085c64c4cb1858232c464c806500ce085c6ef4cf18f5607fc4444cb18582103c64c806700d2085c7604c9980d201940318cf51932103c67842c180ca01a420f8df9017202dc430859b1e3637343fd8cb10e920b041768f470f4d32c605b80a900c604e40e781e5196137360328069083e166c43988611bf202e405b87fb1ce637343a482c105da1e9c16f8e029b9b02dc05480650272073c0f28dcc9ce70194034841f0ff637e443080b701520b0c0f28749039e05147394f1b80ca01a420f8873017202dc03380631d8a332c6ef81450e920b043fd82ed0f4e0b7c75c4df9a35a0194034841f00ce3ca478d8df91d5e103c2ce85a110ce07fc3d351ad817602dc2cf859b094146ae6718143192146a609d8c909b1336240a081471ad936266c4813d1b91469e100861102553d1e032806319320a846754ec99e8e3b0426d8ec89e8f137c26e8f46a34b02e405b806700ca0bac15d51a385be3f048d0c2f3233f19b4397519d85aa1cfa8cdd19b194e0854654519b842e087c7264c819902085c6ca51998426083c7424023802a008c0fd51979fd2006c10151958bd21a04194800500d9464e7e282f4a3230e7c1b98355061a19d4345516b810a020c299850b22d5463e1828366a31b03cc0c58178a31711040bd518982a604c28c3c253040146160d4812a8d7f1ba435f4fb588c216ec14881751f69185e30b8192a2ff022c8bf5085868e42141a55183836622c243dc51d10f6145a8c0c53101161c743488388a013116c239844487031194804838086430c5c1908032a2ff065c35c83faa0cf0064833517d8a5e07d413d8248a2f70b7c17a517980a602528bbce911d52142c758517589ea22f28b9c31f068d45b62db85b90fda1ccc3ee516b8a361f728b4c08500fe0e5a8b2c085010614728b1c46b020620a28b0c23f1a91124e2918492a2b700a410150c5917612c285fc3dd09811c0638086a907ed41de23491149f8f0d4c7aa47678a621d9a789c46f0e1938be29985c89c3315342bf4d7b9b1235ec0c48d049b7f1b4c258465b88da118441741918f8a196c16381909b3b021404185250a3a1f726c3c5490d9a17f26becd83031233f26bcc4f709fa227a0c8c07f0102064432d4d6780fe020c6a3818b1b39358e11c82331aa534de69f82351d0d34a6042807f07c60e5a68bc0850102122c22a47c581061f1468b81890316361a68bc7c500fe020c68081871a651d9e04280830a4a1d9a650c353088920a61f6842507f1124e262822306a6144a0c8cca10542359c6df818d1a2d056e414819122c6009c058812f026e02cc1728d290926056c16187908927167c3c88291010a0204249865f059a05d422b8882892702043978493110605d471a4493810a0204249845911ae11bc7e04d29804e02c409b859f0f7d056e0ad81570cb520a60c89163004e02c409b859f1051328603f80811c2635dc0c68d2290531efc16a88228f8b01fc04180811a4a38540c68d788f6b1ed43e282d90f3d))) (q (q (ReplayFast.packedGroup 6 0x2aa218cc31908054cbe2a6851895b314c42928ad8a2c308849834e819d9645847404edb9db63bd411a8d609d074bb42c04d379a6e3b346a5823f1d0535ce0428d72a65b0b64166532b876e1282994c0a701660a12116c25f045941c68388454a62b030498a532784be099428c532589a61534991d13f0a314c8612f8228a63f088c165531d836e04c298dceef1aba08fc7455319a5ee42b298bd2ed21754c560578284a14300fc850531383de08ba985c1b701f604ba6b9c3050065321e9858d91190e05046b95311824a002c36b530f81e20492986c1ff054d4c2e9858c97028e372a985c13b027a32ba984c3d1020e3e5c34b53078a661462982c26d04094c0e56782d514e54c0616c82f4a5ff145c28e81ef25e94bf61118246927f24fc6da52efa5c64bba8ccc5310491336666c8cb7233239e297dc27b04814be657782d9152d4bde05680ab05d54bd628e85530451415e0299056a5e706fc0b752ed815a02bc2b64cd9a5da3362978c26f04094bbe54282e1143d398e78a84ad1cc54bb610c820d198140ae2e485c724360b64502847314050b3e16c902b059d280616c82df14014bae21689fe949f2a9c7ab8a4e927f24fc70052e99e2e3bd41788e66a5cf0b64165494585aa242a49fc13d19d124c6498893f08f624ca49ec94508e224f266cce99233233622fac0610be94b9653b82e114214b8e16f82d914194b86329872aa5bf06d425052dd83660baa96dd2d71d32085c66c52d989ee2222566c4f7102129c653882d515994b5e10a92d5843e330283bc595084641da012c015004a018c0348325068d4b4e12f8288a5a3099414452cf83861302966c3c106914b2e215892a9b8b2ec44b2842517b50d6e1cb8dc506b618fa94fc3ef08ba4a7a912c349244a3fa2964c1a923a54b1e1f28348a58b0b7c1794af387de0fb4579529fa53e1c5a80dd01b0b8d4b0e8cf85c8a5831ca42e452bf87de0fc45c14f63928e10ac5de46bf8d7e3d8a95dc42725754af61848346a57710cc49a52b9884e2df288ac595222941ae18d906a978b108c5e252b7824247fc80dd01b0829470e8e185caa56b04e416252b3866a0d02958c6470cc91b762cb85b90db94abe21884231265495e16f853724ad456605286cb08fd407e1f8847b203e3f027aac45b085245647aa439986120e6293bc52524ed24c6239847712614ab6262850e87c30ef424d43d587aa0f8283fc6bf0a191c0e034907e8dbb1b7438152ab81fe0ff25b1c52516c54aa605784a0a54f3d647af85c8a54b3d7471752a3827612c292ac1cf24aa1702950cf970cf94a7e7dd8446a53b09ec8d1529b8dd61ca42e352998b6e16e46195297877a0da294ac5b90dd54a4e2ad83db0af94a4619a8348a50f07bc943528f86ea15e2946c1cf05f13ebe7d78f58967b14c42928b3ca2e30fbc8b84b5d8a4a14c45ae528b84f60bca944c7111eb14a1e12f822aa50b04247ee81d2a5070c141b44b758a4a14c45ba4b718a4a2dc293cc52524f14a06292853116e549fe8d085c8a4fb486c16f91a0a4f71bac33282f8a4f314ac6174fd188ee3f425b8c52b0a622dc293bc52b0a5e30624f3c52f13cd49d61f88444a44711cc9114d1982423462939c2df0b9549c69388be508c22782938c45b08ce275a937c47b177949b60459106a4d711944ed4fc98c5a3f22934d269136211944f0526988da119c5af4b5996b2119423389aa96b32d6423689d8a4cf016402a8404a4cb0b7c7ba524184f63dd25c3cb8708b611844dc4b87970e119c4db4fdba4823f6c92f52638a5e1baa350c45d0d412eee1f783ed1775273e23589ce8d430c2c350522f8d9a1a0a1b5d22f06d54986296830b0d1d273e22e8463139d497e29f85c6a31703948c5525d88ee171a92dc4690e3949662318972a49314cc924503ba076161292bd1a1243540f681e8584a4ab19b4817468f8b321a3a929c0df0b0118661f184bc829f04843558619029d49461ef857ca49f14cc2be524da45e0da2925c051012949261398580a48f134c27585810b561bda922c1f309a5490e211842d177948be06080af245d4906264853f0a1948fe0768284a47b0f942be4e1d8116091a36ec6dd1c3948ee1e3858496c714bc2988b62a45f0a1491749a99eca091a1c3c08b0e3e1a4c1c349a5935248ec4d28465137148ee233846d166d26a6234846308d626a291cc051012148de4e1846d168148d60e69050870b0f1c1c2523385be4142918c1cd206948be1d983bf0b0548b61d98368a45730042108bcaa45311dc8625227860e0eec1b45225868201341a4504da09a1cba518ca3105be2e3a4e3c423138d35966b285771ab5192e0e681c7128d12be32584aea407480c4cc522388ee2eda910c1cd243f0b5489242d19f7a0b42791cf2305f143fe37490fe87c30f840615035a06a3d6287fc52121fd486e16f85c8a1f70efc135921a9edf3dbc87d521d860a134290dc22b00620dba0c2c1b70309486636a84b4a42f0e0c0cb500987de4022350c3ef0d4243ea90ac4fd13311a8635083f6a42711ec5df52118a422c328f5d1eb02dd1c963928f58a133132484c46ef85b22a7a373c6ef0dce144a907c2d9157548361ee84b8a4170f7c18e8344a41314e42e45207835e030a902c5270b81480e0e48912a267165c8994923884e248a8cac1af03c540ae81585c8a267) (ReplayFast.packedGroup 6 0x31d403080b1014e01d49ab86811ff23e747fe8125019204e40ee8ca6890b020464e81a3010a331c18083a70822110424291cd0d9132560ad80b30052082c05a80830a0615b464a8ce71b0a137c3d988c105c21f6a6c2ccbd0a163332673ccd30a1633b264ac0b30052082c0428ce7192a331c6c282a10f6532b605980b10b4632b42d582ee8d170c041d383770d154f860c481d28d170d549ef868a995b16746564ffb80c203347fd53df9ff20caa8d9c685273d33ce05a80b10b3e128a656c5a311ae33cc8d988ab09f6233496388990fce02c405382bd0eba079441181cf05b232b28d9c5a311ae02d405980b1003e029c3df915b09d614cc41182df2436330c3978215236533ce2d188d70fce208c16c8cde99df230c11187e0911b02cc05882e48ea71d4c2ce85a30102328c0418cd50fce2234672c2c719c9223605980b105d51d4e3a9888d198b13c4455489fa2de220a446c59b016a02cc01491650b4215b4105886b99e613746624753917a16d4677889f09f622dc1a4859f07ca21ac161888d08521d4a9eec3df063a0e6c26b900320f94f6e2dc852308da1baa4c0d3db130a118c4c053db88ce11ac548538788ae4e1c22853d995ca119c4c84805900a119c3b653d79386118c4f053d588ce118c4dd52c385b24b0c98053d388ce1baa9e8c2710a314f3e0788126a79b19ec35853cba45e0cba82dd05b26ad4f261d08f7f26ad37e6066935706ea37e29e3c1a9261d4f160699042a7870b6438653c1972610cc49453bf885a10c44a453bda68e15f29ddc3e90b094d461f3894d83b6130249ec04326a124c6498893d12994ee62db82e10f494ede9b991f10afd4ed607c9200a7670b549d8c5bd1ee94ebe22b91dd08a14eb60278094a7570c8c1ff5347878a4d1a9d4c3c5077a145a44ac1ff11294e8e29891b6a50b03c40ce92849c2f0b8414882ca99430fc4650450f8a6e143a693d3a31c2e349a9d3c0f908a54e962a68516a747063469353a1831a061c6914a81964e2a041708a1a913b07b415a889c9b63103c6d8539f833e035c2ff539d83fe221a9cdcf5705aa4062742ce850436084474c4e859d0a085473c5399a33e45ea761c4b901d612ea75ec59908d61baa377cafb0dde2f726c2cd851d7a136c7614d8589be13747a04d779aee33fa6c0cd111b0206246c84d779aee06246c24d279a6a061c6934e178316385a9cbd397182713dc27e84ff18254e5e9cb8c1f09ea30529cbc4f109f630a28add15b018546ae8d5814d028237da6e9cdd3029a05046f44dd3a72e323a645cc8b029a374a9cbc14319b9322e65d814319154e5607a8124a72703d40bc5391877a113c8c7538f877a463a9c6c40f08694e2e18083a706554a0e1d99282a7130a441665387837605fa9c2c1bf02694e0e4908b4d024228aa82cc19d20b2048a9c0cea705423c424cdc6790be523864ed88e1039e266a84fc0d7213d07c60f88267040504be07b8ff5025d4dfe8fb804b015a3fa298ec0fb26394df607181e4a6f72ff45ce842d182946861dd8307066d243e90482832341236e23b890f039e073446d490f921e07244c948e791ce2c5c48d81c91345239e47389e3038e2532473c1cf039a239a917d22f0a8d4de61d8854aa6ef122c229415782ae4dd607b8132a6e709bc1045371837a04d29b7c43108d644729b6c39f079d431623390c4a387109c8e1536b8232100a9b4c5b722394d9e1de83668d8f11fc0bc861d0d8d441e1488467220e0b543128f6d05994d9602c8d729f7b3ef4223534988464d247ac5363888238822ecc5d91f814d0601b80f3030e033c0bc934100d901161b98044a6c30cdc01882b1040d4d7e0d5840d261d4d761d690aea6b70e8420790aea6b3038c2605357874e0c04194535581e6066c0bc50cb86ee432a9a9c0fb2401180e01b8602a13706ac84d535185fa4d3e1fa830ca69b153c2bf534b8a9e14626e9c1411ba54b662f4806c8b9717642e548898f56207c160859b0b3e209423b87fa896b118c6ef888909694ab60348065083e1e9a3cbc2d90f2d21ce2d685a710e5472e1a685169c1b019c0328ec505423832678c51506d1226e277874c912b0a44151441387da104a444c309078e0d0a430c75f08ee1d22418c463085a36fa3d5c831112a168440287ab106222542cf8861058202e405b806900ce01942cd859d11360bb467882df1d6610446ec488785220b54151483190624b62424c4691bbd20c6444806900c613f49568887109216a4268920b2396218418488311eb211a49a4c70911231a8c6ef48899112167444a84ff11214cc618483429113224427a8888a55b13f47e988869b6304ec6d84b878a424ab24e7c9cf170d43ee28a90fa9f1f07047c751918b6e4cc2564c5b71591462607b9188888716ec2215069827e41a27f7c05d1fdd14462dc85109e8f01747a3404180820bf426683f5062136c60ce930e8df305048c88f9d0df2004c0018db098e701e463952638b2e498a35cc46107de040c1fc86b91f994d1e1329142a68b122c25e5343839a119c258503da07a15f2671cdaf19c604f46fb53418c3a179299fc46f09754cf616c88e8a677119488a5339835e0ba2981d3031661405e23b9016a66f088c89a53358aa64c9c2c153338446090a8d4c48708a536266c48cab2352320a564c5bd0b722b22998c5bb0b7a)) (q (ReplayFast.packedGroup 6 0xd4c0ba87dc8ba345942868027002e04742e8877b0d161f122e8c50d10ee005c013811d014e021404185d10e721dac3ba878706a6088c6cf8e53028e3fa466b45d18a1a01fc04087c5111a1d142e8884f10721f74081808b02ea33e21cac3df072921de042807f07be0e5a416cd2d1b011de68b7865b8cb602143bd875508be41ac3ba47558eaa11ac2368467105a34a442547558ef211a423187751a521df232dc46708c2196c69488768e97459444747458e961d141a991650ea92236042807f010234e44468e1b031a34aa446c08500fe020469c8d7e90ff007c43f84f910f120d627f887e9047007c27e88348ebb35e400f450d8162029c0ee4381a2ca029c00b8fe901660a2400f808309fe33bc668821f1d95058e01580b589fe229a015c4fd003f208c44f88230f22208c4468823003e1d740b18899039202c405381df010602044608e1504461f9a00fc163104645bc4418899003e11c423988710b4a235a00fc8230056007c0b18c9d016a20fc8b788830b76226428688cd116e0e041a9888c8a1b22648b7888308b614344628733117a235a286c8ab113245bc441845b0a1922ae2cb88ab0b1b046489c450da2de220c1a985230b761c5c7b886e30b1a493c2864381810a0f2c636912f070122f68b78883117a3f4c45548bd8a5a165c2dd808501061bac38b87291f7622f4462913b0a3522f6650925f10e20cd445e4c9d805645a405a801e893f046420040b586724daa015c01f093e168c05a802b0b4a0cda284c3530a4641fc2224395810a01fc18e8394893f45944118163093e02d40588085010241c224fc8c51132235c05a80b11106127c42c84730b6e166404280810f2232743f381751c82142494f4c9d8f22020c0408e31118305d43f34823803e02d40158f948ea309547f74569842e087c6ca4163803e02d40158f9502c615a4694883f01064cbc46287e7044645bc44183530ea21f9c41180b30162021404188d705d60b6476f47518aaa48f22b4c0b3016215a41758d1711061f9c8b288c51046233405980a701060204145827f044638ac0ba87908ad345944628823119a1f9c2b48d1711061d441a9883f220613ec45547519046233405980a7010a020c145827f04463b422b4c8c5119a02d4059808311ae15a416c875082c7007c05a802b066e058c8b283e521b240f245bc51f111b4594462487d8a56445a3dfc22327350e2604583888f373db47ab402985b20b7c3cd401f80521efc2d0801e90bb35f46ba46ed9a5e38440c58d82803f166c00f916f19e5007e042808108aa007c05880b5014e02cc8ad821710fa0bb4042808301021bb470f8e951d2611043e8880305aa1ea2376c01f016202d405380b322b6085c43e815b01020bb46e1805b010a01fc03a86ed1c4e38946918dc11c460ea4063841104aa175c9ab46ed82b602cc05882ed042e007c05a80a722b602143768eb51bb23acc22084110b3e217243ec0b301620bb404180811d2e3ae43768e2890d7085c10f821d1ced1efe3f3879122ca2314014821d043e02cc053808301020a141118e7f1d9638ac14c8d668f67119c2de81cd24f51d4e3f68223118d1a2e3e8822310f9174611187d106a61f2a221d2c703c50bbe0c58d3080530bbc0149329088512161808ffa8887110c8b280830b4223143f38223199e09ec4114443a2ca168488188c5107e4ca422188cd0fce021403f808304fa088c6a38ed106ee0dd4767833f1da5110e268833f0b0900a6994802882c745d44664029911a0bbc8b2808302c600a43df88c510461f9c16a822319a500a61778163016600a4221859d041620543e4848509be1d4c66144438b360bbc0b19165016a02cc2ce856d088615fc2e844438166459405a856d0052082c221886a8ba302cc05a856d116e23043d988b30a6e0b7c67644858106020466a8ce51945110e26f8cc682c732740b1419180fe020c69b416390461efc3f382d50f7e007c05880b5014e02cc8ad9165118a020c0b188bd03fe088c7494163814e007c05880b50166456c8b284eb0a66168c2b4819109a2058c8229081067e3c5c731889885df12142e88c9d115613c445e85970f7e02d405980b1003e029c042807f010602048ad84eb09f614cc4668555265e235c4628521098a0bbc411815b0fce0644971921b0522058c394906d1e223a8c71a8d5d0db60844221868b099d06463df88d7016602c4177815b0fce208c96181c303221e42656ccfd099a342264ec0a7002e3fa464ac2c30b6917462d088ab010613c427d88bd119a4cbc46288ab01061f9c41185d1265209ec0fa82231cfd174600b802903f512162428cad0ba2166c66247538106020465e82c7193912162428cad0ea6168445e4753995a1d4c26f84f1016602c401488af0fae0bac40782d9040a330a242ccad0ea6121466384df199a339c45980b301620bbc64a4ce7810a020c28d4ccd91821ecc299881519970b7c90d872f0cda4a2a663c0b30052082c0588083010232f464e82ef19861bb616387c90f360b7c3f64485816600a410580850106170c2428ccb197a331c6c28ccd074e0c0426d82570a964f7c3764485890a332e26f85d18b3622f2242c0b30052082c242815b1919121605980290416170c2428ccb0ba2339c2078cc899cf020c65e8081193a330c12a81a301ea021466383a700fe) (ReplayFast.packedGroup 6 0x9bc68a805d0496455c36b86cd0c62227c2b9854891430cbc685489f818202f42e185c51a26128425284b719f63444178814303ad19861338d0100f60984681826f1a2a017412580c1017a03641d285750bfe17dc330861d0a8e152428585c30b8a343468984a3087a113c67c8869058e05ea006c1a900ba0a840058ffd201618ec00882008017002c00691a6911f06740cf8cf7056a341a446c3a3209121fe10f8c6e90f3115c251487781ca340c10a821b19fe34147f68cfc90d71a6434a860f2621219603180e50185218e0cf824f0dad213e03d82551ff9212e1098cfe908f085c67f48458426340a420c1a90bad20ee0df81309073102c6884835874a3452419c82319f920be07288238436340a40ccd051f0e083467e4815881e3442407c1651a09202606c857707a1200e1578d0485570aac68247ff87164a0a3fcc0fb224d1fce9a98cf88fdb09442ba80d90742018410f8215043631bc6828cff19fa3e1c7f68cfb1a0e067c3f6883705f6003c18085ff23a6413c686866109560dc48798d130a064a5a3f6c21b19fa087c6378d051f0e33ec10a8cff1fda341c0cf80d904a20e8403086831ff21b347fe90f300f6140c7d88d008fc3084467e90bd1a091f6e0ae8d048f2b16e43ca47d79a4e35ea3e9d20f163d1f465408ac505aa29a23e5ca6316420b5455e47c98f9228641708a7e8f930b7c16c8a0680572a0416f802a8f7715a44a2891a8ad315a447b47b59cce32ac0a28dc88f5f4bbc98147ada5de1ea63d482d909660b7c97547a9a5ca10b43d0ca1705c229f23cfc145029605346b447958b7616f455247878f0e36e41bb8d0e8f0f0de41b98d0c8f030bf441b477d833a103c094477b8742478a3bac4a9177d1dc60788fee8ea301ec3a8476786e61d9c285876b8d2e1a241ab476786e64db23aec0d307a2411c036475589fa2f4a3a9d027079d1d2e2338f2a8dfb17e47a386d180260ca2348c691042e084465b46919cf20874660468b83b212ea2e8c5d118ee085463a45d1842e087c6a04569a67a23aa2aac5551c86085c6524555843a084465344b385b20b7c50244b184c20a1222cc1b503c90d466408569042a31fa16bc35110d60b5c1a8886b19690e5651e8a9905aa2bc21c0caa3148e0b5457f4351843608741088cbe85af085465940b3a64e154c2bf4075839e3c8c258402b85b22822014c29509a5007e25983810fb601d401583810f92029c0598285003e0b5c2dd859509a2168c6ce87ed04f60d449b48f7521020c7c22c80288703029c0598285003e01d401584b322ca0b5c2dd83951032205429284d106120d442aa838121020c7c1f784590d1d0e5600f8075005612cc8b282d70b2a09ec1a885d111660e542d18767118e196e16c93b08ba316ec29285c10c9a491499945559fa61fe2259c4f7003d11662d6850c870b0ce426843818f9216543cf82910b461ed437e402b803e13f40154351887a196a0b1c5951ee900ae03a82d7087a00ac00f859501061f5c3ae932f1142203c1a881630f5e196c3eb82910df9058e041932f11421f5c21e808501020af43c0865b02ea058c71b8e2d0aaa142c71d4163901e1f5c45785ad05b2407c4324075803e058c16b916507020dc403a43818702440c41d428b863a135a03ac43d005604e405980b1014e1e1c14582e502b60e143f080750ee10e168b2801f09fe230a03ac0850106088c03a883b0f760d4c16a8ede85af0b5c8b7801f09fa3f4c43c43518eba007c16c85a309fa22ba16bc0a701660a142e8876705ae45b400f808501021d541a88459070a1dec3b58d170f2a115416c8f1288b3020440187f90fe646a483b87fe870b0b5c1a887550ba21d9c8b6801f0b2a02cc058808501021bac38e87290d22459422c8d1705d61154237868b011612cc3a9870d0b8e0b64299916b070a1602259c07f0106352c6a382f109651a2e3e593c3108112ce03f80831a66421c2c244598ba220bc04587d105ae45b43aa801f0b2a1c7432487171eda00ac03f808322ca1a2c7ab82470f5207cc25943518f420d440f982d70eaa17443b3916d003e165438b8f6d005601fc041845910121d2c3e982231eae1eb4259c2bd1d0111662e882d70eaa1d9c00f835100fe020c22c81cd0fe61dd4045821b1a8d11668b6845886a3174416b875522da1d9c00f85950e3a19243be87a106a2116691d85950dd61b440428081096622ec2378459108d1e868b7877a8efb20cc3a587d30efa022c97e4351839a1fcc3ba8e1c85af007c8b7883480eb088c042807f00ea020c040827f05ae1e8476642d784463b447158de11a8e3b341a881a301ea022416b82d51fdd1e2e14882d50df91e1e8b2802b00fe020c15e838110761e2c677808b1a911746042808108ae21dc881887e8a1b1434211842d10c514364228427109502d61f6842307f100ae015850d016a134a286d1650ba214343c347e1803e13fc3f04787803e13fc3c347dd84461f1613f939a870313fc00f40b58ba20a641c0402b8056174405a801e8f0f1e2c67787c48ba345bc2e847799eb23ee47ab47758f92459411188188ee31dc440c88030fe61d143e445d18ef221dc2e887dd10461dec3b587810eea1e1c11183532265208e411802b10f21f5c450874584461d123eec083265e1d722e8cfd30ba11d16042807f010602040458d4f1a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c67f84e100be03ec67c807904a606947fe85e71ff207a49c2813902ba31b463741e98f0e33fc270805f01f633e403c8253034a17f42ea829f230e080468081e9042a33f489f8d0283b703ec1d883af0756344c6858d0d1f5646820bdcd150f0e33fc02f80fb0042009c00885a90b4616ac09a822502f60e741d883a51a26343c1ec84a082f7140c26c8d1519f2069403c82530bfa029436686210c6e152c2e28d13275204e40d280ef0042009c00880c30946128421e84a503b605ec67d82d903ad089607d8cf9034a1e1c67f805f00f2094c077802f005a08ac68081eb058e17dc1128d050a1605746868c6f0c860294310821302f6340c21e931506dd190e0178021004e00441ce83a506d20f5468745f780f2094c0778643200218842fb817b075e0eac21e8d0b1f4e34323c3c8030f0d0aae68780ed01ce2512129c2ab1a2a094c2728253049632de01682048557094c125802d040609741558d06917b00bc016909509ce16b445e42ab8556094a3c3c02d0405094e67f82591a0e094c680802d1f651dae1d283c71a1a1e1c64e850b05fe1daa65ac1a1111932ce1d283af0756343c6858d0d010a1bfa650c3a504ba3ff2431c6851a1212b42b684171a1601841d0877b05fa4d6c857856f0aea0cac67b84090816345426c8d1323ce425c6808d0700f6067c17888630c62075c09c93850566341220bc4ad082e344c1d18808882f0c1c2568809074a345420b84e3117932762b683c71a1a1e1c1cf83cc98ef0f0c0088265003e219261cc2652021230e10a8d029157033c434c14d00d9203e7a383288e330e9438c425b8022092c128825a8e33067402e856d095a15c443583d084b72194681409f8baa461a022d0431a11004668888c319fe327468780110746344c0e08d07037e33dc15081b519f606ec43487191a160e7c6868307074a34542b684ad028643c482c861518ee1a7c2b783d306e2489c7bc854d092a22f2008cc9d1a1e15b44618cff033230e4022880f19f6027c0088d07037a06e40e08cf710d2344c2558c751a22103481485f9024a096c30a869f0d6e1b3c39183cd086a451c2948ebd2581004664e8d0f0ada011404f880f19f6230c67f805f033209640528637002233dc0df8d13095622342b78c771156075a63bc0ab017a0bc45234011918633fc02f8c9d1a1e15b404f819904b23ff431d82a10402004463a8fee813f3274687856d118633fc03c809f19f206dc0dc81bb19ee341c689800d15471034688480f993a343c2b688c319fe066440781b1035e06cc6378cf719f221a4683807904b20a845518fee8adb034c06b8c76808b136438c8d0b193a343c4618cff017e02f46508c6f103233ec19d8d091a2213742568d150ada1c646858c9d1a1e230c67f805f033201148d084091966029436b86cb0d2a0f341b88f79087a125423f8d1299671c646858307118633fc12c82531a0e34040dc81c12295011664e8d0f118633fc02f8199017a34343c382ff079a1a6434b86950cea1a2436b804506ae094c67e8503046234022b6c07b00fa340468691a10a2a16942b64c6d80da00141954719993a343c1d0871919ee06dc67c80790332230c67f805f036233ec06b81bd1a0e096405286cb1ffa3fe40df8d13017e02f4446856f1a22102c8a3832f228a170c26c856b1a291c666888c9d1a1e0e844618cff081e31b467d880f035e06cc6378cf91a0e034c38c4c6d881e327468783a101ae12b40a18c6d0c2a1a1434f86b7065e1dec651c4f3087132764618cff194231bc40c8cfb1966340c1088d0519fa42f4688833d194633dc68586811f3a31b60a188c319fe1df46368c9c9947328463788c319fe0cf419f8d111a16342426f91ed0816103c6518d129967230c656c21519fd328e0df8cf69943230c4234c9d8542341a640d0a51a1931fe06a80d118ef33ec40c8c6e98db06640de81b9038233dc43491b91a252a061558d06919b0eb454048c3815602f44618cf7119a31b4101801b0fb71f6c7f448c3918631b663688cc92371854342832e918702ac05e82030036230c09c8fe9154631ba461c1f11a0201ec05e82030412017405588cd103233ec48d84e7067a230c68a8d111a1e341c12b83a50ae2035c25690c9273d246e05e8203119a206467d81f11a0201ec0f68cfd041213640cc8d0b1236086c6818d11081e437468780d707420cbc37e868104aa3e746838125037221a248dcd0b017a080c05588cd103233ec0f88d0100f607b410484d90332345446183af04ae341c2d485a31a22103c37e832f01ae1a046878f9d067e049465684d510d2246c5e64c6d815631b263ac1431a2131b645d8d030436341467e804b057a3fa2455cd11015602f409c8aa318de206467d8fe90286006c67b8d05115633fc157820291572a8c637813901563fa402588aa958b102c9ae8483154b1b2c3404aa39a22444c0a681b119f52a06208832e948f0a34681491b8b8a246a4a2c8d718dd246e0dd8d1291af087c68148cd98de02f410e8cfd1a0a0ac48fb48c7853e080a461c1ed04da0a1441948c1902a33da45ec3c3066d22ee07284b0916f03a483148b3873e0bfc1ab48af86020caa40ccd05101e05947c38cfd0436340c158918a901f33fc40c8d03101e3ea4455c21119f9229e19e8d0e913f13643308d0f04ce340403d82611a06) (ReplayFast.packedGroup 6 0x342c0bd8cf701de02642b68c7f1a1e340c155826504be04ac68a8d010c26138404f42678416089467f817b19ee094c077827104d6341c68081a905424172112c0451a1605ec67b8815044a13640bd8cf700ba0adc1308d0318fe094c1338d0100f609b468381a91ffa3fe402288a0844b05ec67b80451a16205415b82611a0631fc0bd8cf704da341c0d482671a0201ec12980ef005a089215bc20b008a342c0bd8cf701de00b465b84d9065e1a047ce8203053e4614540420b808a342c0bd88c083b722ec3f68d02812f00840138011018a15b406183b71a1d002e016800b19fe025c13688c7001633fc04b826d02f633dc0d580451a16104412980ef005a426c30a868503b6402c007833109b20adc10541db805a0f5204bc00b19fe00b4683809703b631fc681826107ab105c26c820483b7341c0228d0b01de05ec67b809721361854342860f001633fc0d5841100ba094c016900b109e003c680833104ce13642fe820b1a2a16b42d385c510e9025e0058cff07aa340c63f829f02f633dc0d5802d040e080c2d4889e801705ec67b800b0542025c683400b842a340c0228d0b03b63454270861102f633dc0d5841104a603bc20b800b2015025e04b8cfb042a340c0228d0b03b63454270861103d233e40bd8cf704a603bc010802700220a7c682878505da34042cd807b0a9603142b680cf0186343c63785f787b647922a5c1ab08224ad42fc4097842a340c0228d0b03b63454270861102f633dc0d5841104a600442fb80970016003414f854a8bef085468180451a16076c68a84e10c2205ec67b80110c8617dc20b4611808a342c0bd8cf701de097c1318d011a0e0a84308909a8c87011468582151a0605ec67b81ab0822094c077801121c617e20edc2151a0605ec67b81ab008a342c208825301de004413281db0bfa402c2fbc29f0bed17f6016807b00fa320468045f78542152e1728d06882f0114685817b19ee03bc0108027002203142b680c31a1e0edc1d98d130e2a34320f4c17b02e603f2022c17b19ee07a420b8cff0542341c0228c6f053e004417282631089105e0228c6f03d20a7c016902311ad011602284d903d20a7c0bd8cf7005a206467d819d0a96341c1508cff04060cd420b454b808a00840138011066621dc061826304da32b468144178cc2229a155c17b19ee008401380110bf901160bd8cf701de00bc15583370812105c687833d18de444c2a580a3013a04947f080448a970aac20b8d0f067a31bc0bd8cf70042009c008854b1a2606ac2fb80c501a2030c6818261108d152e20b8d0f055607a40bd8cf70042009c008854b1a0617f685a80ed1a0e414c1508cfe8a97105c687833d10fd105e155817b19ee008401384170a9606740d48cfb1a0e44a44a2454b882e31bc2b685f70a96211a20bc02f05560cdc688840902f633dc12980ef10320cec3218cfb1a1206742568719024a345430a8c770d3e340c20b8c9c8bef00bc1558337081205ec67b825301de17dc09285fd0bf117de0bd85f6855705ec67b825301de0e741e083bb076a344c6868d0f035601f42b682ab0bf217de33f8cf6855705ec67b83c11546344a0f4c17b19ee094c07781e9073a0f041dd83b51a26343468781ab00fa15b4551900a83d317dc63781e919fe0aac46b4045867201122a5c3a5117a3452155c02d00220aac130854a83d307a42fbc5f70c2a1a7c40c833d067633ec6878d091a2212b464e88631a060aac63b8834808b444c02245f782f633dc3c38d070d1a028c0ce82ab19f6340c40c8c6f109609b42fb468d82f633dc077868c8f0f05ec67b80ef03521a36091867f8c86444c6374643903231d467d42ab82f633dc02e825301de00bc321826504c2098c12f8d1519fe341c68081a900f60aac7fe856d1a1e13748c385d5067a184c637911321e1184630891868c8705ec67b825301de008401380110186219406280e918de33ec0a0819d02463fbc2fecf9d00024b622fbc02d09d208122a5ccb31a2a139c10243d584c200b446342ab8c1e18ec095908d230d0896805829f040d05ee0bd82251a06098467f87e103d1089643f817b015a00643ed417b82f6341c3c38cff042a34148498d0283d3085c637417b8f0e33fc02f80fb19f201e412980ef005a06940bd81db044a1884155839d07860f141df85ff1a16344c686868d0882453c18082c703d20d62155c78719fe009c115c011042a085c681886518dd08960bd81db01f633e40d2878719fe017c03c82530042009c00880a5073a030c1128d1304560e841cf8d0b1a1a106427191a0845705ec07d8cf9034a01e4129878719fe017c0ed80a5004e0084008839d018608946898d0f20be039c681821318dd08961d182aa83b700840138011018a15b406183b91a1d05ee07d8cf90f0e33fc0108027002234540bd80c50ada030c68783b5076e0ecc6858d131a1a110441c81da83d3140c1158d0083b74544552867e82f7345407d8cf9034a1e1c67f805f00f2094c0bd81db014a3ff43658ff903d2102411291451a15089620480fb19f206940108027002210646898d110b8a19fc8a3843d0882343c68683d51ef107a607d8cf900f2094c0d2878719fe017c0ed85fd0d9a17540f48d1309ba17143c38cff04a600b400893790a0608ac6809187053e089409a41e983b600bc86b8d0b1a0a)) (q (ReplayFast.packedGroup 6 0xf8261cc0c927c12fe60d1939497c7113c31f4bb984d614541184557835a17146c3433387b6155c199924696f740942d9474b839a1d2a552c2d512452a8e0818d90950311dc4a24a47850649ea509c2e11ec1266e090899a93530d2c848834893370b8414885ca928b073445f492385223efa46bc5992215231e16c902d233e3f02461c309255523063668546917f4e648ff48bd88d24d2245dc30b07da040c8bf48a789820cfc0b448a1a1d2115244fc08b08da3d94124488f8a624f4a446c35f275d21fe9de858490ef393c6eb8141198121d674882c71d45218e0ba81c705aa3f348879388909b0484624484b9f8a0a8a423c03f061a266c04648459c5e146241cd23f0af920d62138f58906706740e9482f8292427a411c149116920660a393408b27130c2c9417b875605ea40ac01b005a0472401c0ad21bd1fce06e80928fdb16f437547e1875a12a42058329279a10d204ec67d0bca0ca404e806c8fb706f445f47bb87660d9a3dac149213e3f7445a460381e6180a3c3c3a921f91dae0d9884d03c51c6605380b103c50e0e1c18fcc8e2b03e499c470381ba1be602780908d1b28045094683806208a4117826b23ad19fe33f86831952083c726468384320834653467f9c8a32941098e428cc300b400c81fa8c8716f488e45518aa6154231dc1c7211d184e27e8bee8c2313fc5fc456da39e15b4218843316f517f69df93c08bef02141de91408bbf11c47aa456da39e15b45e145d587ba0e6a2b6d1cf085e2e0a2b4cdf51b5a152e09e8ce089d32ee423b8be289cf06bc9be44838906252c496842112750f860dd83e089c3338c2708d6d02963242270c145027e320a241c483255e2492241c42d1245105e978851887ab30f461f9216870f46ac3da43318a620e1a195c531011611b44d442fb8c0a0422152c2a5081a3f0215cc2e10522048421585de856f088c70b42b185be4a2a155c3ed061611a41fb426d867e3ea42c2426789fa300a12dc35f0a39094e9eb846b08ce2e62115c3a3035a1b5a105c0f905d108062b487bb05be0b8447c41db81ae43520bdc2ff1dc9025e25584828023109c2168ae080170044005887e80230044681405f84ca1c0a008c00b18de085c10e8cff19fa341415886f680170044031801f001634540ed820b00be340c13282010aae030a02fc20b0016345400f80630022025c68783b900bd025e10581db09b205ec685800b1a2a007c0318011074232b413780c3077e025c6868699044b0c049ef420b83b6002c68a820b09ca33fa105c0af015a007c11541db803e076c67f820b015a02bc115420b82f6342c0ed8cff09be002c68a801f103233ec0318011041632b4681800d04ca07a468780c31a1a0e841e283011a260cac7be87228417076c67f856f1186080600592d11a2907ae0268fe883b7002c68a801f103233ec031801104de4dcc8af9155111e340467e882f01860ee468781db0ade15dc52341db903233ec0058d150772343c1e28d130ada01ec0bd8d0b00c2223412693151a0505ee0058d1518ee340c10581db0016345463b8d0302f602b48aa8cac83b7002c68a8c771a06139c656417b8016345463b8d030786007c031801100bf030c1378cac8017007c031800b00be136426e84db19fe342c8af8d01067a343c2b683a50ae205ec67e804b03da00cc17d8303060e34243b38d0c82f720bc02f84d909b6342c19e8d0f09ba33fc8af8d01003e206467d80110676342468884ad0ed60eec829882280bf05ec687805f1a160ebc19f8d0905fa0cac34185d503d633fc0ed80e7003e018c00882151a061f8467b82a11a0e098c2fb80c283b7039c0318011230e08546808d031fe2097c0ed41eb8402063c02f8d0b075e05ec687833f1a120bf4195868501ce018400f881919f600448af8d0104ae089444785ff18fe07ac6814225a3e247bc419420b843633f2100c05f1a160ebc0bd8d0f067e342417e832b1ff20184299881919f6002c00884eb04020ae42d58cf70dee07c47ea819d1a0634046838c7f109d0806299805f09d605ec68780e7003e004441981eba0a609840edc3db051105ee68881db031e017c68585710ada0ebc030801f103233ec3bd86990d3e3fe4195832f0602102c2078d0d1a2633dc0bd83bd04b617fa0edc05f1a1614cc0ed84ea80bf017c199805f076a343c2b8881919f60f0468984ab03d612fc60241eb8a66017c1da857c80bf017c6818215043633fc67e8d0503da13a410385ad26c1017e00f825b103233ec031801101ca3fc443290531a02098c67f807b03d61f84683805f19ee067c19e82a11a1e08042b6863b194104ae1d0819d0286103c095800f0df904ae0a1812a83d30efc132886482f733ec0d0819b0fe6344a095c19d081e203a04fc3a12111025e40c8cfb07420f1468984ab101101160d09148801b03b461c400b805e011468581e919f2002c1ce83af075a0e9c1d08d151a263434687844f06ce17341ee91d88017002c689800d012e082c0f48cf9008a342c0bd8cf704a603bc00c8021004e004404f8d0320ca343c0958cfb033a1be4637886501ca0ef47f48d0d027201f42fc412b801a002c6898021013e340c01393152285027e1128cac801b082c1128cff008a342c0bd8cf704a6027c1338d1509c2003468382631185027e060820b044a33fc0058d13008a) (ReplayFast.packedGroup 6 0x6a47fd444d97ba2f5c5a58b8117b6290c291859908d231dc3be41fd8676348c2d1859d063e0cfc2c085a9038607f4683844d01f2229a258c3a1074a0e7c7a042f180ba103c7348e5b1a064b22112c2251cea39bc7358e5f1cda372c1d2807d115e03640308840844b0bc41d282251c123804702807d115e01848d94225874a035c02e819d044a3c0c79f8ee722ae142c4604225833a017406b84b11df63cd477182251a0912c602e84b11a4a3ba2258c19d00ba035c03d884f196a4e7c7fc869f115e0f447a584a509410bc606b8f3d1c1e3bb47a28f4d033e017403d83a10bae22ba15ac0fb021e0aa615a80fc83fb15dc2b88ded02563c1a07dc01f067e07b402581fd00c6047c809889d1a1a03ec25886ef03e21bdc10191ef017a030413785811ed60c7c69182a90b524ba42d1844d05e2341a226c879097d0bc66568ca705e23bcc2b88ef685530c2418e831f0a3216a42d1877d150a287c5968b2b16620a44977844d25c20aa23bec4ff15f62b6c45e8aec8ddf07ec0968320896316742d091ee856b0cec19f80fb056a35c46dd8db7081e12c426c86ef21164dfc6c7829f0efa1854342832f075e33846de46ef867e0ad407d8d71067636dc6dd840f096207b409c85ab03e21bdc1018fd51b42369c125826f1b6601ec6de81a9075e1bf406a8d8f1f0e36b2258c1ed009647bc102930525e20a7c0568db31b7a3fa40d484db075e04e448d8128856b1bbc69580fb067e12c415e82b4896301c42588ca1063a43e407d833f03e22f8c7c382b497c7395469d82351cb91bbe07d801f06760cfc0f680630386328418e831f064203bc695813900e2344c25881f104063f548f7859d049609bc26c85a90b02146468885a31a2a2dc456482f117c615cc3778b2d15b641dc5764d2b809634a69bf8fe9015a16ac8aa4be39c163bac7a78f4301e201ec20791bd075a0e9c7a88f49060a2f8a68acde71e163c047868db1081e3452693cb1d09fa2cb2688cdff1df23cb479c8ee11e6e067406a83af00f6103c2fc40fb803e07b4025806301f63442692c07d236622ba691c305063a14641b44ce183da338268bc3a50aea0f4268ac3af12351d460d487509a270af40b54d1186423daa687c15501ee3fd40984d0d82ba0abc9bf4535898206d425c450988be132429a85089a1702fc1b34d098b6e16f45674d07978230345ed8421176133c621192ca99c313949784c69877e33c2633c08323f525ee03c904a92d310345fc4713873e035c022907a8e0b25a44bd898c8ad349bc601454b9eb23d7c90d404d809a0c92175c17305d609a49e84489a46e1156235846913610bae07181b303c6038c0d9806308aa030c68b82ea88ab0d8c2448454883310641a142b58ad23bcc2a582b520ea403c746821919c115a62a590030539152e14e82b50a963bcc074828720760a122a5cdad1abe00f403b82b51bea032c38281ef1ed23eb47d9826b1d5602f41258f151e4e06a415085691c72062c2a580f1213a3faa2b4c2b51b5a37d407881810a963fbc1d583b10ad11c163898d5e8ad33c942278f1e8a9704e47f38568856b36b46fa80f118ce31a4732813b033a0ad46af803d031a03240838fdf0c02181430585f10c6a1c1404693a303a60a7c232829d0a963c547ba91fd0e2708d476c42b5853a014415a808e8a97067c07881071fbe1804178860b1de643c437b8eaa856b03747328dad01b633840a3803701be3bcc062854b1bea43dc71c80f3030e066c7ef82f11e2a084c15a8eaa8a9736b406d8ce1006e152c0789007015a02ac06280dd00da39942f1819d0e26182c0918e39053e05fc016820305ca3aac8788f149a0b01ec1268ffc9a0701ec03b8d4c9a0322cc82a9356872f0f8c2c2839701be0e4a67fc1c7258533f6826920899f7102c2068dfc87270e5c8e8839299f314bc2988b6699ef14bc2928c1a99e70efc8c74cef88e63f02425c84b05e932de0e48cb68caf05d432b4cb7885e1ae2378c2d5218e4e72283ccb70a0e4e72166c6590d760b342c886f099db06ec0c0465785aa195c65b4ce79f923f32672cbad0a462cfa442c4fd13d91fa61df83668d831b043968fc08f831fa43e0885b0f26221416a8cd299c703fc2004cd7990a05146b74c798f3e05240a18c7894f70884997497d92fa118453d4cd58ac2145a669c46b02ea0fbc66949a3934618d2669cfbd27113346034834892d325ec4b449a38c1e2fe24bdc97b13460b844b54ccf9d86077425d4ccd83864cfa663c4672469331616c8fc0997b07348bd4cb785aa4e22659c9c508ce2e6a4bdc2d905aa25ea656ccad1cba15cc7384cad8aee15c47304ca79e2a3bbc2ba8f18962307348624997a7b211ac231899695d72ba429f8aea92a3073496147cb87c61612290d2111621096612c89530a42258212cc5270a3e254212ac25904aa3a423e4c2d90e49045e3e487ca8223044408b80329873066c61c481983362062095c0d702551df60a1877c8ef7035c3bd450f8a3e143a652c525266531ee0da90cc91670e9c63d47db86e622ca15ac2b50fb532860258f6a83d302140f44c9d81da436a648c0c7219d04be0aa812e990704fc9af4c8188164d7263fc18726a931de2db923298eb166488d47018b321c0236ec52d0db931be22e91708787145c28e83c323f131b606e8e3e9893037404843e1889e))) (q (q (ReplayFast.packedGroup 6 0x4ab4237816905821ef408c87a3085a1b4c9a1876282ff1eac01081c302c205fc956840108de1e8c16088310f7905fe010816103861eac0bf82ed85861ef20bfc06900c620d421387090e1e1a8c36a8401096a1e8a010c06900c60d1c2da838702fe1d6c0108747063e1d34277874f0b460e1c0bf85b50eb600843a384f30e921d7c17691a50e7513ce2d48fd311361d3a0bfc4f30dde04640bf8021108616b43cb417f8dde05fc08c80210dfa169c3d191ad0eda0b543e6417f804205fc42d82ed234a1e8a0bfc1190ddd00861c385b50dfa01a4032806300421d6c0bf87370dde05bc07f81c30f1a11ac3d383ef07da22044378487083d1e9e17a806900c6199435192bd07f51cde2da8021070e1d6c279c1e7101505fe033806505a60aec3de82d50fc500861c386fd00ce019440787a700420b4c15d919d0e7500863d580b700ce018c01084f30e92108c7ac88110e121c44351866d0e6e11ac0bf82f3016a061c64f82131c4113ce886848f08de1d7c2d4872509e61d3a3d3c80f0f561bf41f9806700ca018c377816f01fe070c40d879708463d644088df71d5a1c2415086a30f8e1d8a3cbc06300ca05bc37e8069104a1e5c20f87c125591e5e37e87970f4e1f0616a87ce8f2f11bc0e185a5090e1f0445f8796904b019c03191ad103f3a8c10b8cde9037018c032880f0f5605bc0e186fd00d2019c15d85ad0b560b4c408887310ce33f4963886c9023108c892480f885a129440786fd00ce018c0f38e4f1956084c81a480f8dfa0e1c0e181cd0e6e202e032806302dd034606780d1206920160d081d289e713cc3a0875685db1bf405c80b7053e0b7c176876c870f04e405b80a903ba019403183868ff70a8489247f5881e3ab23b6c0650eda37bc2078f168f8f11ac05a476d80d2019c032876c8f3b37b4783840f1e1d1db69c08dfc8dfb019c37e80631e524b6a3a0c06900c610b41a483e50f551bf63a088890dfa20942d18acc8e831d04389881a8ea311843f647418e82207c37e859b10491d0627988110dfa168c412471b8846377a37ec6fd0e821eac2e180bb016e1c6c3fd84a108ee0b0440f91c3084e471470685390f3a16ac408471b8e3622223a0c6fd0ea21d043fd47518ea21bf43b6881f1eb21c2435187c68fdf104470747c780d2018c27c8cd1068e202c1ee8309063e1fbc42487f48433083410c8cc88efb0aa4700476d8ade170c05d80b900d2019c2ce88110ad614e47a284df1d8d1d463b68751103d1db637e87410ff601a403184230fea13e41a3831f10151d4637e859d09ea20423a0c71b0b3e207a38dc5a909e6204237ec81b0dfa1fec2cf881f0e261eac4028dcd078e44342378faf085a10cc3fa849f0e811bf640d86fd0e270f946e646fd90361bf43ce87ab08ee0b0440f91c305c21f1a37ec6fd057e207a37ec6fd0e1e1b543b680b701520af40ee8741085644dc7e887aa8dfb0af415f87411eb6207a377c06300ca05b2376c46b020602d2370c2070d9b07b426946a18d422172359c081240d1a86376818d030e348234ecbed08e63002007c6fd001e203a2ebc0f91df915b648d81248aaf12ac389454984f62cba280c3af065d12c62118bd0890b0d4c35044838b2e16645d1444d89f2349a188c2e115050bc62b68482856b103c2068f0485530aa4208840d1e5d0aa6798840f1e7508961fa87e083fb060407e41a987e22b8a093c3f500860c42091ca6f165a0b5456540fb809603ec2688f6a81f7012c694801f06760cfc02581ed00c604e407d81fd23aa47bc8af8205260a4bc42c0829f0b4202f4060824b272e348c18e831f064216b407782251f0e411415480fd0962312409185710aee359476a8ded1dfe03343a84123896203bc09c8123090a37dc09381a9089a3fbc0668d58824f12c42808efa824712c407785810272341c2528181087a0ad4091809907a21a6434b8ff90d12049c6f98df1060222cc41b83751a3d049e09381a9081e3c42091c123096237cc6f8806100fa3dec180807d1bda347426d8ffa856b12c430686150d121a7c40483d1019a355c6a38d5b0e363552112c1ed00c6007c0fe91ef0b420cfc97891d50b024e5c19080fb021e344a0fec5ab19420cec07d81ed00c616a4101826f0496030405e8fd50dee07c426c801f00960c741908d230b460ad425881fd05e215c41128f871892121477a85019bee113478b448580f601f4774444d8352017406c904f1ac20dd479042f189623cf47078eed1e8a3d3478781a900ba01ec45780d90bad07f619d8d230962168c28c859d063e0c74265833f0b0216a426c830903fa113487c8841094a121423782f10a023c2477f86ef1ab514062bb88090d321b8428085950846270451c8b3f19ca2ecc54a846d27710bc625290f90ae20bc440486990d3a1b8436685010a92165421189c114722cfc6728a9508da284a178c4a50aae0bc46e345579f0e1aca242c4a50b0204e425f8f870efa12142ab86b39de2103c6f145578962036440486990d3a1b8436685010a8e108c76e885510a2155c67d44858962121440486990d661b8428084231e3a4e346fd448589623c246f584851ab51df6258877c908312c42c084a11a0e1df62bb85711e1237ac6b284859e0e01f4242444d8b4616a426c84b10b0243e422685770ae23c2477f8d650ddf3c1c6f6807d0602) (ReplayFast.packedGroup 6 0x3ed2345c1cd07ab022c1ea467f84461b9a249c17507e2124a168c35307e205d4168844a8923124434542a1884e0a822efc3530bbd185e30b844a89271afc249463f84462e1a2fbc94d018517460e38a468acf02b47c14555836204d22a8c0af017e0772283c2d5039e464c49144f3817e159a26ac0df0125005600a8c66896b00543594111802a0442247c0151f210f0e00a83c2890b005443f4455802a17da221c0150aa110fe00a8ff287fb00549b2400d802a00321ecc015268d0e4e00a8d72864300541904351802a460a176c0151fe10b7600a91428593005445842c1802a44a215ac01521650ab600a90b4855700547b940c3802a030a154c01507b100ce00a8032854311c46df42198a9e326a109d06f0b4e114c3c2934a841b14c4321417f891641bc2d3934b0f0a4dda0b4c2ad26e104c60ba8506820b07bc9a540bb87c64404260835b01ba41cc1c9801d0c7d02e6262835307de0c2c22f848505561c0435382c921fd02de2a78516809f02548bc804f080902a604a917900a21352034c48b0975019e076905280cb03dc098406385fa0c32011c58b22cd00861f688d6802b02e400a8021016e02a4032806300d2008c14c81dd190d008e0348015016e018c0338cbb004602ec66e406780ce005405b8213020a02ee87080ba80cf01a405c8015016e019c64c8e7d21c2008c7504069802a02dc05481dd01720084032806302d20a6463c806882d302ec05c806700ca018c33f8dd3029a050c645820d191902ee05d9137229902ee05c80150dfa02dc054806700c61eac0f281cf02d201a405d8f290cfd05a637e80b90f56073c05b8015015207940328063195e321c64c80bb041e392a086cca91b8e051472f41058172019c08281451d12083c750410580ce01946e7820f1ba902ee14c80208173005405c875f0176166c3ad40bb802a02e43af80210b62169c16240b981721eac00a86fd0b8602ec3ad81050e92218421387c90e7d041601080150172170c05d85ad058902ee3d582c108de443443040b9802a1bf405c80a90e261d5c1468283020a02ec3af4105802a1c4c3ab859b020902ee086859d0b3e1d3c05d8748821b00543898757020b13fc3ad40d187420ca2044c43d02f101a603280630f3e322409f8c7c804b3aec26f8f328047019c0318218802b008415e802102fe00940688023020a165414c8015227213fc4294015815202e414281390dfa01a4033806500c6005490591391056024484085310ba21eac1a8827b007a02240458465021a181c2f4806d191e30dc65f82a11ee904160128021020a05a4011c02301a1079e1548e0282d301a4031917281a3034405c80a9051a019c03182d6820b0b0c42b40d1804a0084068810502c2110a082c6fd0eee1c4c3d581cd00ce018c2aa40d18232110a012c025056a034405c80a9051a018c0348021020a0d2403281e702d2421c20f84ff10d9079e033806302c2466a082c02100ca018c0e1871a81a30ad40bf84231eb21c4433680d1004a453437e806700ca3a848e08de881a30ad401280210dfa019403182ed08d603440e1816901fe0a640828423087e02d2082ccb10b5204062698c1281a305fc15a86fd004a0bb40f387ab00d201940688423020a0bd43318f5d0202486c7e0857308de107c43641058dfa0b7c080c6fd00d201941418cb1119e123c20f40d18dfa008409c806900ce0194031912505ba0ff40b084551b363afc6648ddd020a0404068806d0bc6182c8dd81251d8a0e1c25b933088ab019403182a10426325a1fec06700ca39441508dca83cf1bf40338065094a10b40e681e71ca21fec6e542ed85061e2215ac02502fe008415a82c305d9026604c806c85db02dc05482ed07fa070c0f1845510de02e4054806900ce019414681ff1baa3a742078ea087fb0bb437e878d004202e4054806900ce0194031828d03fe39346ea8e9d197e07340e5816902720a647508e77081e444401c42ed91920a0c37e42b5804a1bf417688c9050600940bf8021017202a40338063051a0ad414c82d6856b02e4054828d07fa0bb405b806700ca018c0b481c303c6115443782b5191e085c6ea42b5817202a4146806900c60ad425b834888ab1bf40348065083e123c23788bf11a50ff601083fd058622e21fec06900c60d241a383c706120ff41ee859d107a115446485290b52168c43788d307da16dc34743fd8042019403187ab03ce118c0b480ff07fa0b0c3518f1b238d00960348063004a0bb425a883d07be0d2225ac4b502fe1bf4369874109e51b4e3a0846b1eb21c24351806900c6110c461834689e713cc3c14443816e02a4034806500c6110a25ac17f0da612d43774443888605a225ac6fd00ce37341f287ab03ce10b40e684b48ddf0bb4012817f00d2018c41e920b03fe1bba38dc29702d11bbe45486fd017202dc03380230fc60b940fa82d51cf51b4e176878d00d2018c0128773241613bc3bf44f380d2019c27585a30a66152c3c9402580420dc41f9806500c637341f281e702d20a642698024896b07fc7284387884610fc1c3417f82fe0bb43de871309fe1eda1c3c46b0e350bb61618020817702ec05c806900ca170c29c856b0f3905fe0bf806500c605a407f82ed0f46018c032811902d10bb61c387ab0042108439a86a90e1e3d64176438782fe1bf43d5806500c6)) (q (ReplayFast.packedGroup 6 0x19fa2aed12d0aba1f2c1f18fb7050a18649a2876c913b27942368b60913711b493548918b7a16e455f4873811621ca3bccb6b144e2b5c3bc8a8a8b8f16547ac85c70e11222638b8f5d23fe0b7c2549050910322044d7845f13a92206236846116a521fe2368461144521e658d822314fd21ce081800a90db11ac23489ae87ef162c1fb486188d6118c4f148258afe1bdc41242d185220b42412c57d067213aa3e7c46b24b11de611187788f8f03dc41d41018b4e0402376cfb30ad7146428e856306cd0d0627b8ba6864309ec0b142bd90ca26a2154c31f09ad081627f84f7164507b618e839a82db1194802925c825b16dc2dc8c3082030aa47e98101064216ac2d684ff09ee2e9c5e8895b0f9e3d6438486a30dda27ba080c5ab0552134c0fb832102020af42ca886709a2043c096831d02d605b40ec80fd067e03ec0c084b9057611bc22782d310f62dc427f84f7174e30ac4f7846b1ec104061548fd310c20a54154886103ee040402583210b5608147f480ad015e15ac0f682290a3107b619085ab10c20aa4080804b03ee16b41028fe901ce0d0418e88250f8e07b21a0c0af10da0d02102c2a910c207dc2d5820510cd21be27b8c2a82030c842d582a902023f4c412c4ff09ee30142168ba68f470c7c14d84d6851302f40558288820316ac190810109fe13dc6028825057a256c591827b0f45209614392da840b07dc41241ed86422dc4564911c820316ac43081ed02020812436c33710bb00bc4334205840a03042d689a88f8f13fc27b8ba708c63012080c3210b560aa442e831d0f8e08140f683210b56040242ec4d105511f1e05680c107d50f0e27f8bc0864316ac190923d21020f9481d828525da03947f185ad07851cde230846d16a1171e2dc85250dd5105e216842316890c861548fd3055216ac42e84d3003e16b40fb84d1064207e42fe910303c2025420b87370566399c27b88e0882f1f1c154886d09a616ac42e81f7082e16b42fe81e109a64bfc8d083491f52160429985c711ce21ca2e3cf590e0e3d740f085c709ee21bc439ce51042a397a437c8db10622c3a3e3c86f055216ac42e81e10b5a134418485fd22061f1c19f8c871eb21c2435184f71252377c49b486f855221b426985ab10ba07dc20b85ad05320aec43788728787007c4d48349015e0f0a439c4d325fe4bdc8d0922490df0aa42d5886d09a607dc20b82bb09a20cfc98c92da882f457c20b486d855221840fc9103012a16ac42e81e10bfa1f1c564931310da447472b823d1a791cde98e873690db2b242ca88e71eb24da427b870916ba20ac418888f15ad219e00f885a90c3134c154485d803e0af426981f709a20c84412c12d021e209242dc32109a1215627b8aac8f8f215427b87c690ab215423484f716b5215e27b8c0890a7214c5ba911c90a73d649b4870f24322d72428c85110a6109c42a4851885a108c27b8bbe904b05ac412856710a1215627b8b9290a713dc5bf485182d64b7415d484f8b2a10b4211883d113e2d12424c4f71755210e5cd8427170900460088af508462b92420cb5d085a2cf241ec9c7137120d604790031d0520c647081c7039a2522415c5311359209610280fb0ace059a3f1c8df0116247a3e7c7cf16fe10ac49447cf8862108c49b47cd87da49823e3c46308ca2cea088c40102220ffa1e1d1a107851d3e2008453274e43dc875816e855316ac3a787e30a662094154882b0f92153c27e87cf09ee2ad460885bd0ebe1f1c29189e508da44742d2842b0f9920ae27e87cf09ee2c6455a8cff13c90aa641287e30e9e007c415855b0aba0aa2415c74f104a16ac1f287e30a661f2427e84f716322ad416c85c90e5e1d8e3368762904b1f8c2d5874f10561f242a784fd0f8213dc55a8c110b7a20c43e3852326762092418c5ab09ee2c643a7907d04e6149455a85950f662792415c7e30a6616ac27e87c109ee2c6455a895113c91f8e3a7923d0e9e1f8c2be48258b5a1f3240dc4fd0f9e10cc3e0481189ee4dea407c4f716311f8e3a785a70b5616b41ef87e30a5e14c43e347e38b561d3c1ef87e30f91202e018801d03f51f8e2db87e28ff711b459c47c989fa1f223f1c4fd0f9a1f045ac91148f9f13dc4a747cd89ee2f1a2b4c56917c11f2627b8c168f8f13dc5b047c189ee2ff22fec4f70bf91ef605592a88f6f13f45ac47ab8a9a15f23d3c4fd13b11e8e0e7903487d315f41edc3db07d2030a3cfc8910e511e7627e8bb68f2f13f45d2478d8f1a13f43c9d2b917211e3627e92428f1341e41a2478389fa2c823bfc4fd17991d2608d87488eef06ec22b477389fa261a3b6c7cb01be0d6a3b1d2cf05e91d7e00f83e32202121435e475b81f2060a22dc3c504ca030a150c45b05411d5e2de92628e9f16c42d593968e9b14c444f4749822600ca2fbc27b20590aa624882a90bed0c5626084bb091a0aa2088c31502211d1e235845d13a11d062db87a48e7f16dc2dc8c1c8e770734817473781ee20b232dc27f0cb51cd68e189c88e374f5423589d88e2703e408e470182764a1237ed051199a3d82379d33f0e191bbe1b285168bb3048414882e10bb23efa373c2e11eba3db43738fc08b9704842e545d98ca2176432c86e788de4e24369c17308a51ace0ba84610d651afe11088448d671c5c7b686f28d4f157c2b080c285a3088c168468f88e2) (ReplayFast.packedGroup 6 0x4472101c26f0d9a080a379c4fd174111e627e8bfe88eb004427e8c1885b7004493b4281914622945ff86f3039a4d0c17a82f908f211d416d8281209d1c6e27f871a86370c6c877834b208a13023b9c4f712b504b62d1812c8edb33c45c0843112711d8e27e89e88e7f1cfc231846b13b51cfe5c98467137915a643685688e3713dc4f745c78202171a386c10109fa297a37dc4fd0cfd1bce5ff91af13d11b9e37389c108ce2e5a373c46308d6277a258c4f709622e9a33fcba108462f222e3c4f714c9099e4ab88ef05be244a033c06704ce13e42b4cb3f08da2702033c86d09f2019a2aec31b0735152e275833907fd14169118568845b210c2168bc483db0cf407d84ea805700ac3e8416389de24d2008c01102c607b42828fd3045914161f285a5226e4a4c4d49045080108b60f680110a0a00440f686550f6e152a0f6c16303da169494983e500221b9c4d441ed8022058c11693dd134a04042d2885109ee22440f6911c85df35dc9d082ef1c2515660fb8866899313241a9867e866b490c3c9422d8022058c116855d16c60a9415183e50b2a15642de85c70b8222fc45883350c9a022c195821b04891b9e00f858520763f8c43245c78b7a0b543b185c08a972d8c321422d8022152c2e386b30202156415286431182488411646438c8615622e3c4fd27a913a627484732425156627e84f71569058e008816307ca161498b923c854716c415142678ff626ea0b1c1631fa6099c00887c884cf058c00882671fa6141624f881a854b13f4407426782c63f4c00884fd101e0a941ef87b704cd0a9608082a5114e1412199cbab085a3022133d36909ee171a0f6c5310ef1058e2d88ac9020200442ca82670d661b9c3d6855903da269442086eb02c61ca42e484f70665156608082670b62004437387ad159216541ef89a510821bac33287290b9213dc9458333961e10b457542678022099c19981ed134a1564008810126d22b6415284f70a62289a0f6c1ed0de60a2a199c011078e0f7c4d28559134a2b249b4885315b22d740e684f71055099e564810100221f2437d833304cd1bee56483df134a2d8c88e46f380a220d2373c857085a2122359c4fd0b6220422e3c5310b8e2daa2accf590e122b242ca8b750dd5152e27e87c08a432b7c16a8a8e880b13ac9138450870b07040de841e84cf4474282826682c7165438b8f5d0b624da43d68163249217221a2c345138a11a44d9434588d611b45a1411b8f9e28cc233896e802300441c28fd302361edc89b88792101046e1ef831b0736403c1a284050236023c2719252870b00441c29103134a128e1f2908120763edc89b4385802216c41c282a389fa0a8a1c2c38500210cce4cb82a506650e1627e871a866704043e787ca8547019c7d2846d1375019e2358469135500460339103003e168c0088b750b52134c0f983331fa62b2415183e5210240ec7f184a305090a8e151911d108609ec427401180ce0e1400f85a30b520ccc8818fd30a4214cc2ac801101864204251c0e91d860c54251452180ce0404268882509a50e1608085a909a607dc8818fd3017a3f8c1019081070a14cc008c5b70202148400888410f520c82290c10126d24a9c8e28ad916ba11dc500438589d60e142c04505854a08b49b442a59eb21c44336854b24924b12151d11d0b520042116c5250a5e2972033c5a30b2a1cfc03388c1117e221490a82df26d2414444481c30de61e9a033c0672102019c08085b1045a0b1424f88d3113e0a8c5b188af07be160429985c9254e1cbc216866d25161482151c78d26d1099e29785251635019e139873f0b2a234c033870d0ebe1e0c5b18f7480cf04042d8822d058a127c033422d8b4608b211bc055006508b611b88c10e7e08b445f81010b2a1c143b982e70dd63bbc1488651042a0a8a116c73f020208dc46082730e0a1dcc11682e702c63b5c111899c846f168c11b850521021bec2ca82a50f06099c461879704f61eca152c10105ce1cfc469877f1dae0cd43b682910b2a1bac38b93690d66194439486e7054a16a43ce4505846e141489b887988023edc08c88028a0b09cc2ca85050f06099c46187b30f2f14bc2928c1c8a0b0404173873f046e234c28285330f2e1db632a8b628a0b08b476b833504e63c64282876d24a22d8a3b6c5950e2e1c740b186b30dce192443c81f5194a2c12282c595119e3dd42978505156d0cd63b688b8846f0cd42d186fb210208da3cbc59511a61e9237dc6fb0afd08de469810105ce1cfc7778ed7046e44743c6c5a90f191dfe467827b1ddd0cd62d188c91fc64c5446d87970e7e0f942ca83350ebe1dfc5b1911a91b72324469870c8edb088c3b648d3820222f2386d11f0ebe11bc5b1870c919f13f453f48c98b46019e44f873f1fc64c54033801f0afa40ec299886511924a443c648c982024a9c45ec4fd022d019e00f83df0af6019c5b188bc913f04043c182670f2e073421688c3243e227a461c4fd15790cd600f83352522039443290530ab213aa460c52513cd22fe08084fd12e922f627583350f1a447245cc10109fa281a458c10109fa2892457c52f0a4a2e7a454c8a9144211b44b748a988d611a44b6471b8caa1d7c9ea871b1721229e080897508d611b43e586551449227e27e8a628e7f13f439f47cb820213f451a476d820213f452e467f8522))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259447a89190fba258a2b1c563163d22ee45d887c909b07842cb8bcb050225544268a6091932b2c4b28b2d14de2f6c2838c0c9177291c3d088c09163268456e883d07a9158e45d8c00803b007445885630a2e146417285d28ac7007400d85650ac608a41b3851c8e1b1c3422942e59f6609a417280311a15230648482d511e922fe298852b16ed0d861b085630a2d22c62e693670a2d1f461b3938f0fa121fe22185188ddf14bc45840838a32020c37780328e93153c3a4858326424d2a1ebc3e307ae4d2c408cfad1f6602f43e7c49b20dd1d263dd8810862b1f3c3a441d98186076418a442395fe108c578484390fe210a430c86119651116222927507de2df227cc8b91ead063e2d882f1134a1ea4944866d223a16f40c78a7f050233d455c418f8b7a13e40c747a1839e071c4f0468d8bb22732259c68d09661e8245dc95514c22aec2838bca9173088412d48b18a622da2457c531169d20f648c883d134115761ef855c914f27dc2368b72914b2394233894a91470b6416f8a0a913f14cc64d47cd89121f3244ccbaf152e28ec8d88aee912311b404591f491131ebc100842b07012216382839507020e1c3d7487f805a4e1a272cf6909ca146243ccc1f10fa2c7a0e2c70508c221e458581c505aa294243cc87905be0b844be4879a07e2852438cbdf12ce0484539486f92ca21f448c43e787ce130229ac53503ba1302436d2f323d521ae66a8fad0a39219e43382e105be29d2433c9fd05b2283a432c223157521665468add145646c45b9484f975e088c54b468389ba136c75945298a52213c60f435d8d060d72346cab3162e0b5452c438187021a341708a0114f11e9e2db929a89d313a43d348498a5e212242bcb9917620f2c5a0485382ea441a428cbb10a6e2ed2427c5270a5a2dda424c53116711d9e3b38b8d08c2270a1cac39525ca0b6416f89fe8f9b2ebc5b987cd17b1210e28e826b0a2d21062cb8599124d20f60e481c7162914a6294852716cd20d60a18dee9057206c4d8482580221fea40dca8d14562d544318adc90234bd428b480f906224523fdc96311ca24ec4a1890912aa124c49047d18ac6174a3e7c365275d1af635e8ba28f9716ec2de8aa68f8340c45f7450d8a1a216444c842110e11ede4fb8c1b17b22ebc45d8b728d732ec44b289f917ee1ae4565435d86ba14723d6c5bd15791ea6295852f0a622d92274c4e917e611c45ea47a789d230223cec9f917622fdc5658965196e30323cbc52b0a5e307a3c9c5970f191a860459198841f083c63842ef81e24722107c6a1041e0bba3c6c1f50e9911ee49d894308f6259a0a2cead028a375a26fc78d09ba137c78e478d9d4e136c7584783a3be1462135c26b04511dfe0ff82ee847339e46a182391d211de6017801d02391dce01b803500151db606781d68ecf11ac22e89d68d7b27ac55d8a6119a62fb21adc6bd07c60d6c29a8ff68ec72b9c2118af68e8f1d1c236845f13051d1e543846112fd1c3e3878ad508c2263a38dc747171211844dd435b87c60d6c880471190fe25b422f89708397072c231846b13b91c3e236845f13291c363c285d2884f2cdc2138b3283532bcc0d446c78b721b1a36ec46f22011b360e3864a897b04d49c281b109791b1e29293d284df09bc4b5464b933e073c4ef42818502192c9018b0c8a87031c2a1460381b2345a04bc3a3012d0d0606b83408bbb45bc08845c7837206021cdc3e3073516ce1318f8081d703ac63d44838b2a120a1c1c5bd0705164e1cf8766866311b4198456980ba21aa2a1c03f219512c60d386c688f300dc83444758b2e164a218c14b0c05076e0d081da812f068404b4413875a2b121a0c3a121610c6e23486dc8527119c93642819332237c0e789d884df25cc0e788d884b320f421684271369072e5ca8467137d07164c68461155106a60d48ae0831f2b042778ab8825b4aec7b14023864e104a008c4ff0046004438680230022171c2d482808047008c24f831b081200442d8826f0b4a4e5c137801104b20d04102871b08d6165409685b90b8219b438b864f1eba008c09c801110de0b7c63b92c52436072c0e2821504ee14fc2a18fcf054e063c14985f88637008c14080110b624e5c24f826e850300442ca82591fa609bc258871b068204b47ac846b0b7240820a8c4f716d9008e0a88fd3004504b600884f71849008e0a882590022008c47189c113ea10c42dc91030ad24472011c01102a20964140812d068211ac218810326de008c7ac412d82a209640089103025a16a43b6412d802215a4096911c8503054412c801112c224ac3b985b908d631d42d4893884b300448818b708047008c384415180221c3412c84750b721d8c2d8939702a20c6c23c8467086616cc693911d0e1e1c442d484fd0a461b5433682810bb90c6e008825908ea16c49cb85950b5217747ad870927b61b341ee831a8d9b13f45b245dd89fa2f2216dc02f06d1054600885b11a4e1d8c37981510862096627e895282a311ac23a85b9002244747ac82590e1e040c0e385dd02a2087c81a426f89fe0404008826f0b52440c096856916e216542e0911d0cbe0b6c2118bad14722bb48d88a9485b7290c5eb8afb23622a7a137c4ff002209bc3b1846b0de509be008812d0e1a16c42ca8d2704de49dc2e0866d09fa4a2c16f85a5184109be00882db0df6) (ReplayFast.packedGroup 6 0x20c58489a1143e2c9457e8a85162a130c347408387be0044041850d057a41f21b0cc0709e230021adc54f07be160c2be93151fc603b485687ce863b0b94008879519ee1c3c93887910b2e0c7413d85c1026219b439d42e58a9e4d2c28b82e520de0ef49b3849b006202f411442d184de002c1b780bb001609bc014836f002233dc387840109061d9c3f3836106b613c4168436f8a9e0f9499a858326a20a12041c27b010604c64c589790f7e27da041c27b0f2a020c2cc835b0a4a0dbc3d98be514ae04c4603436f954e2a84558847116210d6e1ad8ac686a70044387827b06a60d6c65282230c8a3eec7b688591eae293c52b8fc714890d6e1ad8a6c86c31f2c4eb89b1131627c44bc89f7257e13221adcbf50262309a1a9cac3141a2a9c5468ac703fe0d4c0458e9f09aa351215ed03b25263f8c15e431984f607ea16dc27d165909be014939683f7270c4c589790b324eca0fcc9e1031f270c21089cc816307fc0458d4081072e3451d8ba902622a5a005c0b100160b1414e81f303f60b6c0f080830cc204cc0fc80110ac6236467b884d04de43bc178818e84df004420082f1063507e68f7854f0432492c3c1926705e209ba041c29d05b607840fb81f922720bc418c92ff0a9e084c041938507c203f216dc48b06b6198416d861906bb43ac9bb435ba7ba0b6a0fdd397058a0a74058800b06b6078489c82f106ba0d8400881fb1bee233c6d7813b1ccd0d861af887a86bb0bc48f7924b04df07846b08ead1b5e399c0c6826f03fe23821adc0b1118a002a0adc70d0a3102c6040801700fe029c058815b03ba3fa41628d890fae1ce218ecbc315622f9460589e109262d7a0fdd371270a13ca00eca57180e1dfc4f0400b858a0a7400581e103f60bc400e81050633004446c87110a4a31ac0c7c6a91b5d04162a7818f101604141ef93230b05063e2a781f70a320f5c1b08810803b0bc4162801d002249e41c1401da72e00741ae81f710f60c74268401da49600740c7887b243a07f62b5936723fa43ec2e941fb858a0c640fd835b227219840c183f120d607f42ad836e87e300440f0924b0e1e20943eb88e286b70c642a7810503fb15741ef90030b050416082874883f70c640f082c503fa07ec00888d90bbe49e41f8888124e21e8462788ba86330c6440541fda2624e5a0fdc87b0ad6100c8fe87d080170b1414e800b017300c4017885b1015007614382c50f961d9c43986b9117e09fc62e864e80170b1414e801d03f612f40fe835b002211d43fd924b001602e44fb41fd858a0a7415583e503f912f600887c524f2166428441fb803a0044162829d03f644e433081330caa44dc3fd908b09c107f62c284bd1fc607f20fdc0112272195432b401d858a0a742e6853503f6016402885d5003914d6162829d0b9a14d21ebc74907ae4d2c99a8fac8a6b21ec8d0831d0dda0d0c9ac85348ddb0f743dd431d863a1bb43e845cd83de15ac28e8519234217343db85d507ba1e223dbc49d09711aa63db88988a131d9c46c871f0d52142446c87670c9e1ae2415c82b12411f7642988788e8f2b7446f89208bbf177c48c4711958e258c5958bd914da141c605465791b2233c294870f1102195c2cb864f0e221d1c3ee88a6909f2ebc23589f68f8b2a5c51d8aef1762213c3e2479b99ee120c46c8253152e28ec577884f0f3511d623a8aee8fcf1f2c2418b1f157630545d18a610fce306c5dd82912131214e4298b1e8f3b218c4aa46bd97da2f2c35e847118011af658f88530d791ae659689f91b8a25940e386b88a13246444c8508870731ac129879d13422a1441e8b0911320e0a3dbc2f111a61edc3d08aa311c5193e47a887d0e2e230432788da9237234c47a88bb0d9923162458069199e06bc2294899934224640818aee91074b344d448658b322b9a0ecd35103b11f4e2cb8f988f9b1f4c611431ba502122446c87170f9a3db442c831b11310b4656189f117a62fc453382d116dd0fee1fd8ba890a72aec16a8a608f172c7c60d8abb0f16298241fc86518351f9e5308c1b23622aea3c8cb67157627ac5308c0117da022c429468b83c21a2a3a2c8c50f221f9c41f874511051e6e3cd871691eb4144523812290e721cc48c479d8f9622ec3ce481b9682022c4e147b794762e0c54b8507173111d63e58a3b171a2ea45d18a970f6e4afc148865f08e906a63e58a1f164a2b745778a8503522c24595859909911ede51d8baf23622a5a284cafd10522bba1f8c9651242257449d89431296258c1f884710a11185e0f089a1143e185c56e468b8d16246230bcafd107a022c68c43d5905649a40f088e30f420f522a8c5bd198d0b6e0bf8069091615449bb845105b643aa005c8730912071c00587b7171a2d0454b92bf06a605d4045861681731f2c00589b113d627344c589d7084a02e2005c1030016022c40d48e392f227344c5850713c1237e5af8a8d1456141c5a6470f9342287c56e8afd150a1c3c58482d11655236e0e388da90e7268456e887315dd13ce09a85d3017a13ca345d26912422394345894a9163078493488b090c727ac58f8a6117da218c55d48db92f22734552898a910330bc5bb8a6f17b627e44408bf705a22b2a2efcb2b15ba2bf441e8b150bbe2c2246cc5bd0b722b1a32bc9eb038e2fb44f58abb0cae2982469c94b11ca230466348cf9212)) (q (ReplayFast.packedGroup 6 0x317c7ba8d5302b62b72088c151005b019c0168113053a044416240678016019c08a815d09a64eb417387af02fe12240918cf909061ebc2448f6108de447c041cd090912020a0bfc9fb16f205940458d3e82bb04540a8c06702a2134c1518011001603fc269817f0b6e05743d4911d09fe1bea0bfc345118616f4377859503521bac0bf8665031d06a62ca8f590e121a8c37585bd0b160fe454c411580ce4eb400581190266045426981fb0352071417382c50f5e35746f79383011623943468978835327ec5bc887102ca06a20fdc1fb02a2057400841fb82a2019c08c82c5050e00442728e84838b28344c5890915762a84546812103ea06a60458d1a822b054403384d30229059e2a6932f274a07c47bc84ea822b046407f800b05ce0b1408a87af0f3a07d4745411580224eb40ae82c505ce1ea4143931b23220714444911c80cf0544005840109a6019c08a416583ea308a08ac489024634242478083822a020a091c7af1a12120c17382870fba04140fa8e8680cf00440b2815d00ce0b9c0bf81230b6e16f462b81f51579048e2418123223a1bac332818f0dfa059a0c7d28b084505fe08b8381072a221463a830b0b6e16f45474167889a1d8a0b2c0110f5205762a6857f016648fc3d540c18a32145c11480c1231d056e04589a0822b1ebc684848919f209ec08a4151801616ba09bc2171d4104c641c857e803b012400e400b8b4e002a08ac4831eea020a082c27b05b502ee12192b125150146028828e8017169400540b584f648c2058c5311451020e5778b1f162a2b7457e83ed08424982037cacb09f62aea034c06913ae117c4d8406988da11845aa400b8b46002a019c2d116bd00a69158ba2801702ec00580ff005201a40588483020a02d4129806f01060864019408380d202c400580ff010602ec0148105016a01bc1298483022a00ce019878a80df01bc58f411599f2153c1298483026204543c185190442084c2e7827b026e214c6328f74826f09ec0fa8c551ecd02d60088219134a02d43598642816b212405a83350a5a105a05acf590e121a8c05a852f0a622d1a091c3c3223901a601480bb0106002c08c937503c201a47e98123109a158c297813104320a6c01981f5107a391a098c1e126ea03fc9d687470d16185c47187a1011634d2091c00b010602ec014806922de00442a78213062a4d2c24b822707d101a69cb8287023201a400888d924f223249d580ff275a22c4934891b04fe3172034d16f062a07dc1544029817600a409180b100d20c72091c0290176020c005811902460a6c1ef855d20f2434c2c1937319b1048e07f93ad05ca0044387928107aa1a2a014d397001600a4087855909a500a60058083024620543bc910301fe4eb4014856b045203042b283670a2d048e9cb87a3001502ee005810507ca02ec89b410581624e5a05dd045110612e2014c28700222364940882b0e1e22041418d5118ba00a422f864e8163002c14d84d281070a5c005406986b6020a017cc0113d6073458f402993ae022c5aa401da08a0f9c7f4400b8016007414e8029005e127c241939700d20044129878b00de00ce0088cf70065020e2418011010501a6330854f020a084c3c18497009604dc0b38567210e3edc2c1402f80d24f7400e829d005201a489c83d723de07cc00580b1053a0f5c0fb802f08ae02ec9dd816b0e3246541f8402f810a4934017885a81773f8c99488a1080605aa058c0112502094c1b5870f04f60d4c0fd4069a20600740148287053a47bc0f9800b2496127c4d28069026202c4683812313f102c645f89a5050e0a0c05d81fb016213d45e98421175104c617c89a081770a1c14188bf134a048c0fd4069934a0f0c27f8fa3041a0542014c01d053a002c0148661272e01a41f180bb06ba4d1205dc36f017501a600e829d00524e5c405866100d205fc926938680d3002c014939706de04c2014c02922060594034813180221d1424740698e66123a014c01d053a002c8818029227201a4245845108a6204c0b584b921d600bc9164069802212249259279050e06a44408283092206047198da31aa2062c0fd402983ee459443d8029220621ec42e81fc8053122c1b1815b0aca076200ec00b057a01a41378029003a08640088cf7093e120c129878b00de00ce019813080df13c4592403384f60d843d984f115850076014800b057a01a424f89a509060074008879b0f1607d418d848300221e2c1b0842109e22f4a00ec00b057a01a41378029093e1ccc2a780b708ea0d8c1b2848509260a54109846f092e0f8418c8033041e09640c7801c80670574038806f01fa030c28c822700650c662a78493134a20b425e8cf90632268225ec54f134a3d6438484bd1f5e0f1c2be44bd93b21d5c4c2420f841e113c109449389aa47a42c1448583e24d2a23ac54f0ed6159c7db906f210e160a22bd0f708ad100e843848487e307dc07e885a826309ec09843d78a9e0e0e28c80b31f5a134a17ccaef150a2b74596859904fa16f43a64123917e0be45d88123159630342cc855085f322fc14180b1039a1d2c17c8857079619942cc87ed15190b462108b4c8163295c60380b116bd05961f2848b097101a62458029241a10042458069092205944509377234243ac8338346857b09bc01482d1063a0d6c00890ef0906020e35e879b1776) (ReplayFast.packedGroup 6 0x37c06e8e991012330472780e11d560314165800180b61a6434a85e703b60004036407181c22024755400981c23aac75783a3018a01dc0048dd700ba06ac36b85ff0d2a1b3c1e6837106ea3aa47bc843d08fe10347564009815e02b405380091c9e038c45b8cc1043e3a62004c07701c23aac75783a3015a070c1cd840907b619bc0ed805b001233040728e9900e23aa41ba8357047e08d42818e7904623a42038c05b198203848d08071097e04cc2ce810111250f6e0708eab018a178c34a83cd06f23a94756833b198200d4434439b9d5e068403b80e11d560e8c06283db0dae456434a843d079a0dc41ba839a87b7070c07084bf083a217a1ebcd9707ab0db4754439b9ef23aa21b6c1890bae38821adc23f046a39e45dc8e90864712a475742cd8fb23882165c14d1d59038607680e701c2350c140ccd91d3202b411a8fad1d21094e3fc8dd6849301946cb424185aa406427c41cb85be14e493f411b84820b2c37389a5139e0a04299824910c2046c4cb82df04a607f40e5857f04e60bcc3328659056e2602165c2810a66092443089a5139e14dc64d81ca8503265c12488610482046c90d82538e5e19b4124886104820ac408d42498b461cfc120811b132e260413d86f0848316840808252847b0a04407423b95860db44f8823d0cc63d74332864704762dbc59282d904f614c404582450442088c2e49307184d08f62fb8b24847708f459282d90b7a17dc0fa86650cc6305432c8f5d27562ea475e823b0a4a44d4613817517e2227c2e4423d964a0b642fb827b0cca191c6528c27047a0f54120423d964a27c41eb827b0bee19943318f5d0cb20b643238ca5184e0d6c1668c07049214bc60a85bf0d422dbc3518087047a0e6c89a82cb06120c8c0c5859107f5092632386a116de1b6c2de8ebd04922ea4043839b06120c8c2678c14859b2c944f8827b0bee199432386a116de329461382d9059a0dbc5f842cd88e605d416643d7964a09ec2fb86650c8e329461382d918523d4c1eac2210a3214cc93f41518b6e165c0a8436f86be210a088c473201204443d3436d801630b21b5c2d901750da62db926483cf079c3be436788ee12bc92e42e1808e0f743d842b3889e4d9a157c59f241a0f74441428580f642e2137c54106ad09b6170889481fb09ec13e8b1c817f0214059921d01fa0db41b380af017e09ba07ec0b30b0a4874136814301fa476426982850b561bdc9928369077e101214dc53115190a1626980fd050a3f8c26890f70fb244fc8ae921d02864c541b48d23264e07a47db829502d63624100881e850b43dc8ae82ae84b31dcc03640fd81fa114a0fcc25903f103f622784d304da02cc0a1808520761344182829b05560a1407e841b0f7909b6042848e806700cc5a0417da27e15fa059c2b309a2134c13681f70766463c04283fd08a605f405943639d7e10346ed42b38ffe1342136c26d010a02ce05983da84db0ecc268918f09a6050c05e81bf092a09b42bf854d056616bc15dc2950b69085e15d821f042e3a6a15dccdb042a330a159c0bd22aa0abe14a82ba84db134c2bd8fad0a31050e2cd800a825f050c13683d70436085409782af01f60f52157ce7b055e0d8a097c143042a086c1eb8299025e39ea0a1c26d07ae04e40a190c31f520dac15783d504220dba0a1c26d07ae0acc0a143e384223a1a136c3d704da4ad20a1cefb028637921ebc1391e2e05240a18dab1bde3fd484185ad1a1d09b613683d71e2e05246d5859f1a1d0f5e41a8f16825f3a3c0978143055e37421eaceb702923662136c26d0272167c2d08133003a0daa1b7ce8f0292364a1b1cd9302763742097c12f1d1d09b60e1826c850304e4470883103922c3a099c135026602ac860426d857e04e42ce829706d60dbc985907908fa238427a84f106c60a04269826d09a10dbe1b786271b690dbe0a4814d19090dae1b5813b028636d21b5cd6f029238021b1c64b03921b345894361963a27a40e68bfe86bb16ac0b3430b861614145e6435b8b1e0574422435398961fcc6204345884211dc23183ed24ba406c394872d0d461b549518828863b166492d431b8446242204fc3791efe027a097c143029205346e88d93025e32e218cc39f06e61c9a18ac60b0cf610441d686d123750c2e28287c085f309f413d8aec85cb09f413d891683cf33ec0f342db895224ca168c2d119b6087474340bb84f602ea168c21b043e32e215ec93f19ae052c09f8c9285533ae410b8cea854b3a9c1d68eae854709ec3a6429da3421142147c46b08da2e8c32a8b6684df110c2be42698b524e5a106c2d908e61b0410642438b6e405a114c79f24b908661a6851c841f105c213420d82ea31ba0fec89f243507ee337907a838b14cc92841a98d7e385a0c8c34d0442147200cc1010b62002c17384d309fa045c00c93290321063e2db87ac82ff022c8be415d84424b9a0adc0bd04d221fa0a8c27d0f19048e06b8cb4822b0bfc2c9411389fa13fc61041118a66472a058c53116a5020e3518082812b07fc5d5408387ee1baa00cc01909a6002c04184fd09ee16a444e4083810616dc2ca80950b8213f433681170b524a2c15240958a5e13dc2d4853116c1020e2d487c880cf14ac058402d8a9a48f200cc00b00ce006404a802d0222122468482e70f5e044c269848f0105044e1438105117e))) (q (q (ReplayFast.packedGroup 6 0x167409188830539010675680b71d56005c7538145123a24cc1e589390b6a24ec02091bf00210516205840f1d5e1f1c6eb413f816e19541ff831f1d5a0fcc0029225000a38fc6a18409002e0cec6608c910bd21ad421b84fd0fc504f61bc86f91a85048e00b849912623aba05bc3ff0caa005c00283391d5a3a9c19f831f016e12743ff83b307d616d4091813b017a04f47578453096a06dc3a78e4f1eee0b6a09ec017036a06fc24a816f126a13f449d413b8ade140c00f8ea7000a030c221824b1d62137c1d793ca82471024207840b1bae3abc0df90ab0b4e4caa05bc33f1982195400283391d4e3ab402b83f31d52048c09d8eaf076e0fac05b813d081212643bb932a827b005c06d87b11a8504ee180801708161f8406d8e4f0e06350a091c655000a0ce47538ea906020cfc75683f3002e004409183eb076e0ee47578eb1081620dc9e684368247048c2bd92da824716d427584df002208ea074c40f01b7416c64840af98e6375a020c93702c624ea00bc005027202bc727801701b6330200bc0171d5602bc72780e9096e3abc7568139067e3a9419e8ea7190219f433990452116365c0208e7881d302bc72780e9208a365a074cead015e393c09f8f891bad005e0578e4f027200140ee8017027241e40578e4f0362375c00b8cc1027a40546cb401781d2005c0a28cc0802f005c7528139000a07aa07ac265077e418a074c0af1c9e04e4071c0051b19036e6c68144815703343a9808c802f005c66080af1c9e02ac6cb8145009718f42d69188802f350c06d80170096012473c8d97099a3a141bc803f015e393c07080e30cea0c4c1fa8eac81c70de406680af1c9e04e42f8869921420f340c584a509ce388206dc13901b503861d283a31d620f6475740af827200141658cc1015e375c09d90391b2d036e0028fe8818b0de442340af815e365c0a48eac815f0b2c660800500e502b61ba83cc8157052c75640a7824225aa052c375060a3aa2038c8191c41019638a843d089e476c7544009895a053480688aa800b001400480711a85002605380af001202b40328e4f05ba3a6400292d481430e7c7544065800a330401a8ead0012038475584ad115605342f285e90bd617bc31b869f187238840328ea5014a0dc41ba80a0814b038475580c5015646dc04683cd1b2e0e7c1ea4065800a33047568035115617ac34f85e50bde038475584ad001202ac1bc90a1063246dc1eb40059d5a00240708eab018a02ac06d80e31a86393c25680051d4a0de4032818d0312365c710836d0416027e754843d073e07ec8ed406581b6350c0708eab000a3a941bc8ead01c6393c25680e51d32031485085f30d3e15dc1e94005800a018e19d8ea6800b036c6a1807701c6393c0728e991d5a00240708eab018a018c752800506e20dd47548305271e0acc21e8e210312066c0328c7f02f2365c07780f51bae106c0aa883a80cb0e8403084ad0c46188430d869f014a18c43bd827903a900160708eab0742038c72780db1a863ab400480ab06821a6434b8ff90d1217bc8db8d97013e00141948409081e375c0aa8064813f036c6a180e31c9e46dc6cb80c50156023404f80df831210f41058e2080c7038c72780db1a8603847558379007e0d0434c8ff90cea4d6c031893d1bae0fcc8f08d9681bb3884050d3911d51027e06280ab236e023445983d680e3037c96d400981c23aac7578009094e3ab2004ceaf00123a9c0508d4300e2393c07180e9050101c603b806101c23aac1d180c5034201c40918ffd01ba330407285771d3101c604f80e11d560e8c1158cc101ca3a641268e9100e21a6434b8ff90d1208c4754830106ea4d5c3c38355082208de710843d030a375a118c0ad0a2a08fc1188e788457068404f853301c23aac1d180c5015e316462d80dd0d321b241e6837106ea0dec1be83791d523a94182918f18d210f412a87a50901037601a85e707cd027e03080e11d560e8c0628eb101ba3a6407480e51c9e330404f8ea906020dd41e685570d321a5c11b868904dd027e75880dd1d32039466080e91c9e01840708eab015608ac04f87230d321a542f382370d8a32442a28097027221dc0a384090491027e06e8e9901d2393c0d080e51982038475583a3018a02bc29d853d013e3a9411b86990d920f342408371087a463a11bc0ab1ff2179c28088cd192210246eb8139028e0922115ccc1006a393c03b80e11d56076c2f183e681bb01dc03080e11d560e8c06282510c061a5436b822b12f606ac75182531c41028606f8e9901b64b5a004ceaf0012037475480a11a86036c06f8e9904a209347588e9117723362050ceaf01c23aac1d180a10be217cc2f3869f00e23a6407480e507e10286757800901ba3aa418380a70142330407280e31d32393c128824d1d623a44634851506e23e9c11f91b71cf2365c9d381ef046d028613a8e9901d2037475480a101c23aac1d180c50736178c2f586c50d3e0f341e883711ef210f423f8481081214f48d084e31d610fa60c48e2087370fa472740dd81c23aac1d180dd0d321a5c2f3868907363a6406f80e901ca350c1f8ce4f19820fa601a83e791563ab21cdc0e11d56093c751839b1d4a087c1edc33b19810e6e8ed843d0882171c71040dd81c23aac06283cd06ea350c06f88091d3100260708eab1d5e0e8c0048d4301b6) (ReplayFast.packedGroup 6 0x5c002833b0672330475580c7192200bc2f181890c16393c4b48bf91d5e10240da83c121ca030c758824b216d02ce21e818281433a649688eb0813f00042528017025101ae19f8cc080970dc41c780a1079900e60638017192200e42f48eaf0c6e2012020ce91046a3a62017c1a3006a031c00b800319220dc41ba85e30bd63aa430d869f272610f48c78cf3073a3ac42b883d0801f0674419840f013e18c2004ce210002129400b8c910bd218dc61c804b1c9d000e64880c7206500060018001000a00241c686f88013000400180091d4a00140358cc1067a01cc7568ea71bae103c81c815f1c9e003c73c84cd00820f7c26b85b5003200ba020ce79099a0bf46a1803f076600141f58371061e19c433d8837065a3ac426c91e70471003e0358cc1000a010481c815f1c9e000419e8ea71d5a01cc6eb840f00060ecc004800f07d602cc1e180dd17b613ec8818bca81bb167426880dd024a2efc0e689ca824b13c427a836081bb2be405cc4f115ed02ce2cf84d104d1003e000806b19820cf47538ead000a01cc6eb840f208a393c0078e990af602cc0f684df1d5e107c3ba400f800a01ac66080731bae41147278d430192000419e8ead01660674753840f002e3abc15283150952003c318827703ad02ce0358cc1208a393c00085b5067a3a9c7568005008201cc6eb840f1a86000c1d98009016613448df813b0d6608ec0dd84f11c4206244f540b387be021405c922c80d7350c00b8c910bc619ec03592db0d220a1c02a800300123a9400083df09a215ec75887811d4e1e0c91340038006012604b8d428007007c0028041000601cc004834719823a9475482ff0002005c2a18c91018e0ddc2f18e730cde132c2668e7900aa3e148ef8e4f1d22062411a817b1c423a6475881b704ca1bfa001cead0006012402a86908007375c000804100061024206840f1d5e3a9c1db833d016605bc0a192de81671de4178859d066d000e6eb8ea90166005c000833d1d4e4d5c3408f9d17f238840048ea500821c4c0af8e4f033a049400180dd02470dc41bb90f91a8503769ab86810d6a19f433980091d4a0bfc00b8d01061e10f427e820b087206ec19140b39bae010400b80650bc6182c5fc8e210e2643b40b740659982005c0b140098002010400b8057067e0ce47568cc11d4e00246eb840f00ca3aa406d80ada0ae350a032ccc11d4e3ab46eb840f024600143ff830507660c941f580b30b6a04ec0d9838502de0bc2004c001003e015c020800500121ffc1c5830507660fac19280b302b64342004d0f71d52010400080ad1c9e03dc19c8ea7067e33047568057002e388482b811d1a86036c0c48409081607e475785a110d9000675580091d5a12b4727800100ca3aba056c0571f0900260008eaf001201960da800503c500260328ea51d5a3aac00b80051c9e002419d80731d4e375c20783a102560674125809f0d2a1dec404856f23ca3a6204fc67b0c160ca4009812480133aac72780d700023abc0328ea500ae005c66080971a860024648803902de17ac0df869f06da3aa41cf80ac812f00147eb403981ae005c01a8c910bca17a42f78637011a442461c837101b9000675583a31d5a129c23780651d4a015c02080170002393c7c28dd7081a025c01c8cc10676057c20f89328073103400b8038812f10340d580170c161b144b4847f1c4210f438a403981a60e8c25386950d620f4427f843880033aac75684a708de019475280570082005c0008dd7081a00e44998713083e388419d814d12d100e67568dd7081a070c253801702de0cec75383150d6210e434a84ff0e45002602080170e260fa446e400183423aac06b83a31d5a129c0328ea5002e00140398cc100b6000439183cd0ade0dc471f8d4300ee00d464880090bc605240ed40018342035c00b86990d3600042f38637192200e43b68d4304ee39e48018e9880cb3ab47558017000a019475784a70746027c72780971bae01cc6608129a78a17ac34f81d4812f068406b83a3094e005c20681dd012e11fc21e81291c4225a430a869f028904a600b80f9027a0ba41e681b90d3215a4751860f05c604a20eec0d70d961a6c0a2c13d0799027e75580651d5e0e8c75684a7002e001404f8dd7081a05140d58e210e2a06bc21e81df08fe057c3648cc10bce4f120a2c0651d5e3ab4755809f1bae103425383090082005c4b486151f3a1adc2f48439278a33040af8933256617f204fc00502a6439a032c09f1c9e41140028309013e393c0ee8dd7036a3aac00b8cc1278a077c2f1860b0cde01947108bf90812050c0a241dda31201cc20c409f9d563ab425680d7027a077471080f90376480404f82e883bb001400b81dd1d563ab425681e99872052a0eeceab027a07746608ead095a035c31c869f079a0f4c1d2839f0ade3ac475485771d320a240f441dd861201ac1a541d5827a1c9a0b1cc911a86055696d90030d2104f60028371027905366608017000a3e742f48c9102973f5c6a14149849609e41468e98828b126421e801719824f142f1866f23b63aa41de92df25e6128209fc4a9222222aa091c01707220e2c6a180db1d51046671f8d42816f12b42538e4f1d5e0f047c5404182323ab405b8eab002e001432a83ff063e04fc020833b0246051425684a71c9e11647574145928e13f44a541238b36)) (q (ReplayFast.packedGroup 6 0xd0425384211c9e3abc19784550aee137c1328e98809b3aac06680011b2e00f400b8ea906ea02342f886050212004c00b80011b2e00f47558ead1d520dd40018cc1019a02342f9869f073e0f342108df900c5004e7558ea5002e00046cb8ead214217c430280cd07ea22d400980c480733aac06680011b2e00f400b8ead00723a941fa90a1018a17c400982fa807315bc75580011b2e00f401c8ea906ea0e7c0554039809a3ab42b78eab0002365c01e801700723abc25383a30eba0f6a01cc04d1d5a3aac08c8e4f095a00e41ed4119809a0c0c1ed80f7810a00046cb803d002e324400183711ef20acc21e80411c410136756856f1d5603340008d97007a021c00b8ea7074202ac1b883751d520214182810f1c9e03dc159938f252e3884200843d009a33040208258809b0c1417580bf009903de7558ea707423ab42b78017000a3abc253875d07a2330434a831501ee375a087c3a10002365c01e80ab06ea3aa41b880cd002e12b43bd869b0c6e074c61c81a11c420acc757410b8002365c0c684ab007103e603b80011b2e005c00280f1035617e4987824b0c1a12d42f791b71c9d01060008d97031603cc2f1861b02f200140d381a51d5e3a8c1de83510582010207bc15903d5037e6eb80df0c0a00046cb80f1031a005c19f8ea5116a3ab206fc0011b2e17c48db837701bd038600b806c819700046cb818701e6005c75680cb116a330406fc33f1d490376002843f076600046cb861f02ee037474c82ed04c621d206ec0011b2e03cc0cd861f02f210f4002843f01ba3ac400b80d503a63ab4252849d1d4a00046cb80f30766005c04f88b509521804757867b09363e842048ea7075e42ba06ec01704ca09c474c80731d45032e0008d97033620bc75580cf08623a9424e843d1031027e0cd80011b2e03cc6eb809f1982033c23c84310c3e3a940bc80b3887a127204fc0011bae365c0798017067e3a9445a86010c1636c404bc33d1d4d01ce06a81d080bf0ecc252800500be393c0d784b5049601cc0d590f51bad01ce756807707660214002807301963a6400682ed05823ac475185c508263a9428c87fe80e7102c1d680611ffa45647fc843d19021274752405f80ee0eb403080011b2e005c00281a1019206347f281d3049618d421f860f036e375c208930e80af00046cb84a503163ab40008d9701e60eb400b840b096210f424e8ea519024a8445a405588163ab201fc37106ea046201dc01f000a0f4440485711d32017c75840358002365c00b81bf036a06ec6eb8e4f1c42061c4194027a78a411c18c400999824f142f28f970215000600280271d4a00d46eb80f700023aac09e83ff23c20152000c0091d4e000419e80648003001400083dd0df2350c2f48637006a375c25280170076393c61c90f71c4100ee0d88153096e333a01acead0002129400b8005006a03e4710803b007e3aac03285e30bd2182c31b89691d5e0f7425b86f91c9e30e46a1403f8076330401a80f91c42002475380271d4a005c04f93c5074a178c758860b21ca10245fc403b806a00140879038806b00ec71081a3006a015c6608e4f00123a9c0138ea50002129400b8005067a3aac09e80d71fae350c01f81892151015e72780271d4a3ab400084a5002e001402485e90c6e07a201ac0271d4a000400280351d5e12dc755813d208a015666080dd029500d601d8e211d5a005c00289691f3a17a401a9041198100d600b8034807743b48ee8eaf1d5a103408f80091d4e009c7528001094a005c72784bf067a33040b7803b009204fc2f486b5086a0fcc008811d0306223402a8018809300ec4554009804e0ffc002814b0012000402483dd1d55002675680271d4a005c00286f91a860024754837700ae375c8f08cc10a86324406d85e30812102c33791891d5e22cc72781bf01bd015e0048ea9074e001437c8d43004e3a941bb8ead002e103c8578d010d0210f47ce8bf90eb63882004c0050df2350c0248eab064e3ab400084a5002e00246eb840f00ae0a9425b8e4f00e64ed47104073934630e2004cead004e3a9400b91e1198232442f1867b19023abc9a9800880af3ab40138ea50002129400b840f215e1a047ce86cb17f2388407c92011d5e06ac059847e80933ab40138ea50002129400283a1027a033404f83cd19821a640398ff926b6375a013cead0002129400b80271d4e012475590571a86015c75480971982324406d85e90816103c31b8eaf1bae12dc0df8e4f18720b3204bc049067e3aaa02bc0491d560cfc66083050716021482b8d43004e3a9c02b8ead002e32442f185e90c1618dc35a809707e60c9426982ab01ee03e46eb8e21081e2fe204bcead0002129400b938d086a375c204840b01ee46247579201012d012601383c700920d2204bce211872393a024c3c70002001481c815f098100d66488048804f0f6c01383391d55009e04b8d43006a009c1818001094a005c64885eb0d3e03741b883751d5202141dd8f79244e03843ae856f024a04a62b88eb0824b129400288091d32099414480c281c300141d183a51d5e3ac4243848d0d4e0cda06ec017192217ac34f85e90c6e031c00084a5079a0e8c1d2839f1d5e3ac47549201010a0d6c7108e99187203847274027804e00be6a1833b02a9009e07b8dd701f238840d1807900ba009c7568001094a) (ReplayFast.packedGroup 6 0x11c06b80c901aa3aac6a18e99009219c433d8781012d01260018ea905fe00046cb83f50086049c18684cd06e2014473c404780063aa403e819f04ba00ec66082ff0002365c1fa80431ffa19d4091830c8077016c0678fd9009100e67568eaf00063aa40008d97000a070401d83b705923a4401c8ea500860fd417f80471982016c06780490bc617942f3866f0ce60c341bb8d4300fe0ad475882850e42066c0ce8236808f00046cb8ead00723a941fa8eaf00063aa400b8005008e3ac47c782b51a8602041bb8ec101e63882023c0011b2e00e475280431d5e0704002803b076e0b2474881c300063aa412b8047055a020403f8e210fae350c39883770bd9014e1b890f8808f3a64748825700063aa42858ea50ae6025c3c084db245d00e60008d971d5e0704002803b076e0b2482b8d43031a00e411c403b9d5a000c75480011b2e005c0028eab0026035c2568d430076330401b802711563a942f5804180a61a7c025809080773ab475580051d5e004c6a1807f056a3ac406b803b1d4e000c75483010ae220dc7fc86990ef500ee002807f056a3ac40e080031d520f0406182c904c63a4474c8575022a0cec75240138002365c0c680128013007c00285770ae23a6422d8eb0800700046cb803b1a8601041c78ea5071a3aac0018e2101e6001404780011b2e3ab400b80470011010601d8d43000a024a001c07100823aac01d8d43069a403c66080d30005010601d8d43071a47a201dcead0002365c01e803b1c9e03240c6805900263abc0208e21089e127475283f526a6375c38084a523b216941f040418076393c02c8eaf0002365c0c680131d5a03cc0cd809f037e0104302882301963a94319849d0c3a0222020c63501b900ee75680850002365c00b805f1982031c648803b1c42062c2188041002602cc752403b80be330400b8ead01463a9c64885e90d6a179433985e30cf60d3401d8eaf0002365c227808d093a3e34752840907ea0bf48f6843709de049a046c34d00be00ec757844f19823ab40518ea7077a031c75593531f3602346eb40a3869a017c01d8eaf036a33040518e21089e0602051c3070002365c0c580f680bf017c19e805f06763a941dd8ead0002365c755801306f2062c7108f931bae01c406683a3081a03e202fcea71d5a00046cb801700be0f1c19f8ea507ea028c6eb8159014a3abc2058c810cfa1a047cb86b5232e10dc7108101261502960ac80ea81473a9c17e80011b2e0fd40e1803d002e316462d840f014a02ac85780a305dd02ae1fa803d0cfa1a0433986b5061a10d4232837f1f8502966418f9f1901017e7538ead0002365c00b8eab002603340c58e211f26375c04680a51d5e129c02f40a5889e0ef47cd408d8002365c00b84a500be01c6757844f19d9017e20780f1074206ac18a856d0d2a1ac465183d080b30d3401d80011b2e3ab400b80c903420634254801303a60cfc31a8ea51ff2320404b403b9982031c001cead1d5200046cb8cc1006e005c0018eab094e0e8c3ae805900760d2a02ccea9077e04a201dcead00063aac2538cc10746005c0008d97006e01b42f5869f079a0dc48c7843d19823ab475580011b2e005c01b806d0bc6182c6418dd700ae17ac34f84a7074600ec1a440578002365c0d881b700e2393a001c46f1d5a00046cb8cc1006e005c00283b300ae000c1f5806d0bc617a433d860b0d0e1ad46418dd700b21ffc19c8ea7054a102c09d832f033206f426f85f51d46145412a4059876600141f58ead0002365c00b8ea509a20fd46408ea7244e100402c8e4f02e212a449240598a0615bc0428017000a418c12585531d620ec42a384d9234210243598436800700046cb8037002e00141b8838d1a86000c0c6818b1c9e4654710405787ba330402c92db0d220ce40288ea71a86017c02b8e2080b3129475680011b2e00dc00b8ea5080e0fd403685e90d6a10ec1f284d109fe1bca026d05b00d900e6009806b002600046cb803d002e32442f185e50cf63e5c01c804d21463882026ce99003e013402c8eb10a321ffc754808d01430ce4753408d860220da02cc00521b5013674c80590002365c00b928703de041c0008d9701de03c41c98dd70a2e06dc006403980b200046cb803d002e08d474881ef020e09ac11780ef0726145a009c0a125b602846608013011a01640008d97009a03cc710808101e2375c00380ef00723aac066803d002e00140018c9106e20dd42f38ea9060a0e4c15981ef1d5e3a441d1810b1c9e03d42d98eb11d4606b414240a180723aac00280a50ae215dc05040a59d56004c0468059009a00046cb80f11bae0cec75383a11d5a404c727803d021e0294055408d8072021c0028e79047208fc9698e98809b00046cb803d002e0134660903719210136009833b1d56004c756804d0002365c01e80171d4e02341b880af02121804304861b0d6e0314757840b094e10d2062c3050002365c159938f252e388421e8c7f231a393c0d282eb1d4502be75580cd0072013400983051d4e0e8404680af018a15c42bb8eb11d3209948f240c59d563a9c1d080cd0002365c01e8017261102be1b88ead002e001425284ad094e10847278eaf08aa06d4159824b03ca38840ac80ae811b3aac75383a11d5a013406680011b2e00f400b8005011a02ac2f885f31ff2181434f8109079a)))) (q (q (q (ReplayFast.packedGroup 6 0x9e111836a803f0b6455340179242022c472401582fa1462009d3251c31003e5988c0f039a27ea006c47707da10842db859924520084121871f0f4e3d840cf80d70d5e0e9412e8771082900260058c34800f2b940068009000e28cc54882d50b7a046c1908b98801b09ec2cd800714662a4416a8b9b24fe4e6c2998221044614645ca40098a562e5c2988b370a4a2e54003827b14662a4416a939b05e609041108663269614647ae8b9b0a6640aa003c5a102022e62002cb7d126a10bc5de4003812a28f2000c00500063aa400680131d4a0ce4755803f002e003c66080011b2e00dc00680131d4a0ce475580d300da17ac34f80031d520e7c75680071c9e0f341e784a71d5e06d40044013801e004c2f28064802700046cb8ead07ea003c66080031d520bfc01b821d1cf20014339830d06e20ddc91c8d42801f003419d8ead001e3aac00680031d5200046cb80171d4a010c17f837307ea0c346b186710cee10f433786b50fb6140c008843b086e129420480b6801f0cf4006c015001a3a9c0038e4f00063aa40008d97002e003c75580131f12330401b80d30099004e0078eab002a3a9c0018ea9094a004c8078d43019a0dd49e44013801e3aac0018ea91d4e0e9c0098cc0801f00540068ea7000e393c0018ea90002365c00b801f094a3ab400781591982036c6a1935720ae1a0475286b51115007e00a80071c9e00340018ea91d4e0c040008d97002e00147c48cc1006e3ab406d8d4326ae027482b86810ce63a9435a893d07ea0dc421b9239003100560038e4f001a06c400281e31d4e3ab42058eaf000e393c00680031d520e9c25284b71d56004c6608159001d004e0038e4f00063aa40008d97002e00dc069802700da3a942f5869f079a0dc41ba8c6d1a85003e00380e31c9d00367538dd70fea000c7548ea71bae00349ab80011b2e03c40018ea906020e9c00b80050cfa1a043448f9d06ae4f3c8dd8bf9278e0a7c7578e211d46020415a878522ed00360008d971bae000c7548ea7074e005c1b8800d1d4a0ddc6a190f919821fd402190af0d021a147ce85eb01324c3a006cdd7001a3aac753800f1a8601ac0018ea9002e03a4756400f809600361b880031d52001c727837506e6350c6368ea4800f001c0068eab0956035c0018ea9075200046cb800f1d4a010c17f8373079a1a6433a934f1d59003e0078ea7001a004c017400f801a004c6a180071d5612ac06b80031d52001418080151d4a3ab420580d11ff2003a00ac0031d520c04003800d1d5612ac06b83a906e60f3434c80351ff20342007c6990091003675680031d5201f40068ea5000e0ea40d0800f007633040008d9707ea0bfc00b833d0fc23a9a007c007002a003c00f8cc0806b0154003401f867a00d2007c0150496001c007801f006b0154753401f8002365c00283b51d5a320c00f8dd70186000c75481b726c6015a00ac09b002a33040008d97001a3a940218007002e01b42f486b51d5a12a4445401580063aa40068ea505fe001c0008d97002e0cf475382251d59003e7ce85e9013600046cb800d1d4a010c070400d801a003c7108081002a06dc03580031d52001c1d481a10002365c00b800500b600dc067806d0bc617a433d866f008a18dc12581d301860ee41da8eb11d4e0c049ab938b08e215041ac4015800e00046cb80171bae00546608037019e01b42f18315014100560018ea901be02b2007c00700063aa40008d9708822064035400d8002365c0c680ac800f000c7548007074e0e7c7538eab001a0ce4752400d9d5e000c7548007073e3aac1d58eb11d5a00046cb800f198200dc45585e50ce600141fa82ff061a0dc41bb834f1a86206403f8e21037600540068e911d3208cc91c8e78801f000c7548007074e3a9c1cf833d1d55001e01e8eb100723a8c0cf8ead1d5e000c754807d0002365c0028007198200dc06788ab00a617a412a8637002a010401a81bb1a8612b47108eab030e10c482b8ea4800f00f475880391d463ab475780031d5200046cb800500b2001c023824f04aa3a6400a913f037639e471080f3030e003c19f8ea5099a0bfc41181270cf21822007c0011b2e3abc01e8eb1000a00e47518059000e011c12a8015037638840c380f3037e375c0cf8ead002e3aac25687b5001e018c75240079d5a000c75480011b2e017400380611bae3a9c02f8eab06763a941fa837300a1017e030809680b33abc1e28ead038600046cb801701ae032406a8eab1a863a6403f800d0af606fc801816b067e0b8473c84d71d4a454c26690ef07ea249a023c03d1d6200e4751819f00063aa403e80050dae18c40208fff1a8501060cf80011b2e005c0c6801300e6327474c403d80723a8c0cf8ead00063aa403e80011b2e09740238ea50082350c01e80c9002601ac029c05b00a5010601c8ea304ba067c75680031d5201f40008d970082330402d8037019e014e7ec88aa8083011c75280391d460974756833b1d4e0184020804ba0ae3aaa020c0031d5201f400280d7095a01049cf4049809638fa023c0391d4609740cf8ead00063aa403e80011b2e005c1fa803b1982011c02e80071bae01246a1805300a3000c75482ff0002365c0218017061a19c433b866f0c0e0d54084843d030e0614710404986ee3b02023c0031d5201f475680391d46067c12e803b1982) (ReplayFast.packedGroup 6 0x88c9978b2a808b071c022916280cb33d43368064811b165c29792408067083c0194089867e1342042c14302c9020e20587ee804b079c03686830049020615d84d280ff0b9c05f92fe80db01b45e3807f09f62f4203fc07f00da2f1c297859715f2050c2d08bd5148209ec8d18ccb06d211bc29992511692119488f8bbe80ff01b43aa8bc680db01fc49b806d0476020c5e884a301022dec5df406d80fe24dc57c827b010a2f442518143177e2f5494685b70cda3f4c8818b7f169214c4036408595f209ec03f89370ade14ac1438085177e073c7e98b7f0236166492a81e118990216295814301022f5433685b71fa601545bf806d169101fe57c807f09462f4413f852b01060a1c2d08a4115f2050c161849f17aa31745bf89cb08d60da2041c4ff047501fe5df807f04760204333870b1eb210b42c68b7e8103050c5ea8af90bee2a7203fc9cb00fe1684520407f95f22efc0e6902f0cc63d74332827b0286127c5ea8b7f0b6e468c2cc888f09d21b1c5a481fd179d012e0408aef00961674574404b809613d4576404b828601fc0254081810213dc574407f95e2128c003808115d2168450893b703fe0004161807f121902062ce804a80ff167c570899b14ed012e0258ae709a607cc268830915de16540a18af10b6e00444c89103007e2b42025c4fd15dd0036025800c80fb09f42a4407b8bee00e203cc5270b2e174203bcdd3021901ce1888b2e80e3050c173406b80a601ac5fd40538c2601c45f38fd309a22e3c08d9103061210b45ab8f590a62014c384407189461842035c143161616d40a1827b057e29442ce8bf30de22aa201dc21f026d005e005814312ce246416c85b70bee09ec33286590dca00ec4968599002e258c292831b263e3dd42c788a50a1e128c4b24017807624b42cc80171232002c0a1896705b216dc035886f09460dbc4a588e5041a250a035c143002e246413d806b007624b4452845d0892250a01dc0171232002c0a189670bee199416c88e5007625542cb81f50a5e1d4401380bb128622e44b1403ba756005e48c800b0286259c13d82d9124214c400b803b04420c6c93f930712c501b62cc90a680d7259c48c800b05b2231c93f889f08f501868fa831d0a22176c947404f8b6e0a8a025c04b0202018402781430fd5013e0358651009e01ec03681430f850186030807100f201ec02782cf0a6601ac332902d04e615cc2bf87b880e301ec027806b0ca201b6443821527350186030865d0c5a013c03680390d861da2036c06b009e1e64394921b0cca128c96285730fbd0186035804f0f321ca490d86650ed232f496280390ae6128c030406b80da050c027807100d501b6323804f00ee01ec26981f325f501ae323804f00ee01ec97d40638a3e4a52027c04b009e13fc40e404f8ede013c03191031019018e27e804a809f012c00c81f30fe2165403c807d00ee01ec195924b0b6e16ec2dc8c3b188e209c400881706ca0acc109404b80f201f403b806b00da02043a1804b0fee050c41385b700fe207403984a303c2201c23381c9032618ac312862f0dd23eec2e080631c7a314461e881710020d7c027407f80da012c3fb84fb1fa62032039c06d00961fdc2978531101a4eac3f8404b80da02043a1806b009601e403b846b0206065431486a522c6167c3fe406d80d601e403b807b04f601b403982450b7e064c316866b205d01b613d806d00d6012c03d81cd038e01fc041939b0071020e025806d00d6071c03f827b00ee01ec040814309461d843ac82df0a5600ea040cc95009501fe64a873c80e71924334902e80e301e403d827b03ea22b43ea91350bc240b2036c5a1009501ae3b7827b009601ec2d0876527361da2032c5972409018603c807b0fbe44d440e404b90420194465807700f6012c030864480cb1e3c41084a3112e1b0c31280619eda1f94410807900f644d4030406380fa01ec29285130b0e1702030c14311a9017e4d88add039a2d7a02ec5190fd2147202dc05b09e213d44a9405b929e13ec4ad40598aaa4e1425d405792a610ac5e440158b2e2192005c01500163f4c02b40158016005402c8906802b017c47e805d1202128c01c842102360054482910311f6148c02d890300c2242c23b853f1fb608a41b9836680c3166c005405f8016167c47f405d89e2240c02dc59d00150056005801500af24042788056802b134418484d311fa002c02d89070b36128c00a890b0072046c299859f11fe1084114405b8016016627a80578b3a240a005c909001613fc483400b8016242c02b88ff094600e423b8909020223a494e88f880af242402b89010022016448383830a9a13dc481405989fe242202bc90909de16a448140278a4a009a02ad0bf0516422c2ce82ae809b11b402640538b32020a028c5b702d901362988388809714ac89140498b96164495b4047a6023f1455240458d5619b48bd40438cb20572020d119007f0cac0c88330807b0c5c268403ba51647cc332403994fa00e4555803b156213c42ce8aac807700e427e8aaa807300fc01d8ab10072215201dc03d04f6010401f8a051fa6001c2cc8369007501067e9811a807f16840808ab0807b14c48818a888077166c55940399562002c00882e700722aac269886b09fe2abc88180be807313f45584037986a0b645964035898a1f4a017c26b0181)) (q (ReplayFast.packedGroup 6 0x36e000928081af000493440d580022342069c001154103460008a84819f000458a40cd80022cb2065c001168103260008a2a818f00045a640c580022dca061c00115b903060008b76817f00044fc40bb800227da05cc001165502de0008bae816b000450f40b380022cc2058c001186902be0008b78815b000456740ab8002303a054c001176902960008ac681130004546407f80022b2a035c001141901760008a9680af00044d040538002262a027c00113f500fe0008c32807b00044e6402f800225e200cc0011385004e0008bb0802311bc25c4001820200bc00c801309ee000426981f3007a0814008801300ba14c4295910316d900f600984ff14c900be00c84d30022050c881807e805b09ec13e8b22805309ec50e40018026050c00084f714d1000600981430002128c27b84ff185500060a1801900261b84000858d09ee004c59389f318120ccc05a4001802616c416288e7000207fc5938c0912be09ec21990348033004c27e805309ee296a009c013020200a40a1801903e613f42ca805300d6298c512804f12e900a600984fd020200442d88655028616a401680291eb21c2435d802f0a2e14cc9d288bd254e044a017c11b069a0d7c00f830b088900b60098101002200b427e805309fe297a009c01109a6440c01e84d1005e00448b284d303ee16ac02b85a909a20c240f98fd32206004c05480a50abe15841358295050e4b6c0448edb007e076484584c0814b00442d580570b5213441848fd300261464275833b09a607dc0a182871f66085c1ca8381070e1c12009c0130021027e97f80bf05a63ecc422409b853e219c290403f828616c42ca822d03f200cc2db803e80d713f40354093963e27ac0a18c230126300404d8aba8127024c0a1809f003e11846118abb0bee05d424f86651746120c35d875107de111c3cb86dd19f1024e0a1809f003e005c0e38abb0f9a02940498ce6814b050c04f801f15761f346718ce68147431c7df40a18206458c212814e813f308c55d827b118e11bc2fb86650cb219b44f585b708a605cc99b932d18361624890828f19f2170204ec25b003d026e58f82d9094a09ec94586650cc619647ae809b16ce027404f87b313d5027e58f82d92516026c5b386631eba33dc04f8cef003d027e890846f1989027658f82d90b123f04973846f0d3a448441f409b8cc63d743328659163e0b642db84a50a62119437585891f824cb423786d30d39025e04a8091012e02e204cc6550235025e040809595fa00440a18aff09fa2bdc26981f30b6e165404a84d115a60c2401f8992812b13f48818af681231674036406b80a6286202ec2df1996458405d405784060242017c05d005e089c7d6401f803e167404d8095028601ac04b809916021c6c5f48a49171209ec665859906d2072c299805724a22faa04cc09909e22c0a04cc09b013213c45254099812e026404e846b09e22e2a04ec14300d60b7c2db808c812f050c03580950132026c24f865500ae02742db809f14962c0c39b8096813f050c03580950132026c24f865500ae13c404ec5b7160225045f48a49169e0b7c0e381ff0c761624425409b8b42007a04cc09513a2007c278859d13a501062968c76803f01045848041012a2fb42cb89d7028601ac2db81f5009e2d5432a8767003e023204bc2df01190256020814300d616dc04a809713ae2fdc7e9827d171a16648818b55248a1d3204bd1031fa6025404c809b0b42025a04dc09b09ea1674581409b84fa3f4c04c852b1fa6026c2cc814300d6196c1b485a11405026e0a1806b0b4228c4487859d171502664d38b3508da26da04bc287028601ac2db8a4d160e09ec05882df24820b9c62f4095808202044eb8fd3171a16642518be5028601ac2db910316aa223c3328aa70bee2c22020c10109fa01040298a488083025402084ff09fa440c5f54041812e00640f9814300d616542db801109fa13fc5f58b530082275204bc1010022059c27e84f717d2025600884d303e6050c035910306ba165427b89d31606013c5a8409382062e8a02bc52f115d014e029829f09fa004402b81431642024c3b18f590e121c1c32c8f5d14fe045c0d4409380a613f40a18b2100ae2bdc53f82b9093e244a02bc05309fa13dc2d48b1880a713dc02b84fd0022024c0a189ed012a044c9d2854d225a0d7c6018053039a0a842d48bcc812b00640f984fd00ae050c4f68b6908da004404985950dde0254326818f0b81025604586a1048e09fc110932f1841024e27e8c1718264d34139934b04424e6c55a405789ee0b7c14f801109fa16c404a809304e6015c4a2872501fa42045fe854d265e16040f885a90a9600a202bc01109ee024c13980570afe004427e84f701fa024a02bc01109fa0b7c27b809500ae32f4049827301fa15348408bfc80af0b7c33192a500ad024e96291a324fa14cc02bc6670e163d6433282df012a16dc27e859509fe015c04b8093247a2d844478bfc80af16c49cb85a90cfe127c02b40978cce1c2c7ac85a90cc63d742e184fd0b624cbc91e830b025a00a40fe85dd03de006204ac4fd13ca13fc4f4802d0b521cd44ec409385be16c44f2809317fa0734892865526f5024e3af8c12812307c428c4029866a00a2047c08f0caa2b72047c14313423f4c58f8597166216f40fa815109e20cac596823b0442) (ReplayFast.packedGroup 6 0x1c4007c5a1000100262148425000d00060008fd30011000601a80eb002600dc00785b70002165c00b85c10cda006489b81c3205d006601b800f0002165c064400f82860064007804f006a02bc004808b003e009c8bc8c3f188a10040b081e0803f02140a18019001e02ac0278017000200d4057852d01aa00dc2cb871f20a218b4349802f052601341e480328033050c0278017000200d4057852d006e165c0099137038603cc056871f20a218b4042808b06560b1c0c94013806a040401b80010032007c00940378012023c06840358caa002200cc14301d6005c000859701e20a1c01a8019015e021408840198b2e006201ac143009e0b6402940338b2e1c7436f918106561d343e9913d01b2131c320402f8612009e1ff8008803f165c00b85b70e3a192400f80c1019a05fc05f401f8b6e005c2cb887d00ae05440614013828602cc057804f016209fc17986650c8e0214350400d817a3f2a004c027001a005c00f8013019a166413d8143001216dc01b8f74803f007c00b8027005e012c0a180a905060174019865b205a14cc2c4866500861462017c017004e16640178057028600d2017c01f002e0034013802f028602cc2db80d101e200fc0f981f509a6000201fc5990e2e3eec7b3803f04420fbc0ba8219089500fe2e0864d0d423d9c0618221013900be0a1802701e63af4332802f0b5602ea017c0e92039007e0a1801f005e01440614035809e196c029401f801a00bc01a803f0b32005c0318665003e14dc07b8cf5038642fc007401f803e02bc028c4fb018d007e0068051003e0222028c017004e0b643a04035801a00d401f402f807e00bc0068035815203e4019c04b01c20a0c93f402f807e005c0138599006614dc017803500c61ca490d806b0b5a009c2cc801700c6199429b86f501a601443d3803908de0a0c67a91050af100d6068802f807e009c0068033044616e429b859901e200ba019c599007e02cc02780ad0b7209fc1118890803f440c037400d803e1d7c006401f82860034019801f01be00d408d8027013e4f7424140358236009c05485990dd61994089401f823600cc0068143004e01a4054859904f600d49d2932f003e08842dd8f6703e6134c0424069823600cc006806900f6440c241407b8b6e009c070924080d316dc08d8033001a009c2cc86eb0cca00d49d2801f00d201ea01ac109001a440c07a4033801a031c0a1800d004e07d4068807f007e00cc1118087002e00fc8998035069a0e6203fc04b001a009c0688143016616dc02b80dd274a0d3400f8175021d00ce0fa800d004e034411182470c8a1b8c0e2863e803316dc2e0864d0dd619942fb810722f9003603f8027094600340258019021a001c13d80c9039a0d4c26a8fe3236a30f2006c07f004e032c06180570116128c06780570b6e005c2cc85c10cbe1c7c31686eb0ca200cc05a8095032e040c0064095816a033c02b81c9001b00342d680948197128c2cc80c98b6e005c04fc6eb0cca17dc8178053039a00e203fc143009e050c0548599016609ec01380ad0f66128c0554033853e038c0688895056e385c0848a7b007d009e298807f028602bc06d80eb020a128c26984d103ee0c2401386a3006616a42d6810b013e042406492e104d901fe881852f000100de01b807e818f440c00040338196046c0198ddf018d04463a681112496314a01ac03f01be00d2073cfd30b52167c0734113801e40ba087c599021d0446045828701e2310c3a6410f88ba3dba083c08b011103de0608537015d03d627880008083165c5ad889b047a0102077c4f100d90126214847705be012206bc4f5163103169cb85a10132299427d8a5a813313d42788a5e80d316dc38b8fbb0221007e1af801e80bf108402f406182862e92006c4630019017e2318228807b10841b3402f88d20182013c6650186017c817401781ae03d4017846d018e01a401380c501de127c2d580170192176404c402f81ae031403480f501de009c01e849f002e16ac01785d900a503d62d480ef804e3f4c073c00101bb13c408440d78caa009a062c143009e11b40574099811211b40294027804e000488180ee804f026401f81f5004d026604c84fb0189026607780f706be0e5c04c402781ae0374235805d004e012a06ec053004e015a06bc143015211ac02740c5802611ac05f40bb89ea042204cc09901ad02e62788b7c816f13c451f40a589e2045a049c59d016e0292041c08309b6024a041c0831c0e10347a240b787ca039c2da859f0b3a0cf42d0808102860b0c7f481330036081c173857f09e23f8c08b932b004902962cf83e5192a0cf42d080e702863fa4099801b040e0b9c015857f004a3f8c995409389ba0d8a01fc0bb007e024c062403f8caa00fa049c03f028602e406f8fd3000209ec3c9403f812602dc2cc8107014a050c06f80b90dd619942fb803e812703d406e93dd01b500060008092811f0004047408580020212086c0011035005e000801680bf000402f4037800200da004c0010011003e000800e8217000414d4109800208ea037c00100dd01a60008068820f00044274105800222fa080c0010a5103e6000885081ef00043b340f5800233da079c0011a1103c6000810481df000424440eb800233e2074c0010f5d038e00092ee81c3000497c40df80024a6206ec00124f1))) (q (q (ReplayFast.packedGroup 6 0xf9402e84b8800b010c0238007000a109402ac0531291001601b8043008e03bc0024039896600e414890611245000601b800f00020d146658a5280a700dc278894680a300dc2788934807b003c000402388ee017c01e925d06120f1c39583430d5a008a015c051001e050c0238071005633a2028c037001e050c00980a519d100fe01f807e801300fc0044015807e0052002c03f0009001e01f8006809f00fc08d404b807e2102019c03f145d00c601f804a802300fc008402d807e24a2014c03f124d009e01f8a34804b00fc5d54021807e018200dc03f170900360a180351799002e01f82d7040e006c01883252109000e0a180030086003c00581f104020b9c143800d20f203ec69b400d801e002c0a1804300060804173828705a2011c8f7400b850e011c0a1800f0086000c100800b001a0084013895f12b623c4141925724fa4e6c8b089588043050c00782e70086000c10082e51d3500360218003122e13d448a4003802600340018103001e050c3828021001a000c081800f01fe04e401a801d004a0af46748555028e39aa012c01d012e003c09c8133014e3802010c00d0006040c0078139028600841418287004a00b40098705005100b6023800f10060822014c2171d3601bc1f1402580420a0c143800d0006040c0a1804d001e0b9c3828e59025e0b42010c27b001a000c081800f12ee2624378804713dd000e01f800f02860be40108047007e012c02780510006072c0084021807e012c00381cf02360be4143813903c201446268c4b0a56495200ec03f0096109404b4019807e012c51a804916f9003600680210286003c1438025006a011c01680c50052048400c84251b5201ec6f44019807e0a1c0078139003a35ac00c83951b490076143800f0272015c03d8dcf0066007403b4033a08a0874647402d808e008407e84ed00590096010802509f6011c06b402582860a1c010802500fa00fc01984fb00c100ce01f811b09f6300c21781cf0a5601aa012c00f0042009427d859901fa00fc2db811b0a560da4033927a804b00fc00780210272001c0128a35009201d45be4025807e001c0e785b702360192010c00d02860094010804709ea2c9a010c00d004a00fc2958035012e16dc0258139004200fc025811b08d2015402384f515ad00960068025005313d40294025807e003429580290b6e0a1c0078143004a00cc010804e806700fc09c811b00aa00fc4544025807e09fc29585b7006a04e416f80a30b1221f408d805500b20092014c00d050e003c0a1807d05ce134c02b8da509ea0202010c4250041009601f82e702423794034839508d20fb42128c6311ad0036007814305ce00341438025025e00a402b90451c92086c72c40299b4a362c10d806f1b250096168805700663692006c5fb114629c2000c533247a14cc00b801f008e020c02185c3006a15fc9db857d026201b47f193150002098c0068135005600a408d8063004900a600b85b7055211dc01440838086253c58c923d17fa0124039c03500d9007e0398533002e011c2e18a090056286c2bf857d04e640b43318f5d0b8600d41f2801f1f8101ce00b8073008e2992039c01700e50206023802a80e713ec0238a5a80cf073c5294017801e005c29980350a7e01cc033857d0afe48f4076808080cf1364043803709e2297200bc0830a7201cc29f85b70a6602140078a6b1472146426991030b3208840f98a2908d2019c00b8f66810b13c40398539001e297a041c00f00e63f4c04c40818a6615fc2e18131215a098400686830b8a3b22039c081053e14fc29c84d90b86020c59482e700e602243708084811313642998683010f00d48d08516810b13c458e4083810214fc01b808309e22c6a041c5c3053e00d401b80a50109020629980830101021626c8533276e04c42bf825f04c6146c8d0868281070ac4333865303fe0b7c15386631eba09ec37884f1006e010c01a808324e6048491e8946810700dc54d408185be14fc29c84d90a6609ec14382f309e207fc37886670ca60a9c26d8ab900860a7c01a808112c204845eb40818dc2145c8d08e9c80ff08041ca842f096500fe01f8400803305a400c407b82ae006203ad12b003101be7c3801880d73184631927a8007000c4e2402585ce0094015838101063b22034c09b10ce28b2008c0111379018e073909107fd0006049800080ab0154000405d8002167c441405785320062029c0010b3e0242028c0111381013e008896e809b0a5400c40478b3a000201fc29700310046025803f001e000c00380111502001c23b811b0096010c476800904f601d2008c1430022010e64a80008023003c51e804b0006001c01f892f0a0e2a62001c001001e050c0088a3d007e012c00c82c3125e16740e381210006010c8c982a68087050c1ca40118002050c007804b0086006416188ed038e0e54000859d146e012c17a890f0cc628e47ae83e500223f02021c00100860064161859d008e13c44944047800200fc2ce804b05be071c090917b008e199c32982a703fe2a4a021c03f0002012c16f8037056200641618667124e16743298121261a2e7201fc037006a000405c8090806f020400040358b3e0002019c21f190900be32d800a80530234587402783fe23dc475890f11e5007e0368a5508ee29a200cc5b50001005e13e80288027) (ReplayFast.packedGroup 4 0x10c0088021005200d400c4011808e13c40084005808e0012000c0011779001602c80048017010c4a74005800a002c0098003006a01b4008801b161e003c52a804513b5006e1a280370079004e002800b0026010c01b804f009624544a7895b0a4e00ba009c043006e001401a806d00162524016803d08c6004a002c03700860014005801700b613c401a8057005224d40278053002710840114005806e003c0058005002600d402b84f1016e28640008026802700dc0078098800b13c401b80050016004c01584f51639004e0058005006a006c015801d002500ae0ff801724360b7c395872f043e194c33682a702820bda009c043001e07fc01280970242004a012c0171995006e00793b6801700dc0a1800b001b00344f64013807637747f18134801b00dc0a1800f14c6010c4ab80211642071c050800c801713c4004c143004a2c9c021895f001e29a44f981c7014201ca002c037008e003c0028013000600d483e800b23de002410b40058286003c173802b001e00142528143008600fc0264009806e00140a18043001e00ac02380350012099c278805c80131294004842f003a006c16f8032809b011c00791f1198608440268cb880ab010c02a4005806a001202ec1430086003c48a895f05be23c2002c02b000a01660018057808e)) (q (ReplayFast.packedGroup 3 0x240068007006a004401b800b000100462788004801b002c02a4005800a00262518002800b00dc0058043001e00242db804f17fa29544a4804113b6001403c8c048017011c006800b0011003601b8143001613c40064005800a41f492880e52175002e00884f10015004600180350022004c00d804700d9004e0238043006a004c252804f00da017411e86d8802700442178421008e00d4036804300a1002e007800b002600dc02188ee802700dc0058011003e0d1401a8a3e801700d400580130092011c012806c802700dc0088097008e0d1400b8b18801700dc00580431225002e0238025006e002a008c037001e) (q (ReplayFast.packedGroup 1 0x3c50b8911006a025c1f68b170b6e2c340238b0f098600e2003c001006e0052002c0310003011c0058037000a00240a1800109e2300a000c0030016) (ReplayFast.packedGroup 0 0x6128c01b8005008600040a180070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28855 : (runProg 6 (evenMask 217) (s28855,get4 s28855 0) p28855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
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
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h52 h64 h84 h90 h94 h100 h108 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s28855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4439 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5422 u93 93),Z943,Z943⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z5841,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3412,(R Z7261 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4642,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1199 20),(R (R Z5516 u93 93) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2425,Z6737,Z2425,Z2425⟩,⟨Z3647,(R Z7502 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z447,(R Z4820 u93 93),Z447,Z447⟩,⟨(R u1 Z1672 1),(R Z5626 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 (R Z2687 u36 36) 52),Z6889,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩,⟨Z3840,Z7713,Z3840,Z3840⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4969 u78 78) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1945,Z5758,Z1945,Z1945⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7064 u108 108),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4463 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5454,Z1023,Z1023⟩,⟨Z2243,Z5861,Z2243,Z2243⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z314 7),Z4680,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z5557 u93 93),Z1358,Z1358⟩,⟨Z2452,Z6770,Z2452,Z2452⟩,⟨Z3707,(R Z7584 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z503,Z4857,Z503,Z503⟩,⟨(R u100 Z1754 100),(R Z5642 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2777 62),Z6918,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,(R (R Z7755 u28 28) u108 108),Z3878,Z3878⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4989 u78 78) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1984 7),Z5776,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u123 (R u121 Z3048 121) 123),Z7113,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4552,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u22 Z1097 22) u30 30),Z5476,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2310,Z6057,Z2310,Z2310⟩,⟨Z3519,Z7385,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z332 71),Z4708,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1430,(R Z5578 u93 93),Z1430,Z1430⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6808 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3739,Z7615,Z3739,Z3739⟩⟩,⟨⟨Z551,Z4877,Z551,Z551⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5715,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2838,Z6960,Z2838,Z2838⟩,⟨(R Z3998 u96 96),Z7822,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5018 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2021 71),Z5799,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7175,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4366⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4594,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5497,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2358 62),(R Z6517 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3613,Z7443,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z364 71),(R Z4746 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1566,(R Z5608 u96 96),Z1566,Z1566⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩,⟨Z3795,Z7655,Z3795,Z3795⟩⟩,⟨⟨Z584,Z4898,Z584,Z584⟩,⟨Z1909,Z5738,Z1909,Z1909⟩,⟨Z2864,(R (R Z6997 u28 28) u108 108),Z2864,Z2864⟩,Z4047⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5040 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u100 Z2069 100),Z5817,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3341,Z7227,Z3341,Z3341⟩,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4444 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z968 u84 84),(R Z5426 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨Z3420,(R Z7279 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u22 Z263 22),Z4654,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5535 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2429,Z6749,Z2429,Z2429⟩,⟨Z3663,(R Z7518 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z462,(R Z4824 u93 93),Z462,Z462⟩,⟨Z1712,(R Z5630 u96 96),Z1712,Z1712⟩,⟨Z2729,Z6893,Z2729,Z2729⟩,⟨Z3859,Z7722,Z3859,Z3859⟩⟩,⟨⟨Z654,(R (R Z4976 u78 78) u93 93),Z654,Z654⟩,⟨Z1950,Z5762,Z1950,Z1950⟩,⟨(R u57 Z2937 57),(R Z7072 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4110 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4468 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5461,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2249,Z5866,Z2249,Z2249⟩,⟨Z3454,Z7329,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z319 71),Z4686,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1367 u59 59),(R Z5565 u93 93),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2461,Z6782,Z2461,Z2461⟩,⟨Z3713,(R Z7591 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z518,Z4863,Z518,Z518⟩,⟨(R Z1787 u36 36),(R Z5647 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2786 62),Z6923,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3882,(R (R Z7763 u28 28) u108 108),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z722 7),(R Z5005 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u123 (R u121 Z3058 121) 123),(R Z7124 u108 108),(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5482,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2319,Z6173,Z2319,Z2319⟩,⟨Z3531,Z7402,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z336 7),Z4722,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,(R Z5583 u93 93),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6814 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3753,Z7631,Z3753,Z3753⟩⟩,⟨⟨Z559,Z4884,Z559,Z559⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5720,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2850,(R Z6972 u28 28),Z2850,Z2850⟩,⟨Z4014,Z7836,Z4014,Z4014⟩⟩,⟨⟨Z771,(R Z5023 u78 78),Z771,Z771⟩,⟨Z2032,Z5804,Z2032,Z2032⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7192 u28 28),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4603,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z5502,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2365 62),(R Z6551 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3617,Z7454,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z368 71),(R Z4799 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5612 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u123 Z2659 123),(R Z6852 u108 108),(R u123 Z2659 123),(R u123 Z2659 123)⟩,⟨Z3806,(R Z7674 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4952 u78 78) u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1920,Z5742,Z1920,Z1920⟩,⟨Z2875,Z7038,Z2875,Z2875⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5044 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z2075 100),Z5823,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3355,(R Z7244 u108 108),Z3355,Z3355⟩,(R Z4418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4450 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5433 u96 96),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2207,Z5853,Z2207,Z2207⟩,⟨Z3427,Z7293,Z3427,Z3427⟩⟩,⟨⟨(R Z295 u78 78),Z4662,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5544 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2437,(R Z6754 u28 28),Z2437,Z2437⟩,⟨Z3675,(R Z7568 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z470,(R Z4831 u96 96),Z470,Z470⟩,⟨(R Z1736 u36 36),(R Z5634 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2743,(R Z6897 u108 108),Z2743,Z2743⟩,⟨Z3864,(R Z7734 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4981 u78 78) u96 96),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1963,Z5768,Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R Z7078 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4526,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u93 93),Z5465,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2258,Z5870,Z2258,Z2258⟩,⟨Z3469,Z7340,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z324 71),Z4695,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u123 Z1376 123),(R Z5570 u93 93),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R Z2477 u64 64),Z6790,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3725,(R Z7596 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z541,Z4868,Z541,Z541⟩,⟨Z1791,(R Z5652 u96 96),Z1791,Z1791⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6933,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,⟨(R Z3898 u78 78),Z7779,(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5010 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1997 7),Z5786,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7139,Z3071,Z3071⟩,Z4351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5487,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6325,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3574,(R Z7419 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z340 7),Z4729,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),(R Z5598 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R Z6819 u28 28),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3759,Z7637,Z3759,Z3759⟩⟩,⟨⟨(R Z572 u28 28),Z4890,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1874,Z5727,Z1874,Z1874⟩,⟨Z2854,(R Z6982 u28 28),Z2854,Z2854⟩,⟨Z4031,Z7847,Z4031,Z4031⟩⟩,⟨⟨Z779,(R Z5030 u78 78),Z779,Z779⟩,⟨(R Z2055 u36 36),Z5808,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3257,Z7206,Z3257,Z3257⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4616,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u71 Z1175 71),Z5507,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2402,Z6715,Z2402,Z2402⟩,⟨Z3632,Z7482,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z389 1),Z4808,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,(R Z5616 u96 96),Z1614,Z1614⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6866,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3824,(R Z7690 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z598 u108 108),(R Z4958 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1924,Z5747,Z1924,Z1924⟩,⟨(R u52 Z2884 52),Z7048,(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4072 u78 78) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5049 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z7250 u28 28),Z3375,Z3375⟩,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4456 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R Z5437 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2233,Z5857,Z2233,Z2233⟩,⟨Z3439,Z7298,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z304 7),Z4668,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1328 90),(R Z5550 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2448,Z6761,Z2448,Z2448⟩,⟨Z3691,(R Z7578 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u90 Z482 90),(R Z4836 u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1746,(R Z5638 u96 96),Z1746,Z1746⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z6902,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨Z3874,(R Z7740 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z705,(R (R Z4985 u78 78) u96 96),Z705,Z705⟩,⟨(R (R Z1975 u110 110) u118 118),Z5772,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7098,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1082 22),Z5470,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2267 u36 36),Z6031,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3475,(R Z7357 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u123 Z1387 123),(R Z5574 u93 93),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6797,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3733,Z7602,Z3733,Z3733⟩⟩,⟨⟨Z546,Z4873,Z546,Z546⟩,⟨(R u100 Z1845 100),Z5711,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2830,Z6940,Z2830,Z2830⟩,⟨(R Z3976 u78 78),Z7790,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5014 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2013 71),Z5791,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7158,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z5493,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6409 u28 28),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3591,Z7435,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z344 7),(R Z4736 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1557,(R Z5604 u96 96),Z1557,Z1557⟩,⟨Z2613,(R Z6829 u28 28),Z2613,Z2613⟩,⟨Z3764,(R Z7647 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z577,Z4894,Z577,Z577⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨Z2858,(R Z6988 u108 108),Z2858,Z2858⟩,Z4039⟩,⟨⟨Z791,(R Z5036 u78 78),Z791,Z791⟩,⟨(R u100 Z2061 100),Z5812,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3333,Z7218,Z3333,Z3333⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4628,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1191,(R (R Z5512 u93 93) u96 96),Z1191,Z1191⟩,⟨Z2408,Z6731,Z2408,Z2408⟩,⟨Z3641,(R Z7491 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4813 u93 93) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5620 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2677 52),Z6885,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3830,Z7700,Z3830,Z3830⟩⟩,⟨⟨Z621,(R Z4964 u78 78),Z621,Z621⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R Z2902 u64 64),Z7056,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4084 u78 78)⟩,⟨⟨(R u90 Z910 90),(R Z5054 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2159,Z5836,Z2159,Z2159⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩,(R Z4432 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4440 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5423 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5842,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3413,Z7262,Z3413,Z3413⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4644,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1200 20),(R (R Z5518 u93 93) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2426,(R Z6738 u28 28),Z2426,Z2426⟩,⟨Z3649,Z7503,Z3649,Z3649⟩⟩,⟨⟨Z453,(R Z4821 u93 93),Z453,Z453⟩,⟨(R u65 Z1689 65),(R Z5627 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z6890,Z2719,Z2719⟩,⟨Z3841,(R Z7714 u108 108),Z3841,Z3841⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4971 u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1946,Z5759,Z1946,Z1946⟩,⟨(R (R Z2928 u118 118) u128 128),Z7068,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4464 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1032 22),Z5456,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2245,Z5862,Z2245,Z2245⟩,⟨Z3449,Z7323,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z315 7),Z4681,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z5558 u93 93),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z2453,Z6772,Z2453,Z2453⟩,⟨Z3708,(R Z7588 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z514,Z4859,Z514,Z514⟩,⟨Z1755,(R Z5644 u96 96),Z1755,Z1755⟩,⟨(R u62 Z2780 62),Z6919,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,(R Z7756 u28 28),Z3879,Z3879⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4990 u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1986 7),Z5777,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u123 (R u121 Z3055 121) 123),(R Z7118 u28 28),(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4554,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5478,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2313,Z6059,Z2313,Z2313⟩,⟨Z3522,Z7398,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z333 71),Z4712,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1436 90),(R Z5579 u93 93),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u57 Z2509 57),Z6809,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3741,Z7622,Z3741,Z3741⟩⟩,⟨⟨Z553,Z4881,Z553,Z553⟩,⟨(R (R u100 Z1866 100) u108 108),Z5716,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2839,(R Z6961 u28 28),Z2839,Z2839⟩,⟨(R Z3999 u96 96),Z7826,(R Z3999 u96 96),(R Z3999 u96 96)⟩⟩,⟨⟨Z758,(R Z5019 u78 78),Z758,Z758⟩,⟨(R u71 Z2022 71),Z5800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,Z7179,Z3211,Z3211⟩,Z4367⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z5498,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2360 62),(R Z6519 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3614,(R Z7444 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z365 71),(R Z4748 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1571,(R Z5609 u96 96),Z1571,Z1571⟩,⟨(R u123 Z2656 123),(R (R Z6844 u28 28) u108 108),(R u123 Z2656 123),(R u123 Z2656 123)⟩,⟨Z3801,(R Z7656 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z586,Z4899,Z586,Z586⟩,⟨Z1911,Z5739,Z1911,Z1911⟩,⟨Z2865,Z7003,Z2865,Z2865⟩,(R Z4062 u78 78)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5041 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2070,Z5818,Z2070,Z2070⟩,⟨Z3351,(R Z7238 u28 28),Z3351,Z3351⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4446 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5428 u93 93),Z969,Z969⟩,⟨Z2194,Z5848,Z2194,Z2194⟩,⟨Z3422,Z7286,Z3422,Z3422⟩⟩,⟨⟨(R u22 Z267 22),Z4655,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5537 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2430,Z6750,Z2430,Z2430⟩,⟨Z3665,(R Z7522 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z464 u26 26),(R Z4825 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1729,(R Z5631 u96 96),Z1729,Z1729⟩,⟨Z2735,Z6894,Z2735,Z2735⟩,⟨Z3860,(R Z7723 u108 108),Z3860,Z3860⟩⟩,⟨⟨Z657,(R (R Z4977 u78 78) u93 93),Z657,Z657⟩,⟨Z1951,Z5763,Z1951,Z1951⟩,⟨(R u57 Z2943 57),Z7073,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4514,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),Z5462,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2252,Z5867,Z2252,Z2252⟩,⟨Z3455,Z7332,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R Z5566 u93 93),Z1372,Z1372⟩,⟨Z2463,(R Z6783 u28 28),Z2463,Z2463⟩,⟨Z3715,(R Z7592 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z519,Z4865,Z519,Z519⟩,⟨(R Z1788 u36 36),(R Z5648 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6926,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,⟨Z3883,(R Z7767 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z723 7),(R Z5006 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1993 7),Z5782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u123 (R u121 Z3059 121) 123),(R Z7128 u28 28),(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨Z2320,Z6305,Z2320,Z2320⟩,⟨Z3533,(R Z7407 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z337 7),Z4723,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),(R Z5584 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,Z6815,Z2560,Z2560⟩,⟨Z3754,(R Z7633 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z561,Z4887,Z561,Z561⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5722,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2851,Z6973,Z2851,Z2851⟩,⟨Z4020,(R Z7837 u108 108),Z4020,Z4020⟩⟩,⟨⟨Z772,(R Z5024 u78 78),Z772,Z772⟩,⟨Z2044,Z5805,Z2044,Z2044⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7198 u108 108),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z141,Z4604,Z141,Z141⟩,⟨(R u71 Z1171 71),Z5503,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2367 62),(R (R Z6553 u28 28) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3618,(R Z7457 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z369 71),(R Z4800 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5613 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2662 u113 113) u116 116),Z6853,(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,⟨Z3818,Z7681,Z3818,Z3818⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4953 u78 78) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1921,Z5743,Z1921,Z1921⟩,⟨Z2876,Z7042,Z2876,Z2876⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5045 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2080,Z5825,Z2080,Z2080⟩,⟨Z3359,Z7245,Z3359,Z3359⟩,(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4451 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z976 20),(R Z5434 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2210 u59 59),Z5854,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4665,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1251 57),(R Z5546 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2439,Z6755,Z2439,Z2439⟩,⟨Z3677,Z7569,Z3677,Z3677⟩⟩,⟨⟨(R u90 Z476 90),(R Z4832 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1738 u36 36),(R Z5635 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2744,Z6898,Z2744,Z2744⟩,⟨Z3866,(R Z7735 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4982 u78 78) u96 96),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5769,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u59 59),Z7086,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1077 22),Z5466,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2261,Z5871,Z2261,Z2261⟩,⟨Z3470,(R Z7343 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z325 71),Z4696,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u123 Z1377 123),(R Z5571 u93 93),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨(R Z2478 u64 64),Z6793,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3727,Z7598,Z3727,Z3727⟩⟩,⟨⟨Z543,Z4869,Z543,Z543⟩,⟨(R u100 Z1797 100),Z5708,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2825,Z6934,Z2825,Z2825⟩,⟨(R Z3922 u96 96),Z7781,(R Z3922 u96 96),(R Z3922 u96 96)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5011 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2007 71),Z5787,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7140,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5488,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z6359,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3575,Z7428,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z341 7),Z4730,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z5599 u96 96),Z1553,Z1553⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z6820,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3760,Z7638,Z3760,Z3760⟩⟩,⟨⟨Z573,Z4891,Z573,Z573⟩,⟨Z1879,Z5729,Z1879,Z1879⟩,⟨Z2855,Z6983,Z2855,Z2855⟩,Z4032⟩,⟨⟨Z780,(R Z5031 u78 78),Z780,Z780⟩,⟨(R Z2056 u36 36),Z5809,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7211 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4618,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1182,Z5508,Z1182,Z1182⟩,⟨Z2404,Z6716,Z2404,Z2404⟩,⟨Z3633,(R Z7483 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z392 1),Z4810,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2671 52),Z6868,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3825,(R Z7692 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z599,(R Z4959 u78 78),Z599,Z599⟩,⟨Z1925,Z5748,Z1925,Z1925⟩,⟨(R u52 Z2885 52),(R Z7049 u108 108),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4078 u78 78)⟩,⟨⟨Z864,(R Z5050 u78 78),Z864,Z864⟩,⟨Z2136,Z5831,Z2136,Z2136⟩,⟨Z3380,(R Z7251 u28 28),Z3380,Z3380⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4458 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5438 u96 96),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u123 Z2234 123),Z5858,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3441,Z7301,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z305 7),Z4670,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5553 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2449,Z6764,Z2449,Z2449⟩,⟨Z3692,Z7579,Z3692,Z3692⟩⟩,⟨⟨(R u90 Z486 90),(R Z4837 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u100 Z1749 100),(R Z5639 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6903,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3875,(R Z7751 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4986 u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5773,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u123 (R u121 Z3045 121) 123),(R Z7103 u108 108),(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4544,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1083 22),Z5471,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2268 u36 36),Z6039,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3501,(R Z7361 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z329 71),Z4703,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1388 u89 89),(R Z5575 u93 93),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6802 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3735,Z7604,Z3735,Z3735⟩⟩,⟨⟨Z547,Z4874,Z547,Z547⟩,⟨(R u100 Z1848 100),Z5712,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2832,Z6941,Z2832,Z2832⟩,⟨Z3990,(R Z7791 u108 108),Z3990,Z3990⟩⟩,⟨⟨(R u71 Z746 71),(R Z5015 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2016 71),Z5794,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7163 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4360⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4586,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),(R Z6411 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3593,Z7437,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z361 71),(R Z4742 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1558,(R Z5605 u96 96),Z1558,Z1558⟩,⟨(R u52 Z2619 52),Z6830,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3776,(R (R Z7648 u28 28) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z578,Z4895,Z578,Z578⟩,⟨Z1898,Z5733,Z1898,Z1898⟩,⟨Z2859,Z6991,Z2859,Z2859⟩,Z4042⟩,⟨⟨Z802,(R Z5037 u78 78),Z802,Z802⟩,⟨(R u100 Z2062 100),Z5814,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3335,Z7220,Z3335,Z3335⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4631,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R (R Z5513 u93 93) u96 96),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨Z2413,Z6732,Z2413,Z2413⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z424 65),(R Z4815 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z5622 u96 96),Z1659,Z1659⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6886,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,⟨Z3833,(R Z7701 u108 108),Z3833,Z3833⟩⟩,⟨⟨Z625,(R Z4965 u78 78),Z625,Z625⟩,⟨Z1939,Z5754,Z1939,Z1939⟩,⟨Z2914,(R Z7058 u28 28),Z2914,Z2914⟩,(R Z4092 u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5056 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2161,Z5837,Z2161,Z2161⟩,⟨Z3386,(R Z7256 u28 28),Z3386,Z3386⟩,(R Z4434 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4442 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5424 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z5844,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3415,(R Z7274 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4646,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5519 u93 93) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2427,Z6739,Z2427,Z2427⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z458,(R Z4822 u93 93),Z458,Z458⟩,⟨(R u65 Z1692 65),(R Z5628 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2723,(R Z6891 u28 28),Z2723,Z2723⟩,⟨Z3854,Z7715,Z3854,Z3854⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4972 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1948,Z5760,Z1948,Z1948⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7069,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4466 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,Z5458,Z1049,Z1049⟩,⟨Z2246,Z5863,Z2246,Z2246⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z317 7),Z4683,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5562 u93 93),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z2454,Z6779,Z2454,Z2454⟩,⟨Z3710,(R Z7589 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z515,Z4861,Z515,Z515⟩,⟨Z1763,(R Z5645 u96 96),Z1763,Z1763⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6920,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,⟨Z3880,(R Z7760 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u7 Z719 7),(R Z5002 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1987 7),Z5778,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u123 (R u121 Z3056 121) 123),Z7119,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4556,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5479,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2316,(R Z6063 u28 28),Z2316,Z2316⟩,⟨Z3527,Z7400,Z3527,Z3527⟩⟩,⟨⟨Z334,Z4716,Z334,Z334⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5580 u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3750,(R Z7627 u108 108),Z3750,Z3750⟩⟩,⟨⟨Z555,Z4882,Z555,Z555⟩,⟨(R (R u100 Z1867 100) u116 116),Z5718,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2843,Z6965,Z2843,Z2843⟩,⟨Z4008,(R Z7829 u108 108),Z4008,Z4008⟩⟩,⟨⟨Z761,(R Z5020 u78 78),Z761,Z761⟩,⟨(R u71 Z2023 71),Z5801,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7185,Z3231,Z3231⟩,Z4368⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4600,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z5500,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2362 62),(R Z6535 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3615,(R Z7448 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z366 71),(R Z4749 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5610 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u123 Z2657 123),Z6849,(R u123 Z2657 123),(R u123 Z2657 123)⟩,⟨Z3803,Z7659,Z3803,Z3803⟩⟩,⟨⟨Z589,Z4901,Z589,Z589⟩,⟨Z1914,Z5740,Z1914,Z1914⟩,⟨Z2866,Z7030,Z2866,Z2866⟩,(R Z4063 u78 78)⟩,⟨⟨(R Z809 u96 96),(R Z5042 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z2073 100),Z5821,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3352,Z7239,Z3352,Z3352⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4447 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z971 20),(R Z5429 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2196,Z5850,Z2196,Z2196⟩,⟨Z3424,(R Z7287 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z269,Z4656,Z269,Z269⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5540 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2431,Z6751,Z2431,Z2431⟩,⟨Z3670,(R Z7526 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z466 u26 26),(R Z4828 u96 96),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1734 u36 36),(R Z5632 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2740,Z6895,Z2740,Z2740⟩,⟨Z3861,Z7726,Z3861,Z3861⟩⟩,⟨⟨Z663,(R (R Z4978 u78 78) u93 93),Z663,Z663⟩,⟨Z1954,Z5766,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7076,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4516,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5463,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2254,Z5868,Z2254,Z2254⟩,⟨Z3456,(R Z7333 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z321 71),Z4691,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z5567 u93 93),Z1373,Z1373⟩,⟨Z2472,Z6784,Z2472,Z2472⟩,⟨Z3719,(R (R Z7593 u28 28) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z522,Z4866,Z522,Z522⟩,⟨(R Z1789 u36 36),(R Z5650 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 Z2789 62),(R Z6928 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3885,Z7777,Z3885,Z3885⟩⟩,⟨⟨(R u7 Z725 7),(R Z5007 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1995 7),Z5783,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u123 (R u121 Z3060 121) 123),(R Z7132 u28 28),(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4571,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5485,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2321,Z6307,Z2321,Z2321⟩,⟨Z3534,Z7412,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z338 7),Z4724,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R Z5585 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 Z2576 52),Z6817,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3756,Z7634,Z3756,Z3756⟩⟩,⟨⟨Z564,Z4888,Z564,Z564⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨Z2852,Z6975,Z2852,Z2852⟩,⟨Z4026,(R Z7839 u108 108),Z4026,Z4026⟩⟩,⟨⟨Z774,(R Z5027 u78 78),Z774,Z774⟩,⟨(R Z2052 u36 36),Z5806,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u123 Z3254 123),Z7199,(R u123 Z3254 123),(R u123 Z3254 123)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4610,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1172 71),Z5504,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2368 62),Z6653,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3619,(R Z7470 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z370 71),Z4803,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1604 u96 96),(R Z5614 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u52 Z2667 52),Z6855,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3821,(R Z7684 u108 108),Z3821,Z3821⟩⟩,⟨⟨(R Z596 u108 108),(R Z4955 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1922,Z5744,Z1922,Z1922⟩,⟨Z2877,(R Z7043 u28 28),Z2877,Z2877⟩,(R (R Z4070 u78 78) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z5046 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z5826,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7247,Z3372,Z3372⟩,(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4452 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5435 u96 96),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z2212 u59 59),Z5855,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4666,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5548 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2440,Z6758,Z2440,Z2440⟩,⟨Z3689,Z7572,Z3689,Z3689⟩⟩,⟨⟨(R u90 Z480 90),(R Z4833 u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1740 100),(R Z5636 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2761,Z6900,Z2761,Z2761⟩,⟨Z3868,(R Z7736 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4983 u78 78) u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1973 u118 118),Z5770,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7096,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4532,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1079 22),Z5467,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2264 u36 36),Z5872,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3471,(R Z7353 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z326 71),Z4699,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z5572 u93 93),Z1384,Z1384⟩,⟨(R Z2480 u64 64),Z6795,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3729,Z7599,Z3729,Z3729⟩⟩,⟨⟨Z544,Z4870,Z544,Z544⟩,⟨(R u100 Z1799 100),Z5709,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2826,(R Z6936 u28 28),Z2826,Z2826⟩,⟨Z3955,(R Z7783 u108 108),Z3955,Z3955⟩⟩,⟨⟨(R u71 Z740 71),(R Z5012 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2010 71),Z5788,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7141 u108 108),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z5489,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6363 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3579,Z7429,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z342 7),Z4731,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,(R Z5600 u96 96),Z1554,Z1554⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z6822,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,⟨Z3762,Z7642,Z3762,Z3762⟩⟩,⟨⟨Z574,Z4892,Z574,Z574⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨Z2856,Z6985,Z2856,Z2856⟩,Z4036⟩,⟨⟨Z782,(R Z5033 u78 78),Z782,Z782⟩,⟨(R u100 Z2057 100),Z5810,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3326,Z7216,Z3326,Z3326⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z194,Z4619,Z194,Z194⟩,⟨(R u22 (R u20 Z1183 20) 22),(R (R Z5510 u93 93) u96 96),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨Z2406,Z6718,Z2406,Z2406⟩,⟨Z3635,(R Z7485 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z398 1),Z4811,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5618 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6878 u108 108),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z3827,(R (R Z7693 u28 28) u108 108),Z3827,Z3827⟩⟩,⟨⟨Z609,(R Z4960 u78 78),Z609,Z609⟩,⟨Z1928,Z5749,Z1928,Z1928⟩,⟨Z2888,Z7054,Z2888,Z2888⟩,(R Z4080 u78 78)⟩,⟨⟨(R u22 (R u20 Z877 20) 22),(R Z5051 u78 78),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨Z2151,Z5833,Z2151,Z2151⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩,(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4459 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5440 u96 96),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u123 Z2235 123),Z5859,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3443,(R Z7303 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z306 7),Z4675,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5554 u93 93),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2450,Z6766,Z2450,Z2450⟩,⟨Z3694,Z7581,Z3694,Z3694⟩⟩,⟨⟨(R Z488 u78 78),Z4850,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u100 Z1750 100),(R Z5640 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z6906,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨Z3876,(R Z7753 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4987 u78 78) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨(R u123 (R u121 Z3046 121) 123),Z7107,(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),Z5472,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2295,Z6041,Z2295,Z2295⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z330 71),Z4704,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1423 90),(R Z5576 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6806,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3737,Z7612,Z3737,Z3737⟩⟩,⟨⟨Z548,Z4875,Z548,Z548⟩,⟨(R u100 Z1851 100),Z5713,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2834,(R Z6942 u108 108),Z2834,Z2834⟩,⟨Z3991,(R Z7793 u108 108),Z3991,Z3991⟩⟩,⟨⟨(R u71 Z748 71),(R Z5016 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2018 71),Z5796,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7166,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4592,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5495,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),(R Z6493 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3595,Z7439,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z362 71),(R Z4744 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1559,(R Z5606 u96 96),Z1559,Z1559⟩,⟨(R u52 Z2620 52),(R Z6835 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3778,(R Z7649 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z580,Z4896,Z580,Z580⟩,⟨Z1903,Z5734,Z1903,Z1903⟩,⟨Z2860,(R Z6992 u28 28),Z2860,Z2860⟩,Z4044⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5038 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u100 Z2067 100),Z5815,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3337,(R Z7223 u108 108),Z3337,Z3337⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4636,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R (R Z5514 u93 93) u96 96),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨Z2417,Z6733,Z2417,Z2417⟩,⟨Z3644,(R Z7497 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4816 u93 93),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u1 Z1663 1),(R Z5623 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6887,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3835,Z7702,Z3835,Z3835⟩⟩,⟨⟨Z638,(R (R (R Z4966 u78 78) u93 93) u96 96),Z638,Z638⟩,⟨Z1940,Z5755,Z1940,Z1940⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7059,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4096 u78 78)⟩,⟨⟨Z917,(R Z5420 u93 93),Z917,Z917⟩,⟨Z2162,Z5838,Z2162,Z2162⟩,⟨Z3388,Z7258,Z3388,Z3388⟩,(R Z4435 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4443 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5425 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5845,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3417,Z7277,Z3417,Z3417⟩⟩,⟨⟨Z247,Z4650,Z247,Z247⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5534 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2428,(R Z6744 u108 108),Z2428,Z2428⟩,⟨Z3661,Z7513,Z3661,Z3661⟩⟩,⟨⟨(R Z461 u26 26),(R Z4823 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1698 65),(R Z5629 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2726,Z6892,Z2726,Z2726⟩,⟨Z3858,Z7717,Z3858,Z3858⟩⟩,⟨⟨Z653,(R (R Z4973 u78 78) u93 93),Z653,Z653⟩,⟨Z1949,Z5761,Z1949,Z1949⟩,⟨(R u57 Z2935 57),Z7070,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4467 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1062,Z5459,Z1062,Z1062⟩,⟨Z2248,Z5864,Z2248,Z2248⟩,⟨Z3452,Z7326,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z318 71),Z4684,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z5564 u93 93),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z2459,Z6780,Z2459,Z2459⟩,⟨Z3712,(R Z7590 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z517,Z4862,Z517,Z517⟩,⟨Z1765,(R Z5646 u96 96),Z1765,Z1765⟩,⟨(R u62 Z2783 62),(R Z6922 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3881,(R Z7762 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z720 7),(R Z5004 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1990 7),Z5780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u123 (R u121 Z3057 121) 123),Z7123,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5480,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2318,Z6079,Z2318,Z2318⟩,⟨Z3528,(R Z7401 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z335 7),Z4720,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R Z5582 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2516 57),Z6812,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3752,(R Z7629 u108 108),Z3752,Z3752⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5719,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2848,Z6971,Z2848,Z2848⟩,⟨Z4010,Z7831,Z4010,Z4010⟩⟩,⟨⟨Z770,(R Z5022 u78 78),Z770,Z770⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨(R (R Z3232 u59 59) u64 64),Z7191,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩,(R (R Z4370 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z5501,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2364 62),(R Z6549 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3616,(R (R Z7449 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z367 71),(R Z4750 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5611 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2658,Z6850,Z2658,Z2658⟩,⟨Z3805,(R Z7669 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z593,Z4903,Z593,Z593⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨Z2874,Z7037,Z2874,Z2874⟩,(R Z4064 u78 78)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5043 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u100 Z2074 100),Z5822,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3353,Z7243,Z3353,Z3353⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4448 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z973 20),(R Z5432 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨Z3425,(R Z7289 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4660,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5541 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2433,Z6753,Z2433,Z2433⟩,⟨Z3672,(R Z7535 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u90 Z469 90),(R Z4829 u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1735 u36 36),(R Z5633 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2741,Z6896,Z2741,Z2741⟩,⟨Z3863,(R Z7729 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z674,(R (R Z4980 u78 78) u96 96),Z674,Z674⟩,⟨Z1957,Z5767,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7077,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5464,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2255,Z5869,Z2255,Z2255⟩,⟨Z3458,Z7334,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z322 71),Z4692,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R Z5569 u93 93),Z1375,Z1375⟩,⟨(R Z2475 u64 64),(R Z6789 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3722,(R Z7594 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z540,Z4867,Z540,Z540⟩,⟨(R Z1790 u36 36),(R Z5651 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z6932,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,⟨Z3886,(R Z7778 u108 108),Z3886,Z3886⟩⟩,⟨⟨(R u71 Z733 71),(R Z5009 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u123 Z3069 123),(R (R Z7133 u28 28) u108 108),(R u123 Z3069 123),(R u123 Z3069 123)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4576,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z5486,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R Z6309 u28 28),Z2336,Z2336⟩,⟨Z3572,(R Z7413 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z339 7),Z4726,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1471 u30 30),(R Z5586 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,Z6818,Z2585,Z2585⟩,⟨Z3757,Z7635,Z3757,Z3757⟩⟩,⟨⟨(R Z569 u28 28),Z4889,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1873,Z5726,Z1873,Z1873⟩,⟨Z2853,Z6976,Z2853,Z2853⟩,⟨Z4030,(R Z7845 u108 108),Z4030,Z4030⟩⟩,⟨⟨Z777,(R Z5029 u78 78),Z777,Z777⟩,⟨(R Z2053 u36 36),Z5807,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u123 Z3256 123),Z7204,(R u123 Z3256 123),(R u123 Z3256 123)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4614,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u71 Z1174 71),Z5506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3620,(R Z7475 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z387,Z4807,Z387,Z387⟩,⟨(R Z1605 u93 93),(R Z5615 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u52 Z2668 52),(R Z6865 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3823,(R Z7688 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z597 u108 108),(R Z4956 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨Z2878,Z7044,Z2878,Z2878⟩,(R (R Z4071 u78 78) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5048 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z5827,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7248 u28 28),Z3373,Z3373⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4455 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5436 u96 96),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u123 Z2232 123),Z5856,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3437,(R Z7297 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z302 7),Z4667,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5549 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2443,(R Z6760 u108 108),Z2443,Z2443⟩,⟨Z3690,Z7575,Z3690,Z3690⟩⟩,⟨⟨Z481,(R Z4835 u96 96),Z481,Z481⟩,⟨(R u100 Z1741 100),(R Z5637 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z6901,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨Z3873,(R (R Z7737 u28 28) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4984 u78 78) u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5771,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1080 22),Z5468,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2266 u36 36),Z5987,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z327 71),Z4700,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u123 Z1385 123),(R Z5573 u93 93),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2489,(R Z6796 u28 28),Z2489,Z2489⟩,⟨Z3732,(R Z7601 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z545,Z4871,Z545,Z545⟩,⟨Z1817,Z5710,Z1817,Z1817⟩,⟨Z2827,Z6937,Z2827,Z2827⟩,⟨(R Z3974 u78 78),(R Z7787 u108 108),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5013 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2012 71),Z5790,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7153,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4582,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5492,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6367,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3589,(R Z7430 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z343 7),Z4732,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1555,(R Z5603 u96 96),Z1555,Z1555⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6823,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3763,(R Z7643 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z575,Z4893,Z575,Z575⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨Z2857,Z6986,Z2857,Z2857⟩,Z4038⟩,⟨⟨Z783,(R Z5034 u78 78),Z783,Z783⟩,⟨Z2059,Z5811,Z2059,Z2059⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4624,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5511 u93 93) u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2407,Z6720,Z2407,Z2407⟩,⟨Z3637,Z7490,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z415 65),Z4812,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5619 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6884,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3829,(R Z7696 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z620,(R Z4963 u78 78),Z620,Z620⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨(R u52 Z2897 52),Z7055,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u90 Z899 90),(R Z5052 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2157,Z5835,Z2157,Z2157⟩,⟨Z3384,(R (R Z7253 u28 28) u108 108),Z3384,Z3384⟩,(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4462 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5441 u96 96),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R (R Z2237 u105 105) u108 108),Z5860,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z309 7),Z4676,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5556 u93 93),Z1341,Z1341⟩,⟨Z2451,(R Z6769 u28 28),Z2451,Z2451⟩,⟨Z3696,Z7582,Z3696,Z3696⟩⟩,⟨⟨Z493,Z4853,Z493,Z493⟩,⟨(R u100 Z1752 100),(R Z5641 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u62 Z2774 62),Z6916,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3877,(R Z7754 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4988 u78 78) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1981 7),Z5775,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u123 (R u121 Z3047 121) 123),Z7112,(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1088 22),Z5475,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2304,Z6043,Z2304,Z2304⟩,⟨Z3505,Z7367,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z331 71),Z4707,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1424 90),(R Z5577 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6807,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3738,(R Z7614 u108 108),Z3738,Z3738⟩⟩,⟨⟨Z550,Z4876,Z550,Z550⟩,⟨(R u100 Z1857 100),Z5714,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2836,Z6950,Z2836,Z2836⟩,⟨(R Z3994 u93 93),(R Z7819 u108 108),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5017 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2019 71),Z5797,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),Z7173,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2356 62),Z6497,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3596,(R Z7440 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z363 71),(R Z4745 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,(R Z5607 u96 96),Z1560,Z1560⟩,⟨(R u52 Z2623 52),(R Z6839 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3780,Z7654,Z3780,Z3780⟩⟩,⟨⟨Z583,Z4897,Z583,Z583⟩,⟨Z1905,Z5736,Z1905,Z1905⟩,⟨Z2863,(R Z6996 u28 28),Z2863,Z2863⟩,Z4046⟩,⟨⟨(R Z806 u78 78),(R Z5039 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z2068 100),Z5816,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3339,Z7224,Z3339,Z3339⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4640,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u22 Z1197 22),(R (R Z5515 u93 93) u96 96),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2423,Z6735,Z2423,Z2423⟩,⟨Z3645,Z7501,Z3645,Z3645⟩⟩,⟨⟨Z440,(R Z4817 u93 93),Z440,Z440⟩,⟨(R u1 Z1666 1),(R Z5624 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6888,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,⟨Z3837,Z7704,Z3837,Z3837⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4968 u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7062,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4098 u78 78)⟩,⟨⟨(R u20 Z926 20),(R Z5421 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),Z5840,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3390,Z7260,Z3390,Z3390⟩,(R Z4436 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28855 ok28855)
