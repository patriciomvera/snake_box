import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25257 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992772475125814) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 136354877866086) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353743) (lf 7010483400919983849484) (lf 132506252353743) (lf 132506252353743)) (lf 8121147479)) (node (node (lf 1400971) (lf 116558433779736) (lf 1400971) (lf 1400971)) (node (lf 3959840803) (lf 1117012562409111596) (lf 3959840803) (lf 3959840803)) (node (lf 122060489179290) (lf 8560054944608236683286) (lf 122060489179290) (lf 122060489179290)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 119852807585820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356162593) (lf 981901273039798336) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909249589412) (lf 855785095008075808) (lf 125909249589412) (lf 125909249589412)) (lf 3375445)) (node (node (lf 119857371897994) (lf 524346) (lf 119857371897994) (lf 119857371897994)) (node (lf 127556637982856) (lf 8855464095949909688410) (lf 127556637982856) (lf 127556637982856)) (node (lf 827469) (lf 130853695766576) (lf 827469) (lf 827469)) (lf 1143997877296545816))) (node (node (node (lf 1204363) (lf 123151745286155) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1116992771199516716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 999900281742016524) (lf 14430150867) (lf 14430150867)) (lf 16577781943)) (node (node (lf 1302673) (lf 1116976278525018136) (lf 1302673) (lf 1302673)) (node (lf 11437260579116744491030) (lf 1144046255204073516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862863) (lf 7674701301061115166742) (lf 140202833862863) (lf 140202833862863)) (lf 3178785)) (node (node (lf 47832447049751) (lf 139646432919580) (lf 47832447049751) (lf 47832447049751)) (node (lf 8338874188302428700867) (lf 1035953265466703936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 93469494558756) (lf 135805726941383) (lf 135805726941383)) (lf 3490145)) (node (node (lf 4228112411) (lf 15435874368) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 9150639029324633423974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735759) (lf 107764890763326) (lf 140203907735759) (lf 140203907735759)) (lf 12214951990))) (node (node (node (lf 9463472261) (lf 1053967666190827620) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 123151745286188) (lf 3288719403) (lf 3288719403)) (node (lf 14295908548) (lf 6272631656766815633428) (lf 14295908548) (lf 14295908548)) (lf 1720444884563509310)) (node (node (lf 3288473613) (lf 8043744270026546003992) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 8412697182392592056374) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 8781695096670051434518) (lf 193520556818512) (lf 193520556818512)) (lf 3309873)) (node (node (lf 7896026205551489900678) (lf 1080989262411497500) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15369543813) (lf 8634085144969901506636) (lf 15369543813) (lf 15369543813)) (node (lf 136904835916005) (lf 127554489745446) (lf 136904835916005) (lf 136904835916005)) (lf 3187075)) (node (node (lf 53330676293663) (lf 119860995244116) (lf 53330676293663) (lf 53330676293663)) (node (lf 114362968260748) (lf 87970057289736) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584210993) (lf 114362497499206) (lf 7584210993) (lf 7584210993)) (lf 15436144742))) (node (node (node (lf 1237127) (lf 83565836730392) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 1008922871206674476) (lf 16040452263) (lf 16040452263)) (node (lf 999917328870719638) (lf 5903651740395191353366) (lf 999917328870719638) (lf 999917328870719638)) (lf 3383707)) (node (node (lf 14027202705) (lf 524316) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 1117004865827602490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 104463939911706) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 101715631349909) (lf 15704342572) (lf 101715631349909) (lf 101715631349909)) (node (lf 15503909063) (lf 9150621005030519259220) (lf 15503909063) (lf 15503909063)) (node (lf 131407411962059) (lf 8781695107665167712298) (lf 131407411962059) (lf 131407411962059)) (lf 10200743947)) (node (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 81373255860236) (lf 13893198023) (lf 13893198023)) (lf 974931) (lf 125353654517804)))) (node (node (node (node (lf 286739) (lf 117656804573242) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 136355548954736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353741) (lf 90169349013516) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631)) (node (node (lf 80999653353768227677749252) (lf 125354526933016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 1117015860944044076) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 7674638250666331865110) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 10182728842672787832836) (lf 128649974349852) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926222913568) (lf 1026938369496236096) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 999900283084193824) (lf 61029942616103) (lf 61029942616103)) (lf 3539285)) (node (node (lf 18143888236557) (lf 15033172026) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979623499) (lf 9150666044325327929434) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 999903583229689918) (lf 62129856929895) (lf 62129856929895)) (lf 2953019399))) (node (node (node (lf 1597587) (lf 1053954472319729740) (lf 1597587) (lf 1597587)) (node (lf 128654538793098) (lf 116553870164012) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 8781587004781436207116) (lf 14698602707) (lf 14698602707)) (lf 206716307161192)) (node (node (lf 1433739) (lf 83567179153432) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1035927976698921014) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612367) (lf 8781505945485701529622) (lf 140202699612367) (lf 140202699612367)) (lf 3326241)) (node (node (lf 84023517546408279781031942) (lf 131948912050204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953868503918561476612) (lf 1144039658134208576) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266394310) (lf 8560081973902582349860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309935)) (node (node (lf 10805829787) (lf 17046683712) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 9372026982006338224234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485263) (lf 8781541996272953114686) (lf 140203773485263) (lf 140203773485263)) (lf 1105984))) (node (node (node (lf 10000375941) (lf 1144039658134208523) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 131948912050220) (lf 3154468903) (lf 3154468903)) (node (lf 14295793812) (lf 96766955749396) (lf 14295793812) (lf 14295793812)) (lf 140204243271870)) (node (node (lf 3288604689) (lf 8265123213309972791320) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 8634103147273783115830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 8560009910810986151962) (lf 123710025113761) (lf 123710025113761)) (lf 3424567)) (node (node (lf 13745439023113) (lf 1117024657037197340) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 8855464088253328293964) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 8560081977201117233194) (lf 16712016103) (lf 16712016103)) (lf 3383707)) (node (node (lf 53330676293661) (lf 131955623329876) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436465223) (lf 6494019600652427411464) (lf 5436465223) (lf 5436465223)) (node (lf 7584161841) (lf 122059347443786) (lf 7584161841) (lf 7584161841)) (lf 16107233392))) (node (node (node (lf 9739988966106397196292) (lf 963853888912588824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62126769446959) (lf 1117009263874179116) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 8559982887014198624278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 1812111379) (lf 15033171996) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 1053965465221333050) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 6494001599448057430048) (lf 15772442819) (lf 15772442819)) (lf 3162439)) (node (node (lf 720660063086346376) (lf 12214288438) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15637995717) (lf 8855419057754612645974) (lf 15637995717) (lf 15637995717)) (node (lf 130857656139978) (lf 7453340386469849055280) (lf 130857656139978) (lf 130857656139978)) (lf 83571943882776)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 828744804203675660) (lf 16040714439) (lf 16040714439)) (lf 679987) (lf 136348502523948)))) (node (node (node (node (lf 1106053) (lf 128649974464523) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 918834384642424876) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206673) (lf 93467883945996) (lf 15101206673) (lf 15101206673)) (lf 17114800375)) (node (node (lf 918813498284261508) (lf 136349643374616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12013838485) (lf 1117018059967332396) (lf 12013838485) (lf 12013838485)) (node (lf 69825364418639) (lf 855785094336987158) (lf 69825364418639) (lf 69825364418639)) (lf 3490073)) (node (node (lf 10268876933) (lf 100059450884124) (lf 10268876933) (lf 10268876933)) (node (lf 13624713411) (lf 1026940568519524416) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 108862389141536) (lf 128108608643239) (lf 128108608643239)) (lf 3359067)) (node (node (lf 1279039888305635340) (lf 16107044922) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 120410416455883) (lf 9371972933313251541088) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 13557497930) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 119856096296988))) (node (node (node (lf 872488965) (lf 1035945571099918422) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 125351036928044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 82473304375316) (lf 14698569875) (lf 14698569875)) (lf 16712122600)) (node (node (lf 1695879) (lf 1026904284635594776) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8486421108292781178934) (lf 101717107859607) (lf 101717107859607)) (node (lf 9371954918371161194702) (lf 8560199059796312801302) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211559)) (node (node (lf 118209782161559) (lf 1026938369496236060) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111747289283) (lf 1144050653250650176) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266164902) (lf 96768163708966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539315)) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 5167996941) (lf 6272523563778688778248) (lf 5167996941) (lf 5167996941)) (node (lf 9372026984762366017742) (lf 122058542137406) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 14228185172))) (node (node (node (lf 13221666949) (lf 1080992562489983082) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 963882476215304236) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 8560181044298291658772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3187075)) (node (node (lf 10805715085) (lf 9371954879332323426328) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 9371981917422762115126) (lf 16711622839) (lf 16711622839)) (node (lf 123709957996704) (lf 6494019610548032061466) (lf 123709957996704) (lf 123709957996704)) (lf 3506491)) (node (node (lf 1261025489527668744) (lf 524332) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 56630687948871) (lf 9150639015030982262860) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 104465013653546) (lf 16712081641) (lf 16712081641)) (lf 3539327)) (node (node (lf 123705863954585) (lf 123159664394326) (lf 123705863954585) (lf 123705863954585)) (node (lf 6375989323) (lf 12349145096) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 127557308317776) (lf 132507191877809) (lf 132507191877809)) (lf 16643981323))) (node (node (node (lf 684626317392527492) (lf 1053925882802176024) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 1053959967663112236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275482) (lf 8560009908611962896406) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293453)) (node (node (lf 10403094675) (lf 16107044892) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608588390430) (lf 1144039658134208570) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806341) (lf 93469226123296) (lf 6778806341) (lf 6778806341)) (lf 3293511)) (node (node (lf 828750302635262088) (lf 117659958689846) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15637995657) (lf 9371972927815693402198) (lf 15637995657) (lf 15637995657)) (node (lf 1071985919098699946) (lf 8781505959779352690736) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 954846692946640920)) (node (node (lf 12013854883) (lf 139653010145376) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418129) (lf 6272586616372495335436) (lf 62127843418129) (lf 62127843418129)) (lf 2023603) (lf 100064886784054)))) (node (node (node (node (lf 1597573) (lf 136348770959418) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 1008906378532012076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 8560081960708442816524) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 647179) (lf 954846689523761176) (lf 647179) (lf 647179)) (node (lf 1351829) (lf 1080992560946429996) (lf 1351829) (lf 1351829)) (node (lf 123710025195679) (lf 999900282413105174) (lf 123710025195679) (lf 123710025195679)) (lf 3375389)) (node (node (lf 954846693886673028) (lf 1144014369366392860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161600707) (lf 1035951066443415616) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 127554087092256) (lf 128108608413863) (lf 128108608413863)) (lf 3539291)) (node (node (lf 2214846487) (lf 14227767360) (lf 2214846487) (lf 2214846487)) (node (lf 129207314784459) (lf 8855491123045232099428) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 14899675230) (lf 132507192090799) (lf 132507192090799)) (lf 1105964))) (node (node (node (lf 1409392645) (lf 1117012563415990362) (lf 1409392645) (lf 1409392645)) (node (lf 3020251149) (lf 136347495383084) (lf 3020251149) (lf 3020251149)) (node (lf 186922681647124) (lf 84672327663636) (lf 186922681647124) (lf 186922681647124)) (lf 2089087)) (node (node (lf 7600842271574581133446) (lf 8855355973274968883224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 8412679167994082541622) (lf 105015642841239) (lf 105015642841239)) (node (lf 9371954918370892693662) (lf 122055857782806) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195179)) (node (node (lf 118209782210711) (lf 1035951066443415580) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369609413) (lf 8412679180088710447180) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 104464745218086) (lf 66527500755045) (lf 66527500755045)) (lf 3424633)) (node (node (lf 14966579351) (lf 131955086458956) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 828744803935240200) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 122058944790596) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 15033491552))) (node (node (node (lf 188423) (lf 1117024658043895920) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 1053954470104891436) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 127553281785876) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 11879456905) (lf 9371972893730832941080) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 125351036977210) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 855785094605422618) (lf 7181492323) (lf 7181492323)) (lf 3375425)) (node (node (lf 88520954929289) (lf 14630469676) (lf 88520954929289) (lf 88520954929289)) (node (lf 98531217821735768159698950) (lf 9150566961834990714964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 8560199070791429079082) (lf 7449960491) (lf 7449960491)) (lf 117656804573195)) (node (node (lf 123156108132496) (lf 136353804124246) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027448523) (lf 127552476479496) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367650955440) (lf 130857453863016) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 17046790270))) (node (node (node (lf 352267) (lf 100065759117336) (lf 352267) (lf 352267)) (node (lf 16107577518) (lf 1008926169741606956) (lf 16107577518) (lf 16107577518)) (node (lf 122610245001371) (lf 6494019608349008805910) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 12013723795) (lf 4295327772) (lf 12013723795) (lf 12013723795)) (node (lf 139650796011694) (lf 1117024657037197370) (lf 139650796011694) (lf 139650796011694)) (node (lf 128108474179749) (lf 7674638256163890004000) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 85232590831888008332066826) (lf 128655075131446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15638077577) (lf 9150666042126304673878) (lf 15638077577) (lf 15638077577)) (node (lf 876589) (lf 8560199074089963962416) (lf 876589) (lf 876589)) (lf 1035911486239457304)) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085573325) (lf 7674539165976971395084) (lf 123709085573325) (lf 123709085573325)) (lf 135255098540210) (lf 1026920779927552054))))) (node (node (node (node (node (lf 286725) (lf 1144014369970962486) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 139653412798566) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206733) (lf 7674566187574735667212) (lf 15101206733) (lf 15101206733)) (lf 8121147447)) (node (node (lf 1663115) (lf 117657945423896) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 1026943867054456876) (lf 1499315) (lf 1499315)) (node (lf 120410617757850) (lf 8781415873493153955862) (lf 120410617757850) (lf 120410617757850)) (lf 3227925)) (node (node (lf 1220629) (lf 123151745122332) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 1026937269984591936) (lf 175926223028272) (lf 175926223028272)) (node (lf 127558718357668) (lf 891813892027105312) (lf 127558718357668) (lf 127558718357668)) (lf 3391829)) (node (node (lf 119857170497674) (lf 13690830906) (lf 119857170497674) (lf 119857170497674)) (node (lf 127557309087880) (lf 9150612001129799385178) (lf 127557309087880) (lf 127557309087880)) (node (lf 827437) (lf 8781695110963702595632) (lf 827437) (lf 827437)) (lf 1105948))) (node (node (node (lf 1335435) (lf 131948912050187) (lf 1335435) (lf 1335435)) (node (lf 129204361715875) (lf 1144014369366392876) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 1044936278015803404) (lf 14698586323) (lf 14698586323)) (lf 16577650871)) (node (node (lf 1433745) (lf 819738698957897752) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1144050653250650156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862815) (lf 104463671476246) (lf 140202833862815) (lf 140202833862815)) (lf 3211553)) (node (node (lf 84022336846697872777953286) (lf 117653516058652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1053967664244621376) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8560054952304818077732) (lf 135805726941351) (lf 135805726941351)) (lf 3514795)) (node (node (lf 6375596059) (lf 15704342592) (lf 6375596059) (lf 6375596059)) (node (lf 8634004080183119200394) (lf 9150666050922397696102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735727) (lf 8560172060188781084734) (lf 140203907735727) (lf 140203907735727)) (lf 1105978))) (node (node (node (lf 10000343173) (lf 1080989262411497479) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 125351036977196) (lf 3288719399) (lf 3288719399)) (node (lf 14295908500) (lf 6493992585651732906004) (lf 14295908500) (lf 14295908500)) (lf 140204310388959)) (node (node (lf 5435957261) (lf 8265105198911463276568) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 8412724203990356328502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818464) (lf 828750302701420570) (lf 193520556818464) (lf 193520556818464)) (lf 3326257)) (node (node (lf 7896026205551422750854) (lf 1117018059967332380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 8855446073854818779212) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 130853024677926) (lf 15638257893) (lf 15638257893)) (lf 3219847)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713499443340) (lf 6272631650169745866760) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856913489) (lf 122059079008326) (lf 62129856913489) (lf 62129856913489)) (lf 15435874315))) (node (node (node (lf 1368199) (lf 83567178907672) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 1026937269984591916) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 828747003898052630) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 13690830876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 1117009263874179130) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 122056126218266) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 101715094446217) (lf 16107044908) (lf 101715094446217) (lf 101715094446217)) (node (lf 127008023044291) (lf 8855491114249139077204) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962027) (lf 855785096081817648) (lf 131407411962027) (lf 131407411962027)) (lf 10201686040)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 6051207673089068548108) (lf 14966972619) (lf 14966972619)) (lf 974899) (lf 128652189450284)))) (node (node (node (node (lf 548883) (lf 119856096297018) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 139654083887216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556881) (lf 8560027917512914272268) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679)) (node (node (lf 81000833945388945089052676) (lf 126454038577176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 1144037459110920236) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 96767089967126) (lf 69825498701915) (lf 69825498701915)) (lf 3277079)) (node (node (lf 10268876947) (lf 131948911886364) (lf 10268876947) (lf 10268876947)) (node (lf 4765294659) (lf 1035945568885194816) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1044936279357980704) (lf 57731273252903) (lf 57731273252903)) (lf 3359063)) (node (node (lf 15944730714125) (lf 15301640250) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 9372026973210245202010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 1071961177267748926) (lf 69826572574827) (lf 69826572574827)) (lf 9328492572))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 128654337392778) (lf 117653516009516) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134467) (lf 127552744914956) (lf 14430134467) (lf 14430134467)) (lf 206716307161192)) (node (node (lf 1695883) (lf 1026904284635545624) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 963870381587300406) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699612319) (lf 108861718052886) (lf 140202699612319) (lf 140202699612319)) (lf 3195173)) (node (node (lf 87421443301523) (lf 136347495432220) (lf 87421443301523) (lf 87421443301523)) (node (lf 11953940561512599404548) (lf 1144040757645852736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394278) (lf 104464611000356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342703)) (node (node (lf 10805829783) (lf 116561923440716) (lf 10805829783) (lf 10805829783)) (node (lf 1679437) (lf 9372063010803357253738) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 111063425695806) (lf 140203773485231) (lf 140203773485231)) (lf 524299))) (node (node (node (lf 11074117765) (lf 1080990363466727526) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 136347495432236) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 12349243412) (lf 1761367) (lf 1761367)) (lf 140204243140798)) (node (node (lf 5436088337) (lf 9371927857734559154200) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 8855464076158700388406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313232) (lf 6272631660065350516762) (lf 15101313232) (lf 15101313232)) (lf 3522871)) (node (node (lf 18143619768329) (lf 1144046255204073500) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 9150611993433217990732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803301) (lf 8781442906086034505770) (lf 136905372803301) (lf 136905372803301)) (lf 3408255)) (node (node (lf 53330676293657) (lf 136353669906516) (lf 53330676293657) (lf 53330676293657)) (node (lf 6376005711) (lf 7010555456314998652936) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 127556905664586) (lf 62129454063665) (lf 62129454063665)) (lf 16107044875))) (node (node (node (lf 1188959098322862084) (lf 981868287690506264) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416605713) (lf 1144030862041055276) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 828750302432985110) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 1812127763) (lf 15301640220) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 1053967664244621370) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 828753601639006240) (lf 15772442787) (lf 15772442787)) (lf 3211591)) (node (node (lf 828750302635278484) (lf 12214337590) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13356277897) (lf 8412724221582542372950) (lf 13356277897) (lf 13356277897)) (node (lf 130857656139946) (lf 104465416306736) (lf 130857656139946) (lf 130857656139946)) (lf 83572212318232)) (node (node (lf 12013838499) (lf 128657893703776) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 82472767504396) (lf 16040845519) (lf 16040845519)) (lf 1666396739890462770) (lf 136348770959404)))) (node (node (node (node (lf 1138821) (lf 128652189450298) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 954863182198259756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174948497) (lf 8560054939110678544396) (lf 16174948497) (lf 16174948497)) (lf 16712130791)) (node (node (lf 112159850864778) (lf 139648178307096) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515685) (lf 1144039658134208556) (lf 1515685) (lf 1515685)) (node (lf 123710025195735) (lf 891813891356016662) (lf 123710025195735) (lf 123710025195735)) (lf 3244315)) (node (node (lf 117108257235077) (lf 100059853537308) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161584323) (lf 1117012562409111616) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 111061412429856) (lf 135805726957799) (lf 135805726957799)) (lf 3391835)) (node (node (lf 1279039888305586188) (lf 16643981370) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129206509478091) (lf 9150666047623862812768) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090855) (lf 1044946176573243466) (lf 132507192090855) (lf 132507192090855)) (lf 128652189450268))) (node (node (node (lf 1409359877) (lf 1080981567373705302) (lf 1409359877) (lf 1409359877)) (node (lf 3288703019) (lf 126450682773548) (lf 3288703019) (lf 3288703019)) (node (lf 8043744303020015894674) (lf 8559964871516177481748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905708339384)) (node (node (lf 1433759) (lf 1053925882802470936) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 9150503894947532996662) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265145767599913156766) (lf 114359276273686) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227943)) (node (node (lf 100615985488019) (lf 1080981565829988380) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907840311491) (lf 8634031101774372962380) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 855785095410728998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 6493884492663606050824) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762366017710) (lf 127556100358206) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 14362402902))) (node (node (node (lf 13221798021) (lf 1080992562758418538) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 981896874993221676) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 111060607123476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195139)) (node (node (lf 11879456909) (lf 8486529178191163850776) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 9150666024534118629430) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101198496) (lf 828755800259641370) (lf 15101198496) (lf 15101198496)) (lf 3522875)) (node (node (lf 88520954929301) (lf 13690830892) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027664488512300269574) (lf 9371999943915899535436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 108863060230186) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 83571943604235)) (node (node (lf 123705863905425) (lf 125358687682646) (lf 123705863905425) (lf 123705863905425)) (node (lf 6375989319) (lf 1044936277747367944) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 130855843250256) (lf 132506789224625) (lf 132506789224625)) (lf 16644137080))) (node (node (node (lf 1138699) (lf 1116976278524887064) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 1080981565829988396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558295504352788506) (lf 6272631657866327261206) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326221)) (node (node (lf 12013707411) (lf 16643981340) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833775) (lf 1144040757645852730) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 7010555469509138186272) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 15638077637) (lf 9371981935014948159574) (lf 15638077637) (lf 15638077637)) (node (lf 925803) (lf 107763951239216) (lf 925803) (lf 925803)) (lf 963853892201398296)) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (node (lf 12396716465226540220432) (lf 6493947545257412608012) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1859795) (lf 954863185621057590)))) (node (node (node (node (lf 1204359) (lf 139647037456442) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1026920777309929516) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8781442889593360089100) (lf 5839167571) (lf 5839167571)) (lf 17114783959)) (node (node (lf 81605370723245044590002182) (lf 1008889885857513496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167016476820) (lf 1117021358502264876) (lf 101167016476820) (lf 101167016476820)) (node (lf 123710025162959) (lf 1044936278686892054) (lf 123710025162959) (lf 123710025162959)) (lf 3391773)) (node (node (lf 1237015) (lf 4295442460) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 1053965465221333056) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 130852622024736) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 4228128799) (lf 14362001472) (lf 4228128799) (lf 4228128799)) (node (lf 129206509461699) (lf 9150639028225121796196) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203907735783) (lf 15570763880) (lf 140203907735783) (lf 140203907735783)) (lf 1138732))) (node (node (node (lf 2483134469) (lf 1117012563684425818) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 139646432919596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 828750302298767380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 69826438225983)) (node (node (lf 1187857) (lf 9150503878454858579992) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8486466144289054965814) (lf 100617327796375) (lf 100617327796375)) (node (lf 9371950412022486253726) (lf 127553416003606) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309867)) (node (node (lf 6715326495144419672198) (lf 1053965465221333020) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13758931077) (lf 8855401037858544992332) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642343) (lf 8560145025396877279270) (lf 66528037642343) (lf 66528037642343)) (lf 3449251)) (node (node (lf 14966841503) (lf 136353133035596) (lf 14966841503) (lf 14966841503)) (node (lf 114912724033677) (lf 82472499068936) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372022478413690945710) (lf 111063962566726) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 15033171979))) (node (node (node (lf 319495) (lf 1144046255204073483) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 1080976068271767596) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 130851816718356) (lf 122609976533143) (lf 122609976533143)) (lf 3449251)) (node (node (lf 14026940553) (lf 9150638986443679940632) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 126450682822714) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 909828290133966874) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 101715631349911) (lf 15033172012) (lf 101715631349911) (lf 101715631349911)) (node (lf 14430036163) (lf 8634103163766457532500) (lf 14430036163) (lf 14430036163)) (node (lf 7181459499) (lf 114360618450986) (lf 7181459499) (lf 7181459499)) (lf 83571943637016)) (node (node (lf 1008894837821472912) (lf 139652339056726) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027448519) (lf 130851011411976) (lf 14027448519) (lf 14027448519)) (lf 132507124760752) (lf 100064886702124))) (node (node (node (lf 614411) (lf 10201022488) (lf 614411) (lf 614411)) (node (lf 131953275027600) (lf 1026940568519524396) (lf 131953275027600) (lf 131953275027600)) (node (lf 120410684874907) (lf 7010528442413815775254) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 14161207443) (lf 112155286667292) (lf 14161207443) (lf 14161207443)) (node (lf 139650796011678) (lf 1144046255204073530) (lf 139650796011678) (lf 139650796011678)) (node (lf 127558718603460) (lf 96767761055776) (lf 127558718603460) (lf 127558718603460)) (lf 3211601)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (node (lf 127557309087940) (lf 9372026971011221946454) (lf 127557309087940) (lf 127557309087940)) (node (lf 925797) (lf 114361021104176) (lf 925797) (lf 925797)) (lf 1053925885017407512)) (node (node (lf 1315075282931302404) (lf 139653278580836) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 132505178595533) (lf 84671790792716) (lf 132505178595533) (lf 132505178595533)) (lf 2023543) (lf 1053942377691824182))))) (node (node (node (node (node (lf 548869) (lf 1144014370239397942) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 131957099724906) (lf 56628540137507) (lf 56628540137507)) (node (lf 16174948557) (lf 87970325725196) (lf 16174948557) (lf 16174948557)) (lf 8523800679)) (node (node (lf 1155085) (lf 119856968712216) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 1053965465221333036) (lf 1466531) (lf 1466531)) (node (lf 999919527894007962) (lf 828759098526138390) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391)) (node (node (lf 46730922074131) (lf 125351036813340) (lf 46730922074131) (lf 46730922074131)) (node (lf 175926223028256) (lf 1117009263874179136) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 909828290536620064) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 981871590588432522) (lf 14227767354) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127557309071496) (lf 9371972930014716657754) (lf 127557309071496) (lf 127557309071496)) (node (lf 630829) (lf 891817192172601406) (lf 630829) (lf 630829)) (lf 229387))) (node (node (node (lf 1597579) (lf 136348770959424) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 4295442476) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 104463000387596) (lf 14295916739) (lf 14295916739)) (lf 9372063017957162926262)) (node (node (lf 1695889) (lf 819738699360550936) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 963870381587251254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612375) (lf 8191210135125922136086) (lf 140202699612375) (lf 140202699612375)) (lf 3244321)) (node (node (lf 84023517438318590189256710) (lf 125351036977180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042086981) (lf 1080989262411497536) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 7010555471708161441828) (lf 131407143297191) (lf 131407143297191)) (lf 3441003)) (node (node (lf 4228112407) (lf 16107044928) (lf 4228112407) (lf 4228112407)) (node (lf 8634058124478226456714) (lf 9372063008604333998182) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485287) (lf 108864402407486) (lf 140203773485287) (lf 140203773485287)) (lf 475147))) (node (node (node (lf 11074084997) (lf 1080989263955099748) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 126450682822700) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 6494019607249497178132) (lf 117112082825364) (lf 117112082825364)) (lf 140203773386943)) (node (node (lf 2214731785) (lf 8412679151501408124952) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 8486511180285328752694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457250336) (lf 7010483408616565243930) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359031)) (node (node (lf 1253401) (lf 1080992560946429980) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 9371954907919625748556) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803303) (lf 7010555475006696325162) (lf 136905372803303) (lf 136905372803303)) (lf 3416479)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (node (lf 114362968211596) (lf 6493992579054663139336) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856913457) (lf 127556637229126) (lf 62129856913457) (lf 62129856913457)) (lf 15704580202))) (node (node (node (lf 1630343) (lf 918817891967795224) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1053958868151468076) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 7010456384819777716246) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 1204243) (lf 14227767324) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1144030862041055290) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 127553684439066) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 101715631349897) (lf 16643981356) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486466157489704943750) (lf 9150639019429028773972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 12349472816) (lf 131407411765419) (lf 131407411765419)) (lf 83572212203544)) (node (node (lf 2886000675) (lf 139652607492186) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 6272568601973985820684) (lf 16040714443) (lf 16040714443)) (lf 811091) (lf 131948911886343)))) (node (node (node (node (lf 548899) (lf 123154631229498) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 100059450884140) (lf 100617059360931) (lf 100617059360931)) (node (lf 132505178579089) (lf 7010528436916257636364) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647)) (node (node (lf 81000834017446539126980612) (lf 128653061865496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515699) (lf 1053967664244621356) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 8560081966206000955414) (lf 69825498701911) (lf 69825498701911)) (lf 3293463)) (node (node (lf 117108257235091) (lf 136347495268380) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033746499) (lf 1080981565829988416) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7674701306558673305632) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 18143888187405) (lf 15435874362) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 8486529217773582450784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 13154844740) (lf 69826572574823) (lf 69826572574823)) (lf 100064886702108))) (node (node (node (lf 7158066364012550996100) (lf 1035944471588290644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 119852807700524) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 8781695091172493295628) (lf 14430134419) (lf 14430134419)) (lf 25233924214)) (node (node (lf 1302663) (lf 1143997876692008984) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 1026920777310011446) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699579599) (lf 8560181045397803286550) (lf 140202699579599) (lf 140202699579599)) (lf 3227941)) (node (node (lf 100615582834835) (lf 139646432968732) (lf 100615582834835) (lf 100615582834835)) (node (lf 14295802051) (lf 1080992560946430016) (lf 14295802051) (lf 14295802051)) (node (lf 8781695141208057757862) (lf 8560145024297365651492) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859)) (node (node (lf 12819112095) (lf 117661435084876) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921925) (lf 9372063014101892137072) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 114361960628286) (lf 140203773452495) (lf 140203773452495)) (lf 1138752))) (node (node (node (lf 13221601413) (lf 1117019160485757030) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 139646432968748) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1044936278552674324) (lf 52232641372183) (lf 52232641372183)) (lf 140203706269886)) (node (node (lf 5436219409) (lf 8412724187497681911832) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 9371972910223507357750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313184) (lf 6493992588950267789338) (lf 15101313184) (lf 15101313184)) (lf 3359035)) (node (node (lf 18143619751945) (lf 12214255660) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 9371972922318135263308) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 855785095679164458) (lf 16175145189) (lf 16175145189)) (lf 3441023)) (node (node (lf 87045020344130017658339344) (lf 139652204838996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7449747535) (lf 96766150443016) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074449) (lf 130855440597066) (lf 132507192074449) (lf 132507192074449)) (lf 16107266160))) (node (node (node (lf 10268778629) (lf 1008889885857382424) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446957) (lf 1008923970718318636) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 5570256915) (lf 15435874332) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956079) (lf 1080989262411497530) (lf 69823350956079) (lf 69823350956079)) (node (lf 8634112179769926238370) (lf 91270202834976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975)) (node (node (lf 828746454143238280) (lf 112162400469046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15638077639) (lf 8486511197877514797142) (lf 15638077639) (lf 15638077639)) (node (lf 130857655943338) (lf 8191210149419573297200) (lf 130857655943338) (lf 130857655943338)) (lf 918817895927611416)) (node (node (lf 15235063971) (lf 131956428636256) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 8559964867118130970636) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 139646432804875)))) (node (node (node (node (lf 1204357) (lf 131948912001035) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 963870381587218476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353681) (lf 7010555458514021908492) (lf 132506252353681) (lf 132506252353681)) (lf 16712130775)) (node (node (lf 112159649513604) (lf 83567179038744) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515669) (lf 1053968763756265516) (lf 1515669) (lf 1515669)) (node (lf 123710025195727) (lf 909828289865531414) (lf 123710025195727) (lf 123710025195727)) (lf 3277083)) (node (node (lf 14295441557) (lf 1026920777309929500) (lf 14295441557) (lf 14295441557)) (node (lf 15235326147) (lf 1144034160575987776) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 114359947362336) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 1302559) (lf 17046683706) (lf 1302559) (lf 1302559)) (node (lf 120410282221763) (lf 9372026976508780085344) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735787) (lf 13960151120) (lf 140203907735787) (lf 140203907735787)) (lf 136348770959388))) (node (node (node (lf 2483101701) (lf 1117010364392734806) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 128649974464556) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 828747003763834900) (lf 1744981) (lf 1744981)) (lf 16712122552)) (node (node (lf 1695903) (lf 1116976278525181976) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 9150539923744552026166) (lf 135802102669463) (lf 135802102669463)) (node (lf 9371954918371161194654) (lf 8560226081394077073430) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309863)) (node (node (lf 118208171532435) (lf 1080983764853276700) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 12349390886) (lf 1908841) (lf 1908841)) (lf 3375481)) (node (node (lf 14966579355) (lf 126457528238156) (lf 14966579355) (lf 14966579355)) (node (lf 5436448781) (lf 828743704423596040) (lf 5436448781) (lf 5436448781)) (node (lf 8855513644349823500462) (lf 130854635290686) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 14362435670))) (node (node (node (lf 1105927) (lf 1117021359777448042) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 1008918473160097836) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 114359142055956) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 14026940557) (lf 8855464059666025971736) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 8560054946807259938842) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 84122774184073) (lf 14227767340) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736546106338197510) (lf 9150666036628746534988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 8560181056392919564330) (lf 1925227) (lf 1925227)) (lf 1105931)) (node (node (lf 88521290481808) (lf 126458199326806) (lf 88521290481808) (lf 88521290481808)) (node (lf 7449731143) (lf 104462731952136) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957392) (lf 127558247841886) (lf 132507124957392) (lf 132507124957392)) (lf 17046757502))) (node (node (node (lf 106507) (lf 1143997876691763224) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 1117010363385823276) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245066955) (lf 6493992586751244533782) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 14161191059) (lf 100059182366748) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 1080992560946430010) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425509) (lf 7231916398394055458848) (lf 128108474425509) (lf 128108474425509)) (lf 3195211)) (node (node (lf 50029859676187) (lf 125356540198966) (lf 50029859676187) (lf 50029859676187)) (node (lf 14027366537) (lf 9150639020528540401750) (lf 14027366537) (lf 14027366537)) (node (lf 876645) (lf 108863462883376) (lf 876645) (lf 876645)) (lf 981868290979348504)) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078771728) (lf 828747003226963980) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1859763) (lf 963870384875814966)))) (node (node (node (node (lf 1335431) (lf 139647305891898) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1053942375476805676) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 855785093665898508) (lf 6107603027) (lf 6107603027)) (lf 17114783927)) (node (node (lf 1187979) (lf 1026904284635430936) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1144042956669141036) (lf 1499191) (lf 1499191)) (node (lf 140202833862871) (lf 7231979443291280621590) (lf 140202833862871) (lf 140202833862871)) (lf 3440925)) (node (node (lf 47832447000599) (lf 125351036928028) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 1117015860944044096) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8781695102167609573408) (lf 131407143526567) (lf 131407143526567)) (lf 3408225)) (node (node (lf 6375612447) (lf 15033172032) (lf 6375612447) (lf 6375612447)) (node (lf 129207314800843) (lf 9150666049822886068324) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058063) (lf 15973417070) (lf 132507192058063) (lf 132507192058063)) (lf 12214919222))) (node (node (node (lf 2483200005) (lf 1144034161180262490) (lf 2483200005) (lf 2483200005)) (node (lf 3288702989) (lf 112155286831148) (lf 3288702989) (lf 3288702989)) (node (lf 186922681532436) (lf 7010483405318030360596) (lf 186922681532436) (lf 186922681532436)) (lf 1720444884563640414)) (node (node (lf 1140957193) (lf 8634031073187070640152) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 8855401025763917086774) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 130851950936086) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 7895918115861830975622) (lf 1144037459110920220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15369674949) (lf 8855419052257054507084) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 8781505954281794551846) (lf 66528037642341) (lf 66528037642341)) (lf 3506553)) (node (node (lf 1318945) (lf 139651667968076) (lf 1318945) (lf 1318945)) (node (lf 114362968260804) (lf 828747002958528520) (lf 114362968260804) (lf 114362968260804)) (node (lf 1974385) (lf 8560199086184591867974) (lf 1974385) (lf 1974385)) (lf 15301927012))) (node (node (node (lf 581639) (lf 1144050654123114616) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 1117004865827602476) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 8560289130689348747284) (lf 135804653068439) (lf 135804653068439)) (lf 3514795)) (node (node (lf 11879587985) (lf 9150666008041444212760) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 136347495432250) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772459235) (lf 12349292570) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 101715094462601) (lf 15301640236) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503777987) (lf 8855464092651374805076) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 127554758180906) (lf 61030076604459) (lf 61030076604459)) (lf 83572212072472)) (node (node (lf 123156108083344) (lf 125358956118106) (lf 123156108083344) (lf 123156108083344)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (lf 132506722107568) (lf 119852807585803))) (node (node (node (lf 1155211) (lf 10201071640) (lf 1155211) (lf 1155211)) (node (lf 16107577488) (lf 1053962166686400556) (lf 16107577488) (lf 16107577488)) (node (lf 122060489244874) (lf 7674611229068567592982) (lf 122060489244874) (lf 122060489244874)) (lf 3293455)) (node (node (lf 12013756563) (lf 116553870049308) (lf 12013756563) (lf 12013756563)) (node (lf 139650795946142) (lf 1053954470104891456) (lf 139650795946142) (lf 139650795946142)) (node (lf 127558718603428) (lf 8560081971703559094304) (lf 127558718603428) (lf 127558718603428)) (lf 3244369)) (node (node (lf 86871821664394) (lf 136351656640566) (lf 86871821664394) (lf 86871821664394)) (node (lf 114362498449544) (lf 8412724223781565628506) (lf 114362498449544) (lf 114362498449544)) (node (lf 925773) (lf 122057602613296) (lf 925773) (lf 925773)) (lf 1080947482513244184)) (node (node (lf 1315106069256880132) (lf 128658296356966) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101206735) (lf 8559982881516640485388) (lf 15101206735) (lf 15101206735)) (lf 8523817079) (lf 1080963973643681803))))) (node (node (node (node (node (lf 286731) (lf 116557292929082) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 136355146301546) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432081) (lf 7010501415318493364236) (lf 14027432081) (lf 14027432081)) (lf 8523800663)) (node (node (lf 42334217805837) (lf 123155503644696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 1080987063388209196) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 7010555464011580047382) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 46731190542357) (lf 126450682658844) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047604256) (lf 981902372551442496) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 12349341728) (lf 61029942616135) (lf 61029942616135)) (lf 3490133)) (node (node (lf 18143888236565) (lf 14362001466) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 8855491117547673960538) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 12752191550) (lf 1957999) (lf 1957999)) (lf 1138716))) (node (node (node (lf 1335443) (lf 1026932874555457612) (lf 1335443) (lf 1335443)) (node (lf 1053937981793255562) (lf 112155286781996) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 8560145011103226118156) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 1302667) (lf 9371765728147973521432) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503480342) (lf 1026920777309962294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245099679) (lf 8560145016600784257046) (lf 122610245099679) (lf 122610245099679)) (lf 3293473)) (node (node (lf 84023517546408279848181766) (lf 128649974513692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 55531042021381) (lf 1117018059967332416) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 96768029491236) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 6375596055) (lf 16643981376) (lf 6375596055) (lf 6375596055)) (node (lf 8634058123378647646346) (lf 9150666053121420951658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994831) (lf 8560181067388035842110) (lf 131407411994831) (lf 131407411994831)) (lf 1138746))) (node (node (node (lf 13221568645) (lf 1080989262411497483) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 128649974513708) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 93468420816916) (lf 117112082825364) (lf 117112082825364)) (lf 140204243271902)) (node (node (lf 3288473609) (lf 9371909843336049639448) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556703776) (lf 87971265249306) (lf 193520556703776) (lf 193520556703776)) (lf 3408183)) (node (node (lf 18143619768341) (lf 1117021358502264860) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311429) (lf 8634103159368411021388) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175145191) (lf 96768432144426) (lf 16175145191) (lf 16175145191)) (lf 3359103)) (node (node (lf 35736342732817) (lf 126458065109076) (lf 35736342732817) (lf 35736342732817)) (node (lf 5436465227) (lf 91268592222216) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 130855172161606) (lf 62129856716849) (lf 62129856716849)) (lf 16107044871))) (node (node (node (lf 9739988966106397196292) (lf 954846689523630104) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 1080980466318344236) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553853078) (lf 84672461881366) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227913)) (node (node (lf 1543675923) (lf 14630469660) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 1144031961552699450) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 90170691190816) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 6789122479188201341064) (lf 17046683692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14027382981) (lf 8412697199984778100822) (lf 14027382981) (lf 14027382981)) (node (lf 129207851638955) (lf 1044936280431722544) (lf 129207851638955) (lf 129207851638955)) (lf 819738704125280280)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 6493929530858903093260) (lf 14966972615) (lf 14966972615)) (lf 811059) (lf 131950724382764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036928011) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 100059853537324) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079633) (lf 7453250294686092181516) (lf 16175079633) (lf 16175079633)) (lf 7986667575)) (node (node (lf 79174300680324) (lf 131951596797976) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466533) (lf 1080989262411497516) (lf 1466533) (lf 1466533)) (node (lf 69825364451415) (lf 8781442895090918227990) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 14295408787) (lf 139646432804892) (lf 14295408787) (lf 14295408787)) (node (lf 13356277955) (lf 1144031961552699456) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 104464342564896) (lf 131407277777123) (lf 131407277777123)) (lf 3490135)) (node (node (lf 1279039888305635348) (lf 15704342586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 113813212455107) (lf 8855464099248444571744) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 1044943977549987910) (lf 69826438324327) (lf 69826438324327)) (lf 9328656412))) (node (node (node (lf 1089541) (lf 1144030862645379156) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 123151745237036) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 828744804740546580) (lf 14698569923) (lf 14698569923)) (lf 25233924200)) (node (node (lf 1433735) (lf 963853888912883736) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 1035927976698970166) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202699579551) (lf 111060741341206) (lf 140202699579551) (lf 140202699579551)) (lf 3162407)) (node (node (lf 100615985504407) (lf 1035940071326973980) (lf 100615985504407) (lf 100615985504407)) (node (lf 15369543875) (lf 1117024657037197376) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 127554355527716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627)) (node (node (lf 14966595743) (lf 119860458373196) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921869) (lf 6051162634893771505672) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452463) (lf 8560226103384309628990) (lf 140203773452463) (lf 140203773452463)) (lf 13691314252))) (node (node (node (lf 11074183301) (lf 1144040758250029158) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 954875276826345516) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 104463537258516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1148553160883421374)) (node (node (lf 9731940489) (lf 8634085116382599184408) (lf 9731940489) (lf 9731940489)) (node (lf 12416639129) (lf 8855473083357955145782) (lf 12416639129) (lf 12416639129)) (node (lf 123709957996704) (lf 828753601236353050) (lf 123709957996704) (lf 123709957996704)) (lf 3391803)) (node (node (lf 1261025489527685140) (lf 475180) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 56630687883331) (lf 8855491109851092566092) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016101) (lf 1044936280029069354) (lf 16712016101) (lf 16712016101)) (lf 3506559)) (node (node (lf 87046201075363972919787536) (lf 119861129461846) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5302214727) (lf 855785093397463048) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 122059750096976) (lf 132507192074417) (lf 132507192074417)) (lf 16644104312))) (node (node (node (lf 10268844169) (lf 1026904284635299864) (lf 10268844169) (lf 10268844169)) (node (lf 62126769446929) (lf 1026938369496236076) (lf 62126769446929) (lf 62126769446929)) (node (lf 1558297154224275530) (lf 87970996813846) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260685)) (node (node (lf 10134659219) (lf 15704342556) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1117018059967332410) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 7674611234566125731872) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 828750302635278472) (lf 116560447045686) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14027382921) (lf 8855446079352376918102) (lf 14027382921) (lf 14027382921)) (node (lf 129207784521898) (lf 8560145030894435418160) (lf 129207784521898) (lf 129207784521898)) (lf 918817896196046872)) (node (node (lf 11476983971) (lf 136354475212896) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 6051225687487578062860) (lf 62128917192781) (lf 62128917192781)) (lf 2023635) (lf 100064618299446)))) (node (node (node (node (lf 1335429) (lf 136348502523962) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 981884780365135916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8855446076609906966672) (lf 96766418878476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712130743)) (node (node (lf 385035) (lf 918817891967926296) (lf 385035) (lf 385035)) (node (lf 12416491669) (lf 1080990361923141676) (lf 12416491669) (lf 12416491669)) (node (lf 140202833862875) (lf 12349259798) (lf 140202833862875) (lf 140202833862875)) (lf 3326235)) (node (node (lf 14295408773) (lf 1080963973643681820) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 1026943867054456896) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 122056528871456) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 2214846491) (lf 13690830912) (lf 2214846491) (lf 2214846491)) (node (lf 129206375243971) (lf 8855473108646722584676) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 1044949475108126800) (lf 132507192090831) (lf 132507192090831)) (lf 139647037456412))) (node (node (node (lf 4630585349) (lf 1144031962157006934) (lf 4630585349) (lf 4630585349)) (node (lf 3020251173) (lf 131948912001068) (lf 3020251173) (lf 3020251173)) (node (lf 186922681647172) (lf 7010456383720266088468) (lf 186922681647172) (lf 186922681647172)) (lf 16712007864)) (node (node (lf 1695919) (lf 1143997876692058136) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 9371900852629469298742) (lf 105015642841255) (lf 105015642841255)) (node (lf 9371954918371161129118) (lf 8781587010278994346006) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326247)) (node (node (lf 118209782145171) (lf 1026943867054456860) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295867589) (lf 8265105227498765598796) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243941) (lf 7305766428382346068006) (lf 62129454243941) (lf 62129454243941)) (lf 3408249)) (node (node (lf 12819095703) (lf 128656551526476) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082885) (lf 81372987424776) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762365821102) (lf 8781695118660283990078) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 14630871130))) (node (node (node (lf 73735) (lf 1144042956669141003) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 1026932871938015276) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 122055723565076) (lf 122609976631447) (lf 122609976631447)) (lf 3318163)) (node (node (lf 10805715081) (lf 9150611964845915668504) (lf 10805715081) (lf 10805715081)) (node (lf 136351858475160) (lf 117653516058682) (lf 136351858475160) (lf 136351858475160)) (node (lf 6913040483) (lf 7010555466210603302938) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 101715094462613) (lf 14362001452) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736550504854511622) (lf 9150548947436481200212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449960547) (lf 111062083518506) (lf 7449960547) (lf 7449960547)) (lf 9328607239)) (node (node (lf 123156108132504) (lf 131955757547606) (lf 123156108132504) (lf 123156108132504)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (node (lf 132507124957360) (lf 130856782774366) (lf 132507124957360) (lf 132507124957360)) (lf 17046683659))) (node (node (node (lf 221195) (lf 10200907800) (lf 221195) (lf 221195)) (node (lf 11879694480) (lf 1144031961552699436) (lf 11879694480) (lf 11879694480)) (node (lf 122610245066907) (lf 91269531746326) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 10403111059) (lf 3892674588) (lf 10403111059) (lf 10403111059)) (node (lf 105015575691422) (lf 1144042956669141050) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909316706469) (lf 7305703374689027883040) (lf 125909316706469) (lf 125909316706469)) (lf 3342667)) (node (node (lf 50031738724379) (lf 126456051843126) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637979273) (lf 9371999949413457674326) (lf 15637979273) (lf 15637979273)) (node (lf 876621) (lf 111062486171696) (lf 876621) (lf 876621)) (lf 1026904286984699928)) (node (node (lf 15235113123) (lf 131956697071716) (lf 15235113123) (lf 15235113123)) (node (lf 14027448525) (lf 7010456379322219577356) (lf 14027448525) (lf 14027448525)) (lf 1728691) (lf 981884783653765174)))) (node (node (node (node (lf 1597575) (lf 119856096297024) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1080963973643681836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 12349177868) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 1187975) (lf 1080947480969183256) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1117024657037197356) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162911) (lf 7453340372176197894166) (lf 123710025162911) (lf 123710025162911)) (lf 3490077)) (node (node (lf 47832446984211) (lf 131948912001052) (lf 47832446984211) (lf 47832446984211)) (node (lf 15235375299) (lf 1144037459110920256) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 7010528450110397169700) (lf 127008828350631) (lf 127008828350631)) (lf 3440993)) (node (node (lf 2080595991) (lf 15301640256) (lf 2080595991) (lf 2080595991)) (node (lf 129207314768067) (lf 8855491124144743727206) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058031) (lf 1071984267011932264) (lf 132507192058031) (lf 132507192058031)) (lf 12214255627))) (node (node (node (lf 4630683653) (lf 1035953267681312868) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 119852807749676) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 87970862596116) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640382)) (node (node (lf 2214731789) (lf 9371900836136794882072) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 9371909859828724056118) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 8560289131788860375062) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 7896026202252887867526) (lf 1053967664244621340) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14295801989) (lf 9150566957436944203852) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404901) (lf 122056931524646) (lf 132506789404901) (lf 132506789404901)) (lf 3539321)) (node (node (lf 35736342749213) (lf 117661971955796) (lf 35736342749213) (lf 35736342749213)) (node (lf 936861435992506508) (lf 828750301493461000) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211049) (lf 8781560015069509140550) (lf 7584211049) (lf 7584211049)) (lf 15301959780))) (node (node (node (lf 1122439) (lf 10200776728) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 1144026463994478636) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951430) (lf 8781695095570539806740) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3547567)) (node (node (lf 14027071633) (lf 360476) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814563866) (lf 1053954470104891450) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 999900282681540634) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 88520954912905) (lf 15435874348) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503843527) (lf 9150611997831264501844) (lf 15503843527) (lf 15503843527)) (node (lf 13355938164155175485482) (lf 130853293113386) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 10201653272)) (node (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (lf 974947) (lf 125351036813323))) (node (node (node (lf 1269899) (lf 112160387203096) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 1080983764853276716) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 93468555034646) (lf 122060489244826) (lf 122060489244826)) (lf 3326223)) (node (node (lf 14161240211) (lf 117653515894812) (lf 14161240211) (lf 14161240211)) (node (lf 1144019320927797406) (lf 1117004865827602496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1044961022799544484) (lf 8781442900588476366880) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673)) (node (node (lf 981871590588432522) (lf 139650191573046) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1044949476048404616) (lf 8855446081551400173658) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 925741) (lf 127555160834096) (lf 925741) (lf 925741)) (lf 1116976279532273688)) (node (node (lf 15369281699) (lf 131956831289446) (lf 15369281699) (lf 15369281699)) (node (lf 16174948559) (lf 828750301761896460) (lf 16174948559) (lf 16174948559)) (lf 8121147495) (lf 1116992772206690358))))))
set_option maxRecDepth 524288 in
private def p25257 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164091438b80f60e2a045c07501151b8e39d870c8d931cec364469b8e8a1a6a007c733001d1ab639986ac8d071ccc34146758e8219d2370c6e30dc11b4e37186d28e371c8c39047178e461c5a387c7230e1d1c1e39187068d3f1c8c34f46d78dae1caa37fc6d70dfd1b9638d87288d571d0c37246558e861aaa2f5c7310bd5003e32a800e9d87033c0208e7a80e3017c0384e598c263962760c6150c6938960408e249c4302047104e238102388a70cc0811c310e8604183a0812b01f404a421380c6084a1d1c08307450e9e04183a6842f018c10b421580c6085210cc063043108960408224844f02041134229810208a26fac0811be908ae040822a8277018409d414180c205020a1c0610285024603e8090812701f4049413f80c204fa09ec061027905fe03f817e82fb01fc0be418380fe060a74bc1571d2d151630985449d0f098c7434ebf80c206ac0ad813a9ceb06ac03081531ce93af6274802c811f01f40474ebb8c2a18c275cc04b1d6f01f4068808e86cb01941b24eb5835e12ea759c42909053ac62ca864c8dab1c6c36a46f78dae1bda757c0451c2d3ab620283bc9d5701d4060823b00760222754c0e7028e048a753c02906953a960d580b89d47079c1014ea186c211926fbc0811bed3a7e0228e04923703841ee80b892232444175891a9d3b25444a782e712cd1bd637486628d171d0c37a43a581060e9204dc09b0d1604921d4c08307513a6e4ff8a050b1e282a73cc06304a602e2739c031011939b637c83f28cff19fc04d4dff852e0b1a4b4c4bf1bfd19d633a809a8e5b39b410546c18e8a1cb42f546b585ce25a2033c057006a019a333c6670d7d00260a580c504860022346c2cf058d19a602b803700d1002602b86690e361ad41048009000639ca334c0570cd21a343604693813639e40e746778d121a4a329c00f013619dc329422d810208b274cc2570b751b9e39986e69d2f03bc35c46f38dae1bca6ffc09b07ea37fc33a415984ae1752019c03300ae03140c3806902b2042274ace8906111c9e0f3872685b3199c336421f85b2087a749c41f091211c2748c4891721398e0318e629d1f0b9c1814e8d8e961b3e3a286ce8d771bfc36b86728ce31aec38d86709d17034c13b46f180fa034c3784e898e721b7272bc41d1cad197632e87069cc7094c7314e539c36130a315c5fd0c551d263a587138e8a1c4a366c6cd0e92394a39cc73b0e7119f633e809a9cfb1c3c391874e8e071d1438146618606198436647478c0e1234320468181a239f2332c7490e8e39320acc6810e861992038c0d702b201c2743c3df01711abe06786ae9ccf02840538e668d7301840db82af02750886110809b0cee1ae2359c7330d65199e39986669cff1d24366466b8e8619aa35ec6bd04e51bc6025808e8d5f01f4020808e8cb3162c54b46578de6026c32c867e8ca31abc35a86510cae198c3788e7e8cf319e404d4e7f9cfe01aa376c7330dd93a1635a871b0de13a0e1f184ba9d030c3422683588d83019c000812284eb09d404d467b8cf6026a344c7330d111a2e34487330cf119ee33d868b024509d633e82750cae1b0273fc00506a939f603e8e668d0b1d043424e6980ce026c73486628e4f097c03182ad04251a5639386949cdf39bc3574e7b80be01c2116c1e904591ba63a086e88cef1d0c33b4e799cd21a820c0c07f030139de05082769ceb03bc09d4e738246019c738c6851cdf1d043314e6b810239aa708c0831c2139b635a809b0cae19f2735c25b04511af604d86bd1cd31d0433a4e678092023a732c06304be398e0f382129cc30b443194e5f80c6097c0f382149cbb37b43144df1867a11020c2c07f03090bee2fe8df085f30bec05982f89cb7166c32446cb866e110232fc65f0d9507c60f881f30bf139662a486309caf10e4383862d0cbb197439e4e55838a130a729c6d90609394609882c89c9f05dc0c74e4d8bfa190271ace350d99196e39c865b0dba0c0a725c61705a218d2724c6df0609391e0f5802c8cc3198436c4e458c121902721c305054a390636c86c58e921b1271fc5510ba938f60e483049c770474152469d8d3a1c1639d87048e231c443a486989c73184432446918cba1a4271bc7170e461b4271ac7490e6915162a286309c67037413b4e318aa218c2717c177120938b632d86c905491cbe23885eb0e2a1cec3974e2b8e021c2e3a4870a9c5317e4713c027005213b2712c1f704ba089a711c25b0449388612c82269c3f0e641de4e1d8982386e39c873b0e3d38660f482249c2f017c06c807088cf0c5c2334e1581060f8418b83a88ddf1bbc345c7270d15384e05580b1005907ae0f581ed0bf138461f183a89c1f019431886130c2a0d92706c3eb0171382e07a84329c1317b42f984629c0f0a442fc4e0581ae017c0b2807083bb027c05681d883af077405081d69c07184431a4e01816607626ffc7410df1119e04183e10741118623385ef08c137ee1b38460896b020c1888dfa896312d405a84b09bfb0f7425b4dfb876e0f641d04df9840207fc0164df784ba08a26fac1ef044937ce1fe8411017137c63158def8c7e37b639a8deb8e921d1a6f4c6010c59379e169863482ff03fc0bf4de58be617bc297852904c2084a6f1c6030c59378621284270059377e4b185791409377613f82e505b5376e244841f08dd) (q (ReplayFast.packedGroup 6 0x121442e84871c891e3601080a70276050c3c688011d82056e0ad81570cbd1fde0ba87a70042029c09d81431ec6200417288248fe320a476788268fcf020c03f8429094a12123c8c08301023b8a3c7c78f10a615fc3f1478f8ae615e43f347578a7a1f3232fc07d00fe0ec63ab880a82eb029c0108143076205d432f878e8eaf1d5c61e818b18011e3e3d387910fee180c13f811b0152029c03e82f7103e0b945fc82a50eae0b7436786c68cbf029c010814302ea1e9c054807d00fe0bdc32f878d0fe205dc3c78eed100a0b9c61b8bf7031a331475f8cd88f1f029c04e81d90ff5197e301827f02361fe43c782e50cbd1fe601081770ff23afc4064cd39c5a1d32405c80b19891fee3c681770ff301f403f87f91871197e152862d0cbe1cfa3fcccc7031a2fea0bac0a701520bdc0ba47db8e0e1cf46f142d9893a13320bac021014e050c1d8817505b21f6c04180810af2160c3fc87fa85b30084053813b02aa39d40ab87a7028a334c0bb82d899a71e3c03e808105ca353460e82390f1505d673a8021014e04ec0ab81430fee1e440ba881e8e1b122c23843b1810601fc75942d9810601f4040807f1986336c5fa8cd3177a0ec405f8239006201a416c870c8ff33b3c3fc4bf98c0609fc1728e4297bf197421c481d831a061c5fc480d80fa01fc7d2480b986e06345fb4757830e06245ef42e9831630120bac07d1f520ba4172817510150ba660e81891a0105d67d481750eae112c041807d00e60ba4175881d1dda20340e48bff1a0a062c2368c3b1a12055422d8bbf1a0602f418683cf0cae0d4a7d4c07f198633640e482e505d62034776881c9f4f186c3254fa5989633740c58c1e9ce309640f782148cd319a473881229f47094c7ce41f583ea07dc2fc4fa19bb61224389871d09853e7e03c82410cf93e760f382149f3712e405084169f33181431f4f97835a02e27cac0dd1f2706bc05c4f9184a238627c7c0291f02378408c4e8581ae3a1263fcc2300723132332c6650e69314e6ec8d410a1a37121adc35b00590a9e03082a6988f314c6238149197a157463f4c47988e157462d47498e9211c2153c06508c10a8615085e3054d3e361d7808a9f17097c17b4f898102096c05c4f8784be084a7c2c1ad05ed026e02c809a9f07014c0164f8189ca3dfe31085f884fb06cc12d82f684f309f405182789efb0bbc6f18ded0c813dee20d84388e0b106c3824f7989863dde38d874e8e0b1d1c21c87050e993dd6214847e9ee70cdc2244f71864610da7b7c54f1edb11042f984fa9ed7108c3654f69884611027b3c25d1c313d9614a86349ec718547af4f618c6217b427e4f5f85aa18d27aec48b09853d6e21184429e1b0e647864f598846111a7abc2e705bd3d562a684fa9ea704c47a8c62308d13d3e31182c69e9b0cf42244f4b881e134a7a4c42108853d1e141829a9e8b0d0c2804f4381e205f27a0c40909a53cfe3118131058d3cf6243847e9e7713742b44f39873211f279bc73d0c593cd62fe862c8bc31c7438f87030e7210e42f0862c9e67138426f802c9e63168c05c4f2f8c0218b4796ce8906093cae13185b49e5312042f7864b1e4f06cc7834e7f86ce110234cce7f0d313c9626e84fc9e4707240c84f218e2a3c7e39c862c9e3b0f942da4f1b883a11ca78cc61b0c9d3c5e03e80d101711a8e0e686a301113c560268090874b0e941d4831107891d1606f87449e270d5437ac6f500d50f4602c844d07a21bbc0944f1189c615a2020c041012111de0d880f702f905fe23b817e9e1f138c2db40fd81fa05f2786c429092611f2785c0f11e1306a40be4f0782fa060407f847c9d7b13ac75e45218a3614842fc4f0589da17e2629cc53029232ba781c0dd03a93c0605981d49dff174413d4efd8c3a191a77dc49d09950c6e18d83190bf13be621084409def16843234e77883a11ba737c0b31ced019e0f080671cde082277ac0d904ed3bce1f383649de301840db80b89ddf13240ed4eed8c3612743254eeb837204ea774c5a90c8d3b1e06c8ec69dcf005473d4ee589ba13ea771c5950ad93b1e0218ec69dc3095c13b4ea580c23a9276fc2551c653b760dd82f69db709540dd891a9c1b06ec7064ed988421b2a2cbc59701713b5e12a82768d6f1b5c35b4ed581de050a743c1b700c23a1a351c66b0d453b4e105800d06a90ae615f82b90bf13b4612185090b8a1642706c2631c193b3e26e856e9d9b138c29741fb83f619b228ac51506c93b2e2fc84f504053b260f582029cdb19d47364ec782c639ea33bc1250cee05e2762c2af05ed3a0674082f69d53191417c430f861e0d92742c0451cf53a0613186469ce70c2c1aa4745899207623a1c3db06c91d0630d86468e77103c2ee4733880a1772341c64504c60bfa084c0890cda1a0c084473181aa0eec048472d8dc20c1218ac315062617e2356c61b093a191a0fdc6ad03f5057e06b815f008639ea165c0d5011d0b0e16185f105951cae74283548e5303440ea472380b61cb2328c05d0ca1087e03c821e87a30f44740403381d200ca390c1991d5100260cc80088e1b01d4739406b80ae01aa034c05700d1082602d8208811b01d4046417980ee05e21aac05d06a9022603a8088871b01ec1c6435380ba0d4a1acc05d06b10d5e02e83568417016c105412980b204a2092c0590249049e02c81268247) (ReplayFast.packedGroup 6 0x3a5674a862ca05f04c4230502d8c120bac31f502b863e0ea2814c61508bd3c861f2825d1e41409e30c8532a04b0c7c18884fa9e43089c01583a888df17f4790846ea04717cc2f6845ea0430ce45ee501f8e36131a72dce5b07514076302858d0c7911be20e846ea037382c2fc5019885a17e280bc42d026e3d4280ac48f1b11404e0668e6ca02315d458b4e57820e395a7f3cfe702dd386e70d862ea01f386c26346658cca18b226cc4d90b1e157a806cf790e8d402e20184caa0130ce428050079e5a378a802c58d1f31400e0d480b8a00315cc5ce4fff838a22c20c7c1c9031d3ff6308864a9ff706a40ec4ff99d1a18fa428cc3f18aa12fc62b4845974e15ec5cd4841908215cc2ba8844908321042bd88509efb09742db481f8c123df2406c81f10193e6e1ee8f9a87a3069c1e8408d807602323c6c41b0f19087e125821e806705340194655836a19520c2c1b503093efe01c8fbe9a9b186c6a64ff785d639123a2c1af0e891c8602c87209c4b096c70c47e18b0a1f820bfc1b502fd158e2b18e249beb09646fa40038a1a000a7fac25d01713fce1f784c08cbb19746f44ff183ce084a7f7c1e7042d3fb62fa852e9fd7031c0014fe98bee0b227f3c1411daa05c27f2c0d5012519461f2825d0aca16d2001c0030ca13f8e1f581bb0c8a12da663c61b0852129422f4bfb894a3dd25b1ca650afe2d8a174cbfb05d2331a7f0c60b0c02181c5d24fdf8c42136c2944fdd81b209ea020c0cf00813f6e0f482029fb3108c23f4fd7836a3d0a7eac5f9062a3f4e273802c9cbb17f472e863c9c4307bc7104ec58366096c7624efd85fa3bf417b465587c611e425b45b389d20e5c2b445b18b6202dc2d9420984a608520fec1e1041207f432a86b09fa30134047424d8a1a09327e7c2930a013f3620e84369f9718f46f6862c9f93196c3174fc7853e0c0a351c0bf0d453f1621985f897f706340c38bfa9f8717bc2fb82cc824b069c22681249e6f09b4184470f8c02113c3878f369f8319ac0444fbf831a02fc0454fbd8c460b327ddc5ef08853ee62f984468eb30194031861f0a5d023611d808c8e470784104409b843a377202ac3d300aa069c22687590003031c12186750136198c000806883cb07943914fb1815e02b417b4f138436377277fc6650c55370e30886309b7302bc04f827a9a7f136c27e4c778be617b4232453189b614020c2c479030914b629885ed0a5930ee2fe863c978f0e642b447558c323ec2341c2e71c990816186838a801b186c1024003801a000c78946538c8a0b32262c6110c6500de262803707da02bc056809f00ca018402f81db06a21d7c3ce834f1f720e0c2a88c6f1a2e09ec3e4829f19f6171c68786831a35131626286528ccf106c21b465385aa3662262c2d51f750d4630b82d11f5500de7de82d5006d047e3338272806f1d7c056809f03b600dc08f8fbd00be0b441a88fb917810d46056809f03b63ee4032806118de05243dc8fad098a1194102871d08321ec43818438869f018c030805f178e31dc0a58cec840b019403081218842119208fc0b1015a185461d403780c232e47e080ad013e00dc0ed8d1702961d7a01bc0651b86018c69f80611972373c7df8fc11f7a02bc056805505a61d543ce8121023e0a7c6d882ff0c22191c3188eff0a920dcc6be87c11b72090c063820506a20d3c01b86529f83017c5eb4f0f8a5e3c3c2984fbf80c2019423087b29f7b36647ddc0b1015a18d47608c3b8c2212e25dcc147177130be61d814b029a30ba61dcc3b029231aa7dcc7b903961ea27dbc0af015a018c03082fd05853ed61818fb38dc21d427d8c06500c6166c29847a385ca1e8a7d7c2e50ed13bfe057809f1dfd3eb63af87b3023a1e727d5c06300c20a0c1644fa980ca018c7c4c4db0a5d159e2b285670a511946328820a9c8339041824f678be617dc0fc424d849a082a7b1c019003e00940158ebf9bc211122b8c4e30ae13ace2d384e30a513a9e18883a09d4318743244e7f83e2084a33ec059034e19f272dc42b1c870c7c2fc4e3b9e5a18ba716c3e50ac20c7c1d14e2b88ee118a6a6c49d0996108473f845e8da31b4438b84709a4b018409e8021017134160318215004602e2397c27f02ee1cba388c71103213406043819299b7166c66cc6190c8d33362108ccb8c4617e23a1c3810e860e1261ec1ad1f1130de26e8ecf1ece15a261ac39907852f7626d8bdc982b188c22f446f891611ba603c32f068200b20c9c1930d3a10ea600c0151d4d2fe6175830497ef013404a4bf39a9e308c1188d6697df041c7bd4bdd8a8613ea42ec6191cb5214e20184d28fe316143f84829987630d40c48bdc8fc3020c04087e08fc7178426147e18b0215dc3f08ecf0fc5209e30f8ea0904b0bbc17d481f846a08bc60a480d980e08c4692480b810601f420483c0900b020c03f84970901121603e808100fe05dc043848517e608bc5f848018a6a13f23f8c083010215e42c187f08ff7107421c4175810601fc0ba47f78c1e38ea3c6c60f023a041c2288e2b0871121603e808100fe2fbc6658231199905d6211848282b71fdc0ba87a70042029c09d814301520bdc3c6848502b60b543ca47f98a9618c2287c50f0bf11216760879504fe020c03f84850da60b740bb8eb31075121603f8751090a20ec0bb8cd8890b020c03f84290fce))) (q (q (ReplayFast.packedGroup 6 0xa0c7c04c2f8b3209442ed4bb989263dd25dacc2f177e2ee45da513d866a3d8a56fc5850af22b7a6a2c5930ad534868a585d88bc7178c3204afd8b0a15e457e4d1f843644f2606c5bb0bb120364068d45181a08ec68f4c1181064512604cc091a8e305c11a8d2698133024117823b1821302660482311a41283617582e71419455e17382dca2ab02740548276999710a4665514b816e452a128c25104ae15aa8a9c4dd20a2164c7c8856aa2a3094411241b1836204f28a7c05309f545368948ed69dc316ec770514b814a09da8a4c1e90455451e0d880f702754516188802c9863121c77f4bb7977630fc5db814b18612eee8a28bbb029a31ba8a2c14702922f028a1c31d0741450616482c5036e04f289fd135219b406486650fb814243ea89ec5870ad53d3e0988e511e9e44ee12f8214a2730b9c182513789ba3cec2b781e9224d44d61418cca937b16144de51338c421cc42fc5131a24617e257bc2e515ed44be4bf899505ca26a235ad1210d6a25aa896c2c9225703ec2fc51298146028417e50198c464062893c56f0b320892891c285050e00b2398c289224501360268730a24b06e40b745bb814602942dd5123851600b2890c2eb05de260288fc261042937be2fe8dee9f9717f47e5400180b6000258ac48916293ef6311842d051617e225bcfe3096e12c40dc8fbc9ca3188c7284ff98bee0b1216fc2e71ff20b7a552c2e705d62a92461c8c31945232e6c38d650602341a464c2e705b522b617288ac918705245ea48c19182232424788c2918f232c24488c680cf090c033511d82723d4288dcb1309162c72079c0f301ea17e288cc1ad05f9445e1739004a22b18044ed4b738bfe2dca008c011003e017c032834b06f9444e0de84d2a2230f9c1c1438f87820e941c78e10a21f0e0c6148e7aa21b17bc220510b82be0df2884c40f07052da620e841b16d1441e20d89cea20b1884295510385d60c0a718c6171c61440630390ed0c7943fe7d9863ea1fb0bac396902ca1f7029425d50f9883a107c5ab50f788160fe405c50f58c3e17e47e9c4e51fa53ab619b8eaca1e7425401650f18662111a877c607023a3fdc876ce7d08a143ae2f484708ccb17f43324f1f8e8e3c7c3a64715883e1c5286dc54721b543a60a282d6a1cf0d841bd50e58b0615d454d50e38b36336c2eb8edb0ba943865ef862ea1bf14e44f450dd8b0615d453247158c1e0474244871508e1436e1b0852c8e93181c20f848f0e9219027bccf790c8143661698632a1af18547184b99973215cc2bc8575151d4356245848d16d12306245848d1181427e245909e8cb3163c32c439189520e4424047158e2a1142818c3e51c860ea21fbc3f72061417e0158432968f417c5a350d386360d9273fc2611cfd434605284b8a19f153c6e14def9bde18b2866c42b1bf1432e2a78ebaa193186432450c7816a105a862c26d1331430e2159046a183051c26150678e3a1d2c83350bf885617e2833c607091a419a85ecc0709f542ee1f183a2a163136c85850b98b420ffc2ea50b784c2084a85ac3610705429e0f490a6a167136c27f50b186c2412a7bfc4870c95387670e862c96672ccc2c2857714c92cce5998579149d39d626d8f7e88df0e24237470d883a1c325a0cb410aee15e452a4b41968216145424b6396c615cc2bc8a669bf739d46fd50af881a0f02856c5fd0c0617fc56850ab8842411a854c0a5096512fe6878dad097e36c281fd03f0785429e1288226a14b0c441d14b5396a615dc2bc8a5e96a72a742c28b52969f2d3c2bc85731541296652c8a5b8aee15e42b98a5a970f42945c3857914fd42962b9857f14f93f567ea85790ae62a7a851d0a30aee15e452e50a3953616145a850a1891a410461d509f891a2c1a84ec5ef0c613ed67da863ea13709842db5099863e13ea7eacba70afe2a6a5a7cba90afe2a7254cc6191fa9296652c8b4f0b0a2a6284bc311074d29662be857f14b140a621090288e2b1b8c38a4b99973215fc2bd8a8c97332e642c18a98927f24fc2c18908a077122c81d50958c42424e27385f8a123123c5b5508f9ca618b2846c4db0a7e13ea845c61f0bf142262ba8579120941fe2ba907e9c931a7c72450878c423f52842c42300a6013c223465b8cb618a2841c58704ca176a833c63d20ce1302840c58f0c0a18f283fc579148541f620785d8a0f7103c2685079891a18f2831c58720c541de0e4830882b305642ee4e999d32177283ac62105911fe630a87f8a01b1234806507388523052838c409099d41be20484caa0db10242ea506b880a151c2ea4e3f880a38fa834c6110c8d419e1f685870ba9413e82783a2a0cb012c04a506384ca1762721c31d1c85418629f90510a5a17647ef8e62a0bf15d482b504f816e0294827505d8baa175c12980e104ed416e20785d4a0b30f9405c4b47968e160c2c08a58968f2a342c28b46a0af15e42bb8a56a09f09dc82750558a9a13f2829c5470a59414626d853f09f9413e1ec83e50bb541361ec83a2a097187c2945049862e0f841d14c2986f6011c1c1472d8e5a1d4260dcc291836172c61650478c3617e2822c1c903862332821c61f0a6541067bb84c0a07f0ea41ec83c49fff3ffc492503d839221c281dc48d16cd3c7e2fe8f1ea073072481bc2e5200d40d617590069c6f38dc170503383660bf2818c4070171) (ReplayFast.packedGroup 6 0x229a5f1cbe3046a08bc5f34be397c608c463a521b879639b28dfc62308c51aee06183af078e1aec0444f8f87d23e3c292802b06c91e8603c87a08df7128477b43ad80a60d2a1c6c3ad237e157437d868b071946fe1d691bea43306d408046bb8d760fca8d7c593235d46060e884d0914b074426648a391462292573cae721b343640e581c511c143664ce81c311d12b9e443887d0392217a129c25304ed2afe5738abf05ca2c3a845c2510b32175a80ac61721b13db61738aa89c6b0a4c79247a789b6166c30c87a70a51310e210908a981f0d9c27d4bff8672140a5e2c2cf1e8d120e241920f178a1e3a241cbc509052fc66f18e351bb92f16406875697670874409c08300fa020403f8087181e2fc41c4817710252036041807d080a0f02174c2e917fd1fc619e8f6c8fc30d941bd47d9868645c23dfc33d1df11d5e3f887e112a5120e3df875709051f4e90c88188f6f04547a647b5822a3d223d6c5b50c8d1e9e84683670ba91e86125867a8f0f08d41188c428cbf166c82d4571810602042b846338be217d429444838fa62f243d384830f0e1e843d680a9014e0b9417b86330f6a0a5c32f47b5814e02748c046338152029c17b87ad0f420b9404e8277101a1e6a241c535098a18cc30a8483014e02ac25d80a905fe1eb43d087d90f4e1edc3da82e520292ec619c9170975f2ec45e28baf045e2eca5e2c231046a2f12406c07d0102203290cc21d0fd53fb62f88fec8907020c03f85ef09052f2630b8bc8a42f1bb41aa4e618de647825e4c5351cc12f0e05480a705ed2ec65d88bc304762f228f9c61909c647ca90ac0a9014e0bf2909c405067215341e285030de21cca849c61921254846014842f1bfb120c6fe847ca41f02040418ecea41b12943a050ff85ce43fc89c520b84c615aa1ddc4930995033e1c08383019e0eec78a520983a2127c2664f2d8c063cb2256c4ad1ded105620a88c69f2b3e542ea520788261772067c0d5019e0e0a468c411118f074c26948c19182231c46852058c420b32901c36120854806271856aa3ff138c8fec5a50ad506160788184a3f706ec25951f985ea04f28fbc31d08ea0ea28fac2c5059206dc8968ccd02793f5e2418fd708f947ce2d28528a3e3012404a51ef868611028b5d16b0059461e2cd853f230e17527cac3eb1f2947b630d84af0c9532fe30c85a50a55068e0cf81a3197d47ae2458c3aa1db181c8768640a3d3106c3038747091a43b28f3cf4900a211027fcc2ef04fe0b6a6a2c3eb23b1330e2718d4497eb3fe46618bf4a3cb10241de51e38b263c427fcc18d17e933562f78ff8965701e403b8cd495b72cac56d82ef155d3e1e0f382bd1f0d000e1ea8002a3c3066c065867ea3bf16c42da83eb0c9519866ee82e50cc13ece7d98bf89d9b132c06f84cc987316dc76685b897ff2f8461c8189187d09361ea81e1061609325facbff030e2fd2661c18b198528068ed8a00999306340c58cc8940327e450485371401476e8ed89f723bb14ec4f951db8a7214f44ff51d984c616da8ebcbd10296325a8eacbcd0296322a8e9c219042a0acc0f841f583ea089262ec3e31d4d314662e844d18a11a4e0fa8e22848b09143494c65833631928e8c0fb028542961ec90a4a39f09fc16e4dfd836a05f258fc1b90281248e0dc8dfc84b307bc12c8212915f3fc402280a31cf506c607b81b0862f0f8418b836490d322bc0e581c910d122be45781c5124524f649e8b1f116e0714496493da39e24f40e188d0a39f072c0e48874a39b46dc241847f09fe0c4485d51cb8732120a8e4c49708fd471e0ab91c581de04fa8e1c261043147060db8140823f04c40b7406b818e047c03544c38912130a8dfc3c707e546f6083843ca3770b4430b8632a37313941b1852ea2b30b3c14191591e9d46de2f9847f09060c7c85d51b58c36191c25291b387c60e828d8c58d0a7620928d7c4e30a55465e0298c109e9f0b3c7a7463d8e3a1d2c26085c30c793fae8cb8f348d87090c7f54273819a09cc1f986ff0d850d4e06b84d284530f3c186835283ef08a411281f70ad146b626e856aa35716542eb51a98b2a15aa7bfc2e31efd334e3038cd30e8d469e7d99138a34b019403084610fe91fbe17387ee906f188c30e8836a34715941d14e9382ee3a4a3bbc5810eed468620d844ea33f0fb41be519d867a3d528cdc06300c217d42f682c897bf2f7c314519984fe0b9415151978e6e46563818666a32718847d54fb99f7214028c8c33d17b93e3e292911e9e431594790408d818202326f3c6171bcd1cae0158f8e8cf7016433d424d8a1a1cac126518f808a391a8c6c1c30d39462e308864704c63ff22d7c6190b5e19228c4c17708e1461e66d859b10ba14fc76d85d6a30b18447af5183835a3a028c0c2d503a93e16323864b04c63e12796cf2d0c5145fe20784caa2fb14d482d4f318b423cc234ec41d020e10e434e8e4e9f2b095c7ca517b892e133a8bcc1c909853a6674c85d4a2ef312c5e88149192d39162458e44a2eb02cc05a85b6a2e715ac6fa8532a2e301f404183c2a2df01fc0418482a2db04dc63b516b8e6240628b4c12d0591459e2f785f10201459626f833509f5458e2fa85ed058d458629185f8a2bf121c26648a385ce228a8aec1bb05f9456e310852ea17f138482a4fe18c4642fa5b9cfe116e545660f38e50a28b)) (q (ReplayFast.packedGroup 6 0x303a8e7c5f50be604dc0804c0f86da303a368c177083a1b448e74e4d82ee3932496cf9704be3fa2488c9111233246449682ef1225497e76681d50999457e0de915e8bc7178c8ab525d83922fe292dc2e5239d246617382e5123138a60e4913881fb03f4714817ca10326844d49081134542f62fa828b217948360e490fea40f140491691b6a02310242ee4f518c4610a4252920d17f6192c90382f305ea11f41f28477063e38b42b0817d1ea2009c28d84ed242616d258dd011163538ae249906e927710a42528bfb0c3638aa467c527059122ce4598b1b1276070c46752599c5a11f292bd12903b149561b38c76a4230b9c3325207885212945fd861b0c96411c566c1b301f92a9e5538acc9e7b05cc79e41138b2a4832086c10d022600b24a5c0df1295479e0e591d0827703bc09d50798c0e41e23d3c53f0f4d197e29f865e872b0e549084eef835e3bba7facff510b908161e782049f2710447c94157857a055a8dcc0451d45095e04182569a8b19146a24cbf89c632fa8c7c61f23712dce3138b72895b186c256512d8842479a395c0250e55433614190cca1c7017c8c75095851644b225bc3eb096d3fd63aa90e296e717f45b94f6f867a3dba144c2892129391e2b4856f07d23fd2048c0d10121013e0278e46842f085c10a829d047e19ea7f4c5ef1fd141861ff859d06be418281ec4031cab0ce41de492784be0862459c8b3038a072c49348b3a07a22ca70dce1b1ca9474689c8e891e6942162468baa9f6713bc2a94ed5842a3e8c27084fc9cd315349034d01823a3402729ce531bd112a62548ef69cbb161c7ef4dfb870a0c3c1c14d0185de09fc6694bad8b0e39725d5c1c9040d2e8e26d8f890a5209845d14ba7841e07e23fbc27f0fed2e968e88ed508852e8e1f585b69743163417d445f86c2187c210845e97171b84881494b87be0e2a374cdfb08811a1637285908cc7041c2c4c65d1ef50d662a685dc864b070c6f48e892271081e7d98ff6824f0c9420d81071a01049621190851d9102f6269837502d101a65c581771295015e02b8ba30b1e2e9a02bc58b0b1a2e82018cba5175a16245d5400b817a00c403486630d0a1ba403a8057034e0f4c092844d1cd2002c093820706b1494e30f8464a4a315d42c18a469e0f3c1c24051f98b4a3c427cac61d058a47e41644c7386723d5261ac3991fae10c408c8051009230d25f2cf950bb9088603c822097c731cc5f18be4a49f029405191610b7137ee2658dfb0999493666383691ed12fd616382c904be2fd234cc17703860b947278699239d3d962f78f64a27f0a0c89f524b85c63cfa360c27f0d810fce1e483f287870f0c2f991caa49306e425c524785ce1d1a5efc41b0c022f7a305c5f505160a2485e45eb89ae182c2f540d589ba0f0c9168c3503d2012c06a50eb8a2e470a60ac619094216b4323435ba37e305409b835a9c9b393416ec74b0d9e1c4c87582dc98f305f40c181b508f931ce0428be318e608ec63c5245802e009c08c4f8b84be3b72780c0a31e013a5e2a68f249d033a043254157836e3e2a09dd1c702ae3a5c8f6813a8deb0f641d042298dea08a2921c09d014e0762920c53509fa2802879c283228a43ca91fc431085e37e291ec5952477186c3244aab954a2aaa2d9c02b044a08ac12e85b2a4730e647714015804e00541015237896206ec42e52358b2a1922919c2e503863cb22ccd1e31986119c2b345978b32165a1a2c345088d48c614182cf02220a6a79fc283059e3cfa917c1c31c75482614182cf1e7e482417e5217809e01140b64e5185060b3c72850198552083c80c8f82a3af0d847c44ef1a2523bc282cc3c507820c441d44f9383a61342691c26d06053066041806304c24162609c08307c63e4a605cd231832302c1178c12a39b100c1e24b7b89122dea5bbcb770ae62dea5bfcb7f21aa2e2a334c0c50cd13e5e2f785f7058d3c5688f856a882b1bec20a80b89a93018c76941e584920792694d1d71a0d22a621091ee914f0cf422285f31ea9228e2c391ac8def3c948e64697843a3fe234ac1bb09710f0e1cc856e81ab023c05180d51c3e089a165c3bd05960f0a337c5f50bda0b121c5c2631f2d05e6631818917d1022e45188a705d60bbc45440058796030c1d7846d02f21a5c34a86f70cde0e2c002808a9a47348c6a482351a51348e11d82311a450ee61dc8f149da7079c7c14bf583e20852186c30d242d1bf612183c90a162fd437e86ed0d663b4a12bc3e504ae47da739c3c91ce548b626e8500a457191487d52298ac211fc1d445278a3e149c2fc51618a3a4582913c6470bda15a2912c19d12d1488e1e6824f0cf1488628c821486af0f4c2268356a43f0fa41b2521d81b2094a895c063057617e418a80fb1bc210ca1aac30d06a9404e2e3901281f303e48954969879625a28fbc05f01b202e2852c079049619e27c1c3151f053db60d2865698eb06e409e4bf5819a172c1fa4af387c647da35bc12f058d079603c81e4876f0edc852451381f644ca105c6b70415143e289850e87bb02e47988ef707ba176a52fc5830b02297a414cbf510512b6e56d8af305ca2b42566cacd16520b945784aa7954e2ab41778ad8954f0bac1738aa697cf2b6c1758f6c916f22b45078a2505de2932456ca0d14460b9451d445988aa11640f848a7914622b445b48a39146) (ReplayFast.packedGroup 6 0x164065824b1ad636ac6a8830d00ad092e02c824b0de6355a125c19900b2032c03c90a5244a478437686ff06aa0fd46e484bd097107360658db5197a357c6e38dcd0336016403c83c90cae0d520d1c129021603de1bb80f722cd04a61bb803909060dac1ba81e7008a017c0388f8724fa04a412c8e6304263fbc13085d91d46232c27b91ad0a5218644b589a5134626a4890858b1b6904a6101812d180d02ee07b803909060dd40228e851d5e22bc73d8ec3053a02ec094818b1966068c0cf8d150e42051c40e86890d4a07346d683011af50816310925318ee40647cb41a386ea1c9c6ca418b808a22bc310805f05763b4c07d8e751d4504a61ba8c5481ef03dc8dc812906ea062c0cac2cf1b290636504896504da269a0c5c06f04a6079c02f8039090646e460380ff06720104022832f09ee0dd412c8e651fde44c430c818b1d3e36520c5ccef180633e46868231116d03de07b837503ce06f48dc84f7067204a40378d1d04a6096410982610bb215ac52c412983ce017c01c8483180e03fc19784f7008a22bc73d80a322663e7207bc0390906079c022805f01ed00e61ba81290072062c65a40f781ee30b20c5c37524fa365a01cc0451d4606341308ff103ce447c28e85050a464874377836b053204a42b283c9008a017c1978339032a020485e8c071f7a388413a912b186632c46468c6906aa0334375866b007201045f640398072062c7c64195867a0cbc0f3818d223e141490e86ef06d60a6409485650792065403f807d034630cc6588c8d190231a45f68355019a00e4118818b1f821baa0d1c045013a39ec01082611fe2079c88f850500e23e1c93e813105764584219846b1a9e081467e8d791ade032c12581a2840b03341208d93034701f4039807f079201741aa86eb0dda1a2c33c8205075e309c0d08bfc832b0cbc0c682611fe2079c88f851d243a1bbc1b581290aca011402f90bd180e144c603832f223e14742828261079201746588c8d19023ef4710827500f60d54066824118d21bb433c8195034606841f584bb0c8a329a0c6c129008a079c02f818d0d46085405480a31cf6080c603812d1975063690e86ef06d60a64094856503ce011402f8259042602a405187a1237206340478c071936359c6118c4d1a9e364c63f807101ee171c66482310d751e867f7850503ce084c11f8e650792017474f927d18e232c465386f380f639841aa46ef83ce01142b386ef04b2084c05b8ea30d1f0c4434746ef8622079c02286a31ce2085405b82030d1f0ce48d683a28acf0c44022805f03ce304404182611fe21cc449083391d451596656927d1b1d0ee61e685c707e904a60948d191d3e366a1abc1a50f4109d6197807f180e03fc899412985320dac022805f198209d414e81291ce21a8c28e8c590e421a3c3798dc50a0a02042b38357062215948998af31ba904a61b58cc104ea0a740de811b0532079c02283b91f3a141435181291d5e0514101816b065e0ce43938fdd0b3a454c1d18c590196066407386ee82530ee47ce837506d6330413a86a30a3a1884282829d037a046c14c804503ce017c8dc83390506347473d809d1f060394490856f18be0d646a281290d1e1bcc2b38dc4825306643908c510251317e065819918b2051c377c7210dde317a68ec2cf02d5317e2b38d551b4e36f41e387a08acf0f2462f43b986d6330413a829d019606640de811b0532011402f80a304be39ec62c81450ace039c6e58dc51aba36cc1e787a084eb032c0cc805903ce096473182131cca3fbc051823f04c214146bf8dc51aba36cc6ec83c900f20c042e3922304ea1bb41188c5f077230aa660c3751ba1159e0f38c110516080c0b584f706720acc2b389210bf246b4218909698bf0d546e54c2d980e3a8a351d1b91fbe0dac5ee418d831a1c9c6cf418da4f636dc0228c5f1b3e3a7c93e8d1d1982066c0a386a3053a0b3c3908eaf1cf63b0c3448d83017630b43528301031a0732351c19b237209647318fef1ac2360c8108301008230b40c6803904621a8a93ec15d056222ba93dc2971b3d49e62a78e4ea217134c0d784ca998b10fc7054c6d9e96103c885494b8c9613344a584ca98cb185c31a4c61816a0e820cfcc61033e06640d28cc498c331840cb81a118d931866328c60a34737d473582c49c43018c0168215042610c473a492187ca447c753843122c124661f291a28acf096473886210ace3882488c91112322482848d091172149de2a88dc29bdb378c6f6902ca4eb23cc29c88eca4e7011c1a552718852118a809c5ef08fd1e1e0d681d882130f3480940e98f0e2f82060c039018208c4074818b0211015e03c82410cf100c602b8030a4df10242ee83c101a63f42396c72d20093f461e08fd1077949b69368b4b0b0a2a42936c5830b022972872d0e5152215e45cd526b8b0616044a95269881e3d2c5f284caa4cf187424b864a9e8b47bc2f98f44a4cb18142458640a4c70de41e2511b838a1a72598c4872236192c59846cd85ca1b3492d51838b2641aa727c3391dc939267248e4e9c9b0b9c726483d8e6200b42758ccc9037150c69f471985ce3a2238bc4cb09a6121c93142d98c361274325918305b1178e38c87170da61d3c2f147979036200c4178797107a1b4617286d0a4c706f4103526185ca3cb2744c3051d1218aa704c4611c12)))) (q (q (ReplayFast.packedGroup 6 0x9d603080631fd201947a9849d1f6d094e30e8faa8497103c2ed424580ca018c629423f80ca018c27185a5204d089e5e385f31e71085e031806105ae0a0c902405780ae328a104c1151eb5081603280630eb2410c29a8bac839f108c19b8446839b180430187f4834717d42f885f70a5e39fc319419f80be01840b6419b8ad215bc12e81f483330ce427d418989c2079c27e417985ea47b20b1c07f2005048e27d820281cf11d41f19142800b0a6400240cd9a1230840c48cde807305dc3a4400582c63fbc02281e7042a028c73d913b0072046c002861d00e100c6311846518ee17dc02c4005800a058c7f7804503ce085405191591cf500160f381631fde011410a80a31cf6080c89d8039023600140bc81e702c6447c7388fef008a08540518e7b040646b42778145053a44ec1048039000a14d41bc83710a9e15340cc8487019a00c474d40cda23e44ec7388dd31b0236d462d8d5f1b8e0f2406681a501ce01e410b4031a27639c40188b730c521cd46f5819b033e0f540d2812318aa35ec6ad80e700f2085c137908082470f5473885c71a8e31246b9807901ce00fc185821702460fc434386ab0655067e6d685c71ad5066e6e085c71ae906660cc8e9b0332066c2e38dc11b5a373c31d844d16ed066e6ba8d6b1afa18ec22689da8333374c6c08db518b6357c6eb80cd01ce0f2c1ab418b84da237a0c2c53d134901667f0916a80af36c42268da480730014022805700b2061401c81e7008a017c7f78215025a080c0548f3309f5061602c805702c63fbc0f3913b000a01141018179859e458c27d4163800a011401c41298c4201c2072d13b00bb447c750405980b23fbc07282b300ba325a07bc1810201039602e81e700b244ec7f7805700e30a0c346405d80ba079c02c8215016e02cc054911f227639c47f7820900ae14d4002804500be01c40aa927d05820aec096813104063ccc016854f235a15340618f63061a193c46580e516e618a439a8deb0e1604a407b841b083e2c02094cb0f161a2c2c583858d23d503de228909f1629039625e864f00622cc46eb405d83ce016410a80b7016602a488f913b1fde082402b8379008a017c10184f500ba01c493e82c1057604c4061830d09a2232c4ce405d80ae01647f7805d01ca06f468e40e5992e3a7c637405d83ce016410a823f1fde0a7488f913b1ce2082402b837106f20514002815f02aa058c0728c9318d6017409480f7196e322463e8ca107aa032403c819b048904a66488301190903de06583c900ba03dc6438ca9193a31ec65285c707720c2c03c86f9071a19d464f8185033d03de065819b039e1a9c35086a90daa19d437f82f100f21f0c1fa858d1905039624384d1196631bc65e8cab1196328c64580cb0336017441085c712d101660228058818717e405dc431085e00b2048c31d228901662a18ea280af011473d80a31f3a001401ccbdd1d450016022805f06ee00e42418057115e39ec0518f9d0c420a0c76980c300b2015c45780451cf6028c7ce862106ee00e4241805f03ce0a0c1b58ed301ca0c547618e850176062c0488ea3058e13dc7ef82751c423ef42b3922b18d6318c64a8be9193205e40cb800481230ddc01c8483008a015c73d80a31f3a062c05d8059115e188402f828306d63b4c05280a11d863a141ba8727040a03dc04881a322c210c426984b281ef0ddc37740918e4e03940d1916101fe067c1748c6717d632bc0028cb880b3015c0228e7b01463e740488377008a015c73d80a31f3a0dac01c805f090622bc141862101ee02ec08d8ed301ca0a7474285290bf23ef42b380ff086246e402c82c7008a39ec9158ec30a0a3abc1b582e9025235d46bb83d11af904a61ba84d111d20dd42e58eaf06b224cc49a84891b3101661bb803900ae22bc0228e7b0146017c24182831f3a18841b58ed300b203dc2948fbd0bf203fc21883751d5e011473d80a31f3a1c9c7428d6b1d860ec40f38129044e343c6708c25189e35440a380c08253169487d84d1097e23a207bc8af008a39ec0518f9d0c42120c02f8ed3018703cc048c4db1d45016602b88af008a39ec17180a31f3a1884141811b05260b1a02bc3770072120c1b58375008a079c02f81450252015c1048fef1ce2085489d911f0bb20a7480a80b7047e2804347832f0672301c39880e5039a3a7c0af82c701ee066404880590b86172c60d8d4b191e35c4061835680b3066407281450496325c12981a500b219ec0618c1684a706641298d6a839b079c02f83770072120c02b8fef202a0dd488f82090bb22804603812903990c3632484ba839b042c68e4057825201bc1bb803909060dac1ba81e7008a017c02b8621034646e41978c070e620b3c08582c702d63834265878683473f7c7514057a3720dac09481e706ee017c6f292530426098411f80b70166399473182590a0a00e4241804509ee0ce4603868f0a5218640d18199039a170c02b8e9f0122092c6b28253992e01646c3424b80f201ec6ab4059834a01640668e6d183e0ebc6c841cd833236d465e8d5f1b8e37346c081a500b201e41aa80cd0cad06661e483cd078e36fa02bc0571a36344c6878cfb1a2231bc1e6807b06aa033402e8f6c80af07341e68057195e328c655807b06aa01747304057879a032c02c819900ae35d46dd8d531f3e157434240578332) (q (ReplayFast.packedGroup 6 0x129423140618352075202fc03b046a078c0448671043d00de1079104803f03bc09e401d81f204f2006c30b065100267dd8630800711ac1d04001803a067c3e080010a921f3a000c19f003a00042a187c0800300dc00f8627003a14d400180010012085c3e282e3047e0bec3ea4009801a067c0044037803e189c2c3801d001a000c000806500c60b5c2a987c50c4209a200fc5750f79007600e800d003e186411f8fa91081007e0018001056602bc03280630a5a02c461c862105ad00760cf87c0801b067c00187a9015a027c032806100be069c00e87551b861de44268383040a0fb43dc81db03962eec263871f0bc21ce44168de9001a20c200ec19f006e1f5410287b9033e000c058806500c6017c00f838307da10140e6801d0a5a0e8c2e8875f015a000c04f81db0f72067c3d481cb00ca017c1a78bc11a22344c67d83cf0d8507363d480030ef221340e5900f1e6900de2a28037109d067e12981cd1b861f5412981cd033e00de1028036833f067c3de8253039a370c0578505016216e412285370f9107360e687ce84a707343e7819f0aa21ef42bd87c8833f07340cf854f0f9d067e0e687cf033e02c43e48505000602bc0308dc30c623aec2dc86170faa3eb42c68cbc833f07340cf8253006e370c3ea4253815a000c04f81db0f721ea403280630efe072c12940378f72435c01b848d0f6507766db8d3d0a1636a20e6c0030ebe07346dc85ff0f9214ec314873f0dc21e643d4806100be09b48ea8f36839b17fc0e687370c5907360e6870303ba019402f83810a9a1ef20eec1cd00061d7c3de854d067a07743d8425399da34442858d1883bb0c8c0ee820580ca017c88441dd800602b404f806100be076c5dd843c839b160c3cc419f80ca017c2a69108800700041678002803b0194031819e8013212c2bd883e8007007400487b100c2017c001401d839a000405880af003e00740b081dd1eb63dcc22183a10be608942b78a5883bb00243d841cd80121ec405880af003e007408a8f5b114e3dcc11283a1088617cc2b78b4680230bac806400980121e746f1873f0dc207340088db90f52018c0308d311f8e322a0e6c00900221e7400087a900c2017c3c181cd0f7207740de830102d2040c14b82050fb63dea102c2530f660194030846118ee121c1028eff04eb20048ed41dd8f3a0774004425380ca01843ea87b3093a11820eec7a90f46401a0e6c7a900c6018425e81c903ba33b413d8c6e834f151c3e0401180221e7400481a7080a1eba0d3c7a900ca018402f83830a6a069c0b481bd0f463cb20d3c2950001002600487ce833f164c82940559efe401a008c0110f39006e1718eb08023000416a83ab086a0194030805f0022103c0ee81690206006c1c083230f9e1f6c21e401b8a9a16043de401180ca017c1c1854d0021002e32e866680130b540004003822a05a2000c06500be0b0400080090ee2000c005844906fa31b4201877d0afa1db2005c2c1001200043b8833d066e1ddc3b640038582000400487710f52019403087b90006108400682a718ee44d43c084870ece2eac3ad400380060b04004877f0f721dcc6f4873d0e3618043d4875b039201548bc4009833e002408a80010f52094c3f98fb11b0e0b9440340098002002441782f11f6e1fca004c115033d000616080030f520194030805f00021dfc004800b033e05bc08181bd0036107420d8839106a124c230401b860a019402f86db0e0610ec191837d081e21642bf87e88017000c00082c10efe07741a8400980c6018417182c30ffe0b9440b400185821ea403180610002002c00482e305863ebc3b340098f7202b4031806100be006c0d387731bd23cbc39b873f0d9e1c0c370875b0ed205f41818f7b030e2ef492d8ccf0012318a0d3c2a7093a121c3328780801700043dc8435033e040c0d3858900be01840b787a900ca002c0e6846104ea46920e6c7a9039a1fd413ac2e51011073624382e3037a3bb42498797040e1fba005c1bd05821ea4032806300c2017c7d88c911b0a34cc5e781cd0a6a033c1c18c1d0e8a002c6c441cd860a1b7439c86291d123cb40e691a5093a200a0d3c05f00c200043dc816f037a1ea40328063058609d47d5919305c63cbc41b88310e5a3a244198535221100061608001034e06f41a8806100c60b0c171919b1fd244d47d587730c3a3c7c3c041a7897a02b404f81a703b6341a0d3c001097a069c7d585fb00aa423a000c4bd06aa00040d381cd00aa0c72137c2e50609015616087a900ca018c030805f03ba31ac6818ceb177e015474a41a780ca0184230819f090e040c3f1400186aa09bc25e87a9058202b404f806500c6018402f875303b61d9c6358d0319d62efc3018de3053e423c39f83d3034e1b84000830686ab1ea416081bd03921d6c1a8c06100be05ba137c2c1015e02b4030805f1bd2106c39b87030872040c1a881bd02ce1d9c64b82f704dd0d466f487370e06199c191873d0e36019402f919f098d0c760e6908e85e31ea405780ad053a0bac17f8d8685830514056809f03aa018402f8d2884f70a7c803426f9b0e018c14f8d3480070d44001426989c614ca001ce030faa1e743d486370a92154405780ad05fe1f2405885b9013e09ec175806500c6017c6b18d8b1b0a2f3c699826904de000a159c0b1015e019403186131e1d) (ReplayFast.packedGroup 6 0x266a37cc70f13b648444c34561881e120c29a836107060dec61481a124e63004015918f085600c415d85608d1714a42f0c5f309ca149422145c3859e0a0c31082c5059206dc17e4525822e1be225bc53520b9043627385f309ca0434221449f9bfa12ea24ac2fd0599100680880d3071d0c962928460857b10046904289a2260c120d0c4830a6a102483785c71e81013e0278446830b127c25384b6829f16741af852c8243189c50081850342053c1c686230a7a120c29a888f06c20af43888a0b13c217f44788e57139210848968ef902420cb409b83f10ac1053e0c28623034214f429a89ed134a23c41b08289111e053c4e48ed90e3d053e0e481070bc245e4243814f0bfa282c2ba91f31409053e0838e570c5a278439e84290d22053c2344289830a0d8431185350262098e413902f18ee10a42948fe31e7d06163138a01034214f44eb8185134a098c44789911bd21cfc37087370e26188447881c3064a0c1450582e3015e192c34589e084c7068429e89a513ae0614390853d132214f447882cf0506120c29a85811372113c50582e704c6084414489e1091e3932144c40310a6442c26581d3092a02e2131ca0b0836188416282c90512046c097826313c1113e60a85af0d1903c607881828513107c31085c3091e17d414441858c4e280422781a10a7a27b40c289d68e43272408a8f730e3f16044dc4185834206140d0853d03921c7c505900d05ce264238fc5350de62e62227c1a10a7a23c2144c5fd0c42456c295834d0b0e113c73e8c3a8343189c50081a105120e3431184830a6a0d8415e89fb0bfa1c7c77c912d02420cb409b802d0aca09aa38fc1a105121c444ee888911d6395c4e24715893a195a15ec3611dda12748118461057a456a388c49320e50e3609884830a6a209c1b085f3205e456c24f849b042202e41c6806f21691be6087802c851327dc8ed828911d6274c4cf88890c021722144c289034216bc60a84830d1b1a9c1c6868c8933134c266849907190a264e9860111d6267c14488890b93070c2e48e94851327ec4cf88eb051227742478e4d1315170e247841f058a0b24171811b21d90a260d0899f13f6120c14489c5059e1be4108820f0b860af481982fd223206ec0b7847f00da02ea2e1c21109060a244e2841b025204bc1c6811b131611dc17390ed1b5a121c2e18f93090230646da46f9859e0a0c20d89fb0c4214d416282c905c6046c0978263a1da121c23b82fd08fe098c375c5f30a550a262118f5b1ed20a24196810c88a7188420c85f30bee456c166834d0236114a31ec4e3236d053e08d814e85170a2c8b4426b841e456a133c48d1ef61c0c31e41a183421bac4fb423da12a45020d0c1a113ce23ac4fd899f131607248e841a193ce14d437991dd151e16144238843164a25045cb8a8f039217fc8478e950c5a099c135823d0e6e1cf439f869b0e361b8479184c7060a068490d46f3997e1bbe6fa91fe8dd715cc4fa46e9a05a420c88142dd85de3914245817705b91b5620487168d8710843748f4884a7107412946bb892649c21cfc39f0ad1169e08e8cd28547081c366848702e63f620f2c2ef04fe17f46f68de3206e1cdc39a873f103e067436786c50dc20f5c7fc82a31d1e03240f243e18b4e3acc1f08f108d57328c5ea814b1a1d1aa610e8389083e05dc71b84728d4f128c45246a58e2211ca04fd235013e191a351c1770e291a868ef86488d1b231c05c468b890e107c8c446578cae191a344c0a31c011a1e30c85a50c9d1a160d581408cf3029405a81d48ceb128c32545af85e616ba338c6110cae41a2332c2e5039639043fb465d803a0b32049c0d3012500060008ebe82c700040b14031800200c2061c001018502ee00080ba8caf00044a540598002016231dc0011079013e000804e821b00040864633800249a2305c0011c8d171e0008be48b2f00043054589800248fa2b3c001182515960008fd28ac3000487a435b80020d6a2aec001226114be00090f2882b000420a45238002165a289c0011f0513c60009196871700041c543dd80020f72232c0012265118e0008f3288a300048c3444d80023cc221ec001182110ee00090cc8873000489f43f78002448a1fac00121ed0fc6000873087d700041fb43d580022a621e9c001210d0f460008c06879f000461e43cb80021caa1e3c0011e2d0ee60008e0c8763000448d43af800237e205cc00101710e360008df2805b00040164359800237820f1c0010c2212740f1435789d2430a1aac4891ca50d4624b8f38869f16541cc9239178e07dc2f6832984b648d218ec61d015d0c062ca8eb10c8e17bc2f6861d08fe09f48d440f98b2a125c05680f91d6217bc30e91a904fa4722178c2af23810b068aa85d6856707a48d442a78be217d414292351c4646a213dcfd104f6023a14fc40920de134c1c780d11d6e3f4413dc0191c2109a6271917284a71b042788fcc813f027c12d81f7040a1a4a04fcee3013e46a2122d1ab046a175211fc5ed246908d6000861d1d423b6c323421f804e417a10bd1f308ce47e2102c5ef2286039c77441e392961ab20edc5ab044907360248446834f02545fb804b2459067e1cc8f27090103e624b85f30bda11f42b080ac8163000475e40af8002125c402894b015b125c323409f89d246ca044c5a519b1019624b84cc80c7))) (q (q (ReplayFast.packedGroup 6 0x222c8f389a0825f04bc70e90de825f38744f340cd825e048475080cb07fe3cfc25c82b7059e104c0ec826b080a3f9493589e71366274c2c2848d019a2412229c02b0032080a097c2cf025e048425b82c284d704842098ffb08ee09ac7a18d1c87a714e42c089b484d7032c09080b3080a0ffc167847705863e5c10a826b004e00ac1d18c78856f0adc4fd43cda1222df21e5cfd907c6098a15bc539140509ae10a8e7109d615aa131c4231fad053e2ba896081d7028486840cb8c420484241853501960a0c0758115059e2f1400a8ff5021a110c22485131a9200dc0a782c51fd2167c77840eb8506032c3108121090614d40758263022e043c2b282fd079609ac15b83610842494c20789228797120c08b810f0aca0a0c29a859b079600dc29242b78a6a0a0c2418117021e159431082fd04d60f4c873426381d60a0c06581210906098c15b885d057b0bd4179824e856f188429a82bd05fa0ada15ec4830a6a17cc2238367067e3d6c2b2916d04d5098e075828301961884090853504c60bf415b859b0ba90ade7a4826b89623d2c75a859d0579098e06585f3088503ae14180cb0c420484241853501d6098c20983cd022e39ec135845f07020adc7c78e87088b0a54164426b8906045c08785650a6a0cb41b3826b0a490f3613180cb08920a0c31084830a6a0d9c19f83cd0bf2456c107835887a718841418483022e043c2b2843f0bf1098e0908cdb01d614d48a685dc81d71884065828304c6117c1e98121090614d42fc80eb06b2083c166801d1cde14d42ee43d38196120c1e6c4e70bc10bf621185f884c7120c09082630b3e093c14180cb0c420bf42fc8425079a1494107829523e90f36065812104c6120c2cf824f05fa336c22f8587079a083c22943cd81961884141812104c6120c2cf824f05fa17e41ac833f08910bf614186210be6139c272851d0a4a0b342228133067e0f4a15dc525088d098e24186210196098c10785350d160ade241862104c6083c1ae83670a4a1122131c4830a6a14ac29685f309ce13942928367088903ae19f838500861122065c1210906032c0758263056e06ec15d859b05e6093c28d42bb856e06ec24182fd0b3a0aea17ec2b7037614d417e84b7029d0bf68be84b8856f0b3c14186210906217403882c50372084415b859d096d0aee2cf82b7897212ec05c81d30931061616781851789098e09080cb01d6336c393853504c60b8c15d862d0e6e1c0c17e82b7096e161c6f789db139a3dec333810306462f141c6c00506fd0bf609080cb19b60aec28d859f0b850aee09080cb01d6098c207840508260aec31e84b685770b3c1418621090614d4164828b036e3a1c0ec852b0a5a15941b7811102e1098e16782830c42120c03882c5025e084412782b704c600140aa8bc4856f3e3c25b42638a6a0e0a127c3ff082602e20d2d1950e950616002816682bb0b140ae82cc82730e0c1ae8621059a1484096843281d7188429a836102620e3413140cb824214d43888139090e127c3108121053a120c29a818505fa147c2fa82bb05520adc64b885d097202840d781b519ba01dc07585271b2a443c1548d0701960adc6c382bb192e069414e835d1f1e0fc46ce83cd049e19ec69481470086312a293cd87192e069442e85350a4e14a42c385d11f96232c4d445279a0e325c1b7836717a234a43348d8c8a3f127c17e8185041e04e43108121090614d4293851f0e16166c7c784b11852030a293c49f05fa06141088139090e188409084830a6a101420987590172217491b81b50a4e158431ec593168d158631e85288a4f0d3429384190df10bf6141818505fa15841b08535041e120c61480588ac30bf40c281210a6a14742ea42fd830a084409c86210242120c29a8405082602e42538599168d061609c849f0242120c29a818505fa1a543ac859b0ac10bf614182fc8eb31a540dd82f301710bf6310885d24920b320c2c5350242120c1b0852d22b63fb42cd859f030a02e420982fd22ba481217ec361090614d409b8c290ac904e631081210a6a04e41ff859d06be053c28f8528827304e40908621090614d43ac828305fa083c28f870b0b263e3c1c1837b18523b0c061831520b249ca385c1210a3714d42ea42fd8242336c09c875b0b3e161c3ac851b08a60bf473781210a6a18848d785350e662d1a229c53505061c9c31085f90c5a1cd4385845313b6266c6f782e7130d146e29a851b070630a473d80d90bb91d6e29a81210eb2175228fc51f0a3a0e0c6148e170bb11d6631081210a6a1d646618df5235d1d660908755880a2d1a3a9c01508651cae7058bb7118104e6090853502721c461ff859d0ba911a6761837e82731c44090862106c211a4395851d041e084409c472b86c208442418535209617cc88e80b90ac3104c2ea44698bee0aec234413986c2120c29a8461027201642b080b88e230d8429a902322b515862098c28893f04842b087110b36167439587531f1e127a3a9c72b05060484388859f0b3a166c2b0862122ba0b340dc813d01f6148424f472b8242158438882830e551cc600c83ca8e57167c2ce840f090614d476684d10e563a941c58f8f2409127e2b0840f0a6a06841c1837b185249cc60083111cf60c4c050849e8e57103c766910e8e4f17f488a47219e6a37a44ed4711a2fa048237cc6f90e1e) (ReplayFast.packedGroup 6 0x125484a85351dca0ce42418439058606c409980cd186e3e6c80984b48a3b07fc28e460b812a032c305871084cf2dcc345853b140627a44e3826713a91a2e34589c88e4f025452c44ff812a04a42db84ff0af23a72388c2830906188c37c82cc8e170a0c241862305921be609b849e8d1727b4505870513ad16ee29a85ba8cd314ec4d0460b85c613fa2dbc5b7140916ee30584fa89ff13fc6f78e9b0b1616de29d89fc8b3b14ec50142758252032c241853504ea14840f38215016e167427b83d11f7a37ea2cec2750a6a0e122ccc36500521252290c095019614d47928bff14b10d7e29a850284eb09d41498129012a032c29a8bff027208542708801019509d604a812901960d7c19c8139042a13840f38095025209d21afc129012a032c29a835f09f6137c25b8521026e1d0a290c0cb09be120c1d744ff940614ec505446f973e15e454b435f97fe13fc27082150273028c05b84168253032c8c88621012a032c29a8669068204a409c8e7b06d6170c05180a51fbe3c942db4139819602542ce838d0252120c3348341065e0fc426d86210a6a0e0c1af81390a5608f471a862122ea476400e92048273188406584db0cd20d04241832f07e2083c06180950b3a0e34094853507063e3c81084671e7600b4810804108dd04a6065866909b6188429a81290b8613f2094c483019619a41a0832f07e202542ce8621025204e40d6c2cf05160eba0c2c9bd12cd04e629a86211f12136c295852106be0e342418f251efa47647b380c3027104a631080cb09b619a41a0832f0906083c016812d01e616ec2cc8129035a06121c6c4db0c42120c29a83611f12083c1c683d1046e2e8c80b438d871a13fa334c0cb09b614d427d45bb8196136c400459d8196025481084db0c42120c29a8d3f09f6464460785c306820cbc7ef8f8907e20f7c10782110b6e105c24a80c3046e028406f80eb249e44ac2cc80f30e5603fc6718d1718ae00cc5eb4599875e04b4167810b00e2495c0b343ff8cf2133a04ac0cb07fe14d404a905b0e76103c0ac82770b76137406c8e6f1e4a120c21c80cc87ff032c29a80950e76103c0ac827701b238cc241859717ba188482884db068207fc06190b521f6133a027c53522ca120c27d85f30bda013a11bc4dd1f79025606584830a6a025419e919d22ca17cc27082ba812b032c2cc86f90a6a08dc792848309ba07fc77283d10b2e075c04a80fb0bf20ad41dacae71a0d02560658535046e3c942cc86f90906137421c83b507fe0ed40658535046e3c94100859d012a166437c84dd090610e40eb85351e4a44dc18b910f0706028c7578e190bb2161c345893d0cd2343a345cdef0cd3075c5738e9d19e230141188cfa876b0ed406585990df2075c29a82371e4a120c26e843916e63b941f68375176e18b439e871b098f2b9c2638886876b032c29a82371e4a166437c81d709ba07fc11c848308720a5c16183b507fd033624185351bf60e0c05280cc87ff3c9489b9129062e443a1dac0cb0b3208dc26e85351e4a07fc11c82c30df2120c21c8ee507da0ffc1ba8d29226e388c34785871126221c8508882847339c478a4237819608dc100859d012a166437c81d722922b9c33d8cf1180a08e41da4495890614d434542378196166437c84950a6a140c1a081d70646167485f809504562d045a98b331fd621a46788c0519ce19ec11b83b5876a254a24ac0cb0b3219d485f81370a6a13f428192550bda120c2cb8495016a19a237cc4830a6a0b3c34a820103fe182c27d83d10a3b04b4085851c8d2b0b3c29a84fd2462182a345c3d108c613ea33dcb531e6a1cf480f8b40892b19ec05b8215092919ee29a8e988ceb120c29a8503217e0f42334c4830a6a140c27e8f250682118c74c813724a918f627082150cdd14760b5851d0d1205ac88c82c28c17120c29a84b7025a118a2ccc6210a6a032c2ce84830b2e136c5ee834120a207fc0618599065e0ebc30585c323222fdc237c1d709b6188473a80f301f603fc5db82e910ea2194438886710da11bc435460b8a6a032c26d85e117ba0cbc828862109060b3c1d7810b025a05ac88c80708bc318842cf82110a55170e1b580051f11167629a856186723b942028bff204208041e28527811e1bc4606451f920e1614497451d842a00143448166896f17d425b451b890614d4231851309f512e688f905c896f17b4144449f875e137c21c428985920a2416343d3881a0fec05c4289831244ea135c0a5016a0762122ce2701e504be30e82f50ce901065fb80410709048624185350b2a0912066c3170c15032e0658121019a161c0978289056e165413589f50342415a135c121019a032c2c3812f04d60a2620783d30bfa0a221e9c5fd0a7226344d090ff037a3d2a144c98b133e0b9c31f87510dc20a22097c0cb025e0adc1e980cd0242165422fc9f50af225721e9c0cd0242032c097826b856e165429c857513f904be09789e70bfa03342c3898b133e4834475412f8bfa03342c380cb0c4e14e486f898d1342483493a40cd824214d482d81210a6a1754065812109060fb406682bd056e09ac2418121019a0af406682e30196048420283ed056e17f41e989e71e3e274c3118131025e121c245927113b9033606583ed1d420adc066826b84d622244f38f350e7a1c6c26381cb133d09ae29c90df131a)) (q (ReplayFast.packedGroup 6 0x99e29a81a104ce103c2ee8ee120b5149e4cf85391341013e8ce833d0be6140c02784468a3f238c2bb88ee84cf068429a85990a3e099c5a980950a6a0ee434b870684cf099c2938bfe8a3f06841f6840516a60254856862d0cf61cd41dc8b411bd6072428f89111f32163c477470792f21bae2bc894c8b3302540d08535056e1d542cc45278096149a2d0c4291eea11f423b904908c1167e86f89e68a5b14b4824859e836f06ec0db84608b3f11f42f786ea8b331c1c2d1445185d63c7a0d0c1a12042120c2288b5303421c2c04a848308a2166483090210a6a16842c3859f0e2202e439d80dd1d9a126425d45a18342025484690510a6a1682385c0950b3241440ff90210a6a02cc73782130e761c2c2c38711812a37bc7e583b916821234552470f8e06199c599470b89b614b460785d88e0f18f434bcde30e7e1b846f69063220518f631e8a1b0aea287231ec5790b062b220d0c4830a6a3fd437e853503421cec0d0863d0a6a1c1c5a384050bb2161c6f745a3a4a241fc59141a18342168a31ec0950e1644ba2d1ce6f22960994383870b0eaa168c34b8f350e7e1b8418192510c791c2e04a86b4834306845a34707812a26a44f881c9132a40dc4bf4697890614d41b090b501b247dc73c859f0a59168e2d185790d2d1bf6844893e8d6f121c10346a9a1ba298c2bc8b5a8c3f187c8eb4697812a2532020cfe50081168e04a8978880341b42d19011081238cc13b907122f6100234ac6010c062aea027c10f009d16ee04385ba8a3b17b428e468b884e0eba334c4970cd101a60348afa8cd32b34325465792ae16144d6463d94862c8c58b8b0915b21d1c74686968c17290c591821d15b117265218b230d2e2b622ddc10717c1166682881ff211a014c24184db0c3e16642fc842d0a2516862eb8e630b4116de13f86a88b4317541b3852c8b3b08745f84599890614d40d1836307ed165e099861d025e105228ec5f3092e496405644b9a43e3bcc323437f866613ea0aec2f50d6d032e8108a58812b0a0c04a861d0196120c29a837f02ba13747928ee50bf207fc19783390a26162411c80fb059a0f86711835ba35a3b3c144c5a90741057606580950c3a0a0c1ad837f02ba0f842fc820103fe14d424a80fb05260a221f0c2010a6a137c27b83e10e8639ec06d80a50fc10f8616785ba82bb032c1bf815d0a6a14721bfc283012a187406584830a6a39d41bf91f91e4a3b941f080910b120ce41d044b781e604621bfc15d14b2408406542358d1a128432b415d86b6025430e80cb090614d42288133046a1684141859703fe080425c851b005206b42cc848308a2187411a85a121a604cc29a864b096e05740dc8d25049e0dfc7344597812a120c06582350b4204cc228835b0a6a165c2ccc2f5057a14842ee45978906032c29a8095046a13f422884e109721a5414185a102660d6c30e864b059a06e4692824f1cd214868fb8dfa82bb187427b85350906165c2fc82350b4204cc228864b096e03ec0dc813d1a92093c0ae8dfa896f3e74166437fa3ee0dfa11ac4830a6a175411a85d688df0cf4281435f819a14ec6ef435b8906032c1ad835f093e04dc29a8439052612da1c6c5ff019b0334237435b86be0d6c29042bf8c3a1a8415f864886b70d7c04a80cb090614d40bc8133049e177476a838d06b602540998535090605e412785dd095a02e406c838487732bf44a98577148d0e3629a8483026605e412785d50b2e187482a86750be604dc1668645237d0d7e04a861d0196120c29a84db06c23ef47c4820f07a210e4859435b89ee10e215fc2610599099e19c83c4846f177437883c482670bcc2d18ea082530c8c7f540cd8ae615fc54a4095819614d43f8838d019a0ee404a80cb0a6a04cc15f81291dca0c8c11b853b14063fac4ea423794163fac4eb412996e6099c6ef853b0b9223b2066c095071a033431183b90506032c2418535026616640ff8201092a04a4014842d046e04dc738911f000a0d6c2db835f0d760a245ed8e11052e311a2ccc095071a148606585351e4a14765ff8a5b0b6d0ee61c680cb0d2a08040ff8095019a0b3c14184bd090614d424a85bb021604b40b5828902da09e40e981d122ce0dd41b580050302132c16183b908f230dc1af8dd31b02350c37e8dc6871b032c26d86210506033404a84830a6a34fc0ff8201018612541c6851d139a26fc4e0848f083e1c3c7e5834d1cb9147604a80cb019a14d469f820103fe12541c686210506120c26d80c309f60c8c28e87070e7a1c8228ecfcd0cce273a1c6c237071913fe19c8403207a3b9470a837a871b188429a8361071a3f7c7c483fd21350d7e2db8e9b0b16167215fc9c70a76272213ac297000103362908293019904a606581ff0506120c30584dd00b10336065852103fe03340228095025209d473d80a3014a16e415f822523590afe094852101960334022800503fe1c2c13a8e7b01b60afc19c8726857f029429a859906f509d6065852103fe033402281290a3a1252066c0cb019a0cf41af820103fe120c00080cb019a0cf414c835e84cf19a44d241b18bda17d42f98bf501de04f405981b70c7903362908293019904ce445853b111d033606585210402025409481ff09fe125424184dd087209d484a851d019a0b8c15f82670206459c711920b2065033626e820103fe) (ReplayFast.packedGroup 6 0x18a439f86e10e6a37ac39b86cf0b062d1c37e8b99146a1024172925b0dd20c140bb8a9d037a45ec53e41978b4601544fa804f0b061bf45428a3501db072493040bd8e06094a031c4290c36018a02ac0bd0b3a015407683cd032e180c02786290e6a37ac2bc878f0e2a2d3c81690210cb1065e02a86030b3a013c314873f0dc21cdc36785790ae6166451b8197150d03b65cc80558c06167402786290e7e1b8439a8deb0e6e1b3c1e680bd08960b6c0a28557115209ec2bc826f00aa22b479680ed1516124c51740ed8c0618a439a86c50e6e072407640558896051430d895b0c0618a439e871b0e6a1b1439b805501db03b447b426f91fa29845148197839209ba076c6cf05ca496c81b81970d9e180c13f925b0ab60a94076841d0ced155e2ce83cd017a0b6c13d87a88927124c6ee4055839201548bc44938ab240b213dcf41081238ac83781d304f60e3a1afc54306bd0f3652c87b3017a0b6c3da87b909260f345a38603009e18a439f86e10e6a37ac39b8b330af215dc5a98a53205a440c20e85870b1e155c13286c1146614fc2eb4493892616823dcc49d0f72103c8c047b98c36127474047b3817a013c1e68de30e7a1cfc38d86e10aee15e45a088fb039245e45fc8e3b090e2d4c1718fa68f5f04547b940bd817a180c2ce804f0c521cdc38186cf0f5e15e42b98b6314e6242c7bd876d146d1ebe3d987af0f320b6a3d9c0bd0c06167402786290e6e1c0c36785750af21aa48448a6f14621db47bd47af817a167402787af0f52180c31487370ae615e43d987bd0f72072481b9213146d1ee62bc8a6d0f7228ba3dec57911ee23fc3dcc41b0ab51ece51488fd207229822adc6030ab5146e26d851a8f5f02f42ce8603009e18a439b85790aee2ccc5288a270836156e5f8855b0d8109f613e864c817b167416d81150f5e082422480bd06860a7c5cc40bd809e045422480bd0af215dc51340bd8c0618a439a86c504fe0b9481b82a5037a046c05e47b183fe080400047af85b61edc2ce87a98aea15e48448a83207228c23d1d021067240f420191cd062e1e86357837c8f3b0dcc265418fa2f23cf40c74799881e153439d81591cde45548a591f704ee38cc6fd8f930932197c87d4771862e0df2345c3431e8a1dc434584468f2f15e42bb88968efb0cdc3be47878a9a2ffa16dc2db12f20b6c44682db0f0e0b6c4d14787809e263c91988ee8c7b28d43958af485b70b6c3c382db0c7a15dc909896c8f0f25ec170c57f12990b6e170857305b51e060e28a408eef136c621460b823a255a170c2e110f90b6e02782db134a23c491989908b93154c6cd459d8af2254216dc62705ae0b6c027854d1b350cd619a83f685c321ec2ce887685b7180c02785750c521cdc367878105b61ddc170891d0b3a2412170d23313150b6e4928ad90c16172413f82db05c22ca4171817302ee2c448e484970f0717bc32547818aea1d7c2d1903713151db63b6925a8eff389c8234245848a04621e6c5790aee28f21dcc3b901560f32267c141163e06ac267477d880611041de8af309951de656f8a348eef227404d88aa8edb061c81b475f8ebe41147ff8b16868b17dc1a247158c361c52334c5f30ed9187e2f8866888df153423744e78a86187a01bc4e7006d1dce20483c486270c4c66240df81be3bba1bfc4df06fd1dc621290f08213091c084443b8be610ea3b6c31f24511da61418f4e8ecf22cc2ba875f208a3ffc58d475f924a21bc0e589368797098c1d180b51e860f2a334c5f70cd247223adc05106951d665538583116d1d5619f8440868b0a14292834507ed00ce6728c591a3200cc5ec474184da3a3a395c26d0606440c57b472785de1fda390c4971f0a45ea19fc33f065a14941ac84428e23110422484250a491c3e4b1853b12bd1c2e3fd8b66869b0d348d0451b8c32030a1afc61f216e42c2065c425075d013e28d804f01960d7a1dcc49d079a0ee41ff4707827e471433ac4270885195e01483a28b3f1ce46f14599922e251448589290136247a109d0c512a9062613081890425146e0278b9889a3255479b8998895f0c8c00543b987fa0ee41e6440196d210da1e6ceed1e561ab21dcc41106c23bb424e86ad1d0e11821dac6010c062af2176c3370789099e81d83cc834312bc3a0406b85da01aa06ecbe715b5013e06e8535009e100206ec26701ba134429a90b9081e06842cf8dfa81bb037404a8627046f0b5c095c1d70769037629a8267080208dc0d080950256028c050841300de39a406e82f704ca146c34a862d0e7e1b841dc8b4120ee147a28dc5350c36192c1c1845b0a3605a2095c1a10a6a099c2008237012a166434a862d0e7e1b8409582e307722d0471e851e8257120c200809504ce166438381a10d2a18b439b8535046e19d42eb844d02560c8c38786568ceb14d41338401046e120c7378277089a056432683ed090e38745a0451b8222042c33a81ff092904ae29a84fb0a0617cc2f684e10402146c325812b021648622ccc4830a6a166476b85dd0bae3a1c7548e088b3347b4226923a846f10145ff8339046d13462078483093a12b43568eed1d9a0e2c268440184ce16642008b468b3f120c29a85dd02b239bc8fb44018a6a10022ccc1a10b3e02542cc85270dfa40e431e46958bfe1a52383c5f5050a0a1c33dc3d11ea916664c585391319))))) (q (q (q (ReplayFast.packedGroup 6 0xa242b7427f885a1dfa04dcab516b22d5c5b08b5f15c6026c87c827f0da617aa04dcab516ca29a404d8ae28b7728843f78a88810f070c0438c048713195c78441278b76070c34c812716b229a459a8ae321f20e240bb80870d491e6634c857512851a660838be10d32021c3cc45bb949624ac57f85bb1609212e2f791c8836b3bac0da48479bee39ac3244843925622d456e8b13160a446c58e484195f223745978ad316f219945c9483f844a388c05980b70b5620fa2b1c2251c46158c05980b7107f0c343274699949628e44508a21121a1a645404019803217b441786b9244e15ac41e864c8d73006400b85ab0b5208941d0856e88af10b422b81b58d72192a0d9c181036606d4325427d84fa11fa41ece2304b60bdc0158c60907316142bf8b5487370e6c2d48568906f3b7432340c58be645bc231403599f62f340628034866b0cd4855483581d23102419c8330afa161444f4833917215fc44b4831862a3f12417c643236615a2395c3a118ba1caa416c31d053d20862078efa903f13b480d466fa42a19ba3f1ca5f0fc50e7e2cc808101620e7c016443d8b2a10f41a885db0bda45448d443fb8b2a10241fd881d235217b491a91fb0c8d207670c8e2301661c2e2598eb0887b0d4437a843c89333dec38541d18172074424c48018506042c400829a900f04bc24e925e900304b4145800502d9076e058802d1c8615a40ed856e8fe7072c3f943318662390c16547d582ea1f5213dc27b0afe201a3fac7a90af6160c0bb8a7e815b499c0978497015a0bcc78e8f068ee31dc41de461f8c3e0194057829b033f17bc78591c8817b0154375819f0fe2200c3fa862d0e6e1cfc36786e1017a200440bcbf105ca496c1818233100f38bc53d40bd8af6160c5338a7f017a287a401c8070af6160c51b47ff903a1fd431687370e7e1fc436787ff0dc2200c40b8800903b1fc43ff880690131a5431687370e7e1b3c38986e110121fc43ff8803100e205c48a8ac11d262ae240bc2e51bba40dc18181c904662412404c6cf00aa1fc43ff88071002086e92d821b1bb9201e518857f15d9200e5c7857f1505200650d857f1595027e2ca861b0226027a1a8c595013d067e24b8351033e1e0a3ffc57b0b061ed451b9037143d1fd62ff8603158e17fc301857b159d1ed63d481c90f691fce0e189028fe31fc42bf858316491fc6524857b14851fbe51c88a10cca29d23f4c5810b06295210dc21b02e60f0a3f1cb4d0b0a2a4a3f0c40f0e511f6e2c0858314791f5605882fc8f9f160452a460b89ba07e430547c9a27243fc36d85870d9e3c4c8d647c5890e161c11347c18b0615ec55047bd89c615ac6fa852a82932f8c0a48bae8f73235c5af8b8315de250c8c68b268d831b0454f857b1521144e289829a8f6b160c2bd8a86835706ac5d247b38822134a394d10b03aa134a35dc1170ea91a2e34586bb0e510d268928fe6866b0d2419a47a98af6160c48545298636384c86944e58a12141c69b432189ca0c8429447798f521de45ce4715984e36bc1d98da28b6713a42d9871483a72afc55582ef154a2b5a0b7c1d302dd1de62bd858116a910f62f6877884bb15bc12e8568833748b421e819a8f5315f42bd8b4a8eab0d643aa479995c22acc59f869915fd1de689385688aef236c2bb88ba8e5716a432646bb8afe15ec44e8a3114c629ec541911b12091a2e34586ba8e53227c4858a3714ce2a1c88d8a7e8e3f3a445c241279536251c5cd8b7516ca049c5a84715872e15ba233c6f508ce0dea0a5cbd31a16052c64d46eb8dd615fc2be857b14ad1bae38f8a8f0b0a2d22360c57f0b062e7235dc57f0b062352345c57f0b0625045c78aed16ba446c5c04229a2ca0eba01acd271aee35d401a82288cef2edc33b41b189b606c2080c2f1020119de174887289272244249897c8cb31384280458f985635fc6978cbb0476163a31ec25921d646b2311c0a91f390c862f783208c1748b421e8ece8b4313ac101459d9fb6166212ec25d044916662b5856d010602c22c7c94d0c1621da2adc051096d1566312855c8aaf00a400c81188817013c6cd427583fe080413a43cd879a102a249c11d13b1123e8e08b1f0c95102e5b78b95091e2dfa1e6d0d516f62dfa1c7c62302621aea16dc40f1e96442c78142a59e821024152910b0e5102b630e80ac854b10241c7906e84f725040bb8b80832f1874325405580aa065c4bc426f892e402a129c681011e102c26941978dd60156129819700aa180c16d804f04de18a439b873f0d9e1b84152827b079a124c395863d175237741198e8e8927065c12982a505b21e8a1e6c3cd0c06013c314873f0dc21cdc38186cf1212299451a82e524b60c140b98177030e2e1c7bd8bb914e109ee16d819704f60a9652c8055054a16144db42a5832e094c16d805504de180c02786290e7e1b8439a8deb0f321ee454e840f0dd109be249826e84f7094c13d879884a70154301804f054a18a439b873f0d9e1b842ab8ae904a62a122abc8ef039240dc4c743cd8fb20f32152c2a5092701540cb8a470afe484c59643cd822a1a2a152c0550c06013c13786290e6e1cfc36786e10ef22d041728ddd060a0c0c0e48233121109be02a8afd148d065e02a8603009e168c31487370e7e1b3c3708197151a2bac129c2e51bba08cc181419780aa065c2d18603009e) (q (ReplayFast.packedGroup 6 0x485c1d285ab02b5049e2a98453024e125c7ad83ad03061a9c265904d1e0d060e28e83cb073a201422981d10e8616ac022815a824f4194500855304f2049c02a914917e62592093c55308a61cac1d684530e86119c02285a10795026e04d87a30306049c02a85eb0ef1060e4028778824f1e443bc409b88d200640b4829b241e30dc04d84970b120e7413e85ab03a1026e3d18169053630dc1c3920f09ba00647a6820103fe419409388d100520e6c72186a70172060c0a184950bf616ac0b591ad037a0f3c3268487013614844d3409b8c521cdc39f87130dc2026c7d28e7711cd05a613d8169102e0e241a787988713205c0b4801904f60e2400d409381263f942ed401b8f3249b434a88330c5a1cf439f871b0dc220e400d89970b02267a00dd1790392121c00d8304907323ac2c188de90671fa44f3481d8b2a3b8c2b485ed0651205e13d881702d119ee231867a902f192c404c34f0feb0154368ca070af22592325c64b12ca16144dd464b80aa18f62ca84dd235a12d42a6908a896b386485f822482d3006413d838902d21b0440486ea82d311a413d816908630ce406a416982d20ff62688a0882d305a40d3c8f10afe237a0b4c01904f60e2434a81a70c5a1cf438d83fd090e05a471a43fd87fa265c4d28ff313390ff68bc89ed0afa26c20b4c169052648b20b4c63d09f20cbc1bb834107fa17bc2188f850c96182c1748ec502d10ff613c847d04fa24641f0cc09096a258a1c4c389081e125c2654389892e0e2480585531eb6125c05780650d4e17bc0b28f0723920c5c7848c0107010e2624b83e10f46125c05780650d4e132c2f78f0707fa0e248e443e185263c943ce922c84f709ec1f086d10ee61dfc3ccc05521c91dfe2ca84050bb6452c73784b31d62095477e470b8b2a46ac2ea914b1cde038476b870a8ee716dc2ca83510bda46a42b4883d1d620f8c8d984b3005602cc11246d184f6006411f829f003209ec200c5b7047f1e442ca84010812176c8a588530d1a3b7c11f8250880316541a885ed081e30bc2ed88d104ed0f8613d9213080209ec1f085b780aa25944f18a0711e627644be89930b6e26ea1f0c3e11d2d10063d184008a43278c4e588f312fa1b444c9440184f61dcc20085eb081e15342ee8159217239bc29047798a9a18ca3b9c0550b2a13742008409185e176c7198f408803165479d91ad09ba20f47588c5d1f9d09ee20086c10d2a1004500827b0fe21db631487370e7e200c36786e10eda160c3fa925b143d1db640b8aca84f71fc431487370d9e200c2bd827b0afe496c50d472b888617cc102856f0ad202042d585a90d19190e02a84dd07960e1c37a86950c521cdc389864313ae27846ed89ec8deb14d472746438d2a18a439b87130afe190c378c95b12b2255c749894e89a315fc4b243558c521cdc36787130de213442c28355150e29240e4890a8de315fc2be8a3d1422289c5288a4f11f61db45ef440185260064234922d1e4a0c8c29a83771e9a0ce40d384010b31167641e872a88031a5431487370e7e1c0c3708401037a05a423b82e9099e23c2200c4cf0802026a0adc0150b3904ae784884a80330b5c0ad80190efe04aa351c399186d09f613e91ac82b701fc009807d013a029c0ad81d51cf60b5c5da88290eb9190e48188ff1bb624022ccc83914ba15f454f457793c627644be88f30d46264a1aac4d10b0a29cc53f8355150d13465a18b3d1bb62cea267c57f096b15f44a94019803208da07fc59507c2005422980ff080a0fee2ed86f11f220f14029859887c316540ff84dd235a0fec1cd881c85673b0c931412786b646cc7128f210c9903fe1a8843d0bda0aca07bd13d08a5006616b829b003200ac014845309be03dc33d846881ef006416b829b08a600a409f84df0b660e6c61b8ea7062e3b947aa80f706f2144a07bc2d722ee20ca04dc4d11391006616b829b00320f8423480f7054a015404d857720ca049c3cc894681ef015416b829b075e484c2a6840f20ca1cec267815901ee3abc71980ff176a20a4439446980aa3f521f0c01900aa0b5c14d83e11e9a005409f877d1e9615dc742917681ef17742678e6f01ed0f8602a8f4d0efa1de200cc2d70536006426e84eb04060114029804b073e1dcc21e439f8aa61d0a00cc39f05ae0a6c23483e104060054029804b086617e48e6801887c30b5c14d839f08d20f821fdc43d07f646a46178e1887c330dc18b83e1096a144e1be835386a61ca225ac4030de90f8619c83e10e5511a600b802703d207fc2198289235215bc2b585f90aa60c5c32184b5239a100c23444b5896a132a1cfc2d705360e7c2f985ed09ba13ac22380150a250e7e16b829b073e3d34101884d80a611221cfc2d70536005c01381e910320a2218cc5a5073d0ae627185a50572409c18c8432839f108c0e781752126149234ec75f11622c444928ad90d3a2c0a422c3f5078120de42285752001057630e815c903f155c922881e8137026c58243ff906214021d4c3a91c220ffa40ccf73066e094c8e643f78bea0fdc1a385008b7716ec5254329908e0ca434c47ef8f2213ac0ed477f815e125c03285ef24be06a423f46a5a22237ea0e8c8d103a11a662ca883724690f2e2b785690b563862131c3cb1c86098a32bc61d058e31d432545eb90aa1e5440c87eb10562ecc41d42898b32) (ReplayFast.packedGroup 6 0x4bc18e81e9050618742fc8f4724be1bac09983510492389c09e824b23a6194a153c403077a47341d483c722f50a9621e86ea8537255446f895710ee198c4b24291814242a2147c0191e8e0ab47504285a2c2447a0f4c019050618742fc8e7509c2039400c82830c3a17e426f8e7503d213d427b820104d31d0c73d80a501b609a20f4c1e9003213bc057829d007b075c5738c3f19ce33b401e8cf083d30064141861d03d217e213ed11f04df44ec3244269a1a60dea0f4c019025e497c0f481330a9a1cec124d1551e060ec426941fd86f2134a0f4c1e9003100f6124803d03f907a626f831d09ba04bc92f8e11207a2962080c64903660402057c0af0257006430e8846815f37d400c861d050609742f980af03d2386471180b30cb902be00c825d0c3a04ac13480af03ae09bc044827b9402154c5738d188113022423a91f884df04cc1a783010b2a039c0fb42698032097430e883f004e00ac219844904d209bc385859520da0d42137c01904ba187441f802b004e08fc21942698032187413785a506d209a2137c0190c3a154c7b983508257006412e826f0c7a04aa137c5f300321874141883f004e3d341ff425d8c3a1a4c0fa85ab1d41096e22a837c84ab223c1f7887e846f1734071844c8447165412785da83a3042c088802c83070c5c0c141bb80de02e20c1d21f0ad904160f58f0481ff16ac2d480b881db18642d280890c92060c8fd400f820a003a00cc01912761fd407680190c361a6491e859501fe09540d0c4050bb503fe30d835081db006407681bb03a2006407f8ad315f2252459782d9044503fe00c80ed01fe136c30d80550b4a1bbc8d681a10a6503fe076801901fe06ee0dd8055106d088e5c980bd02e605dc5fd8b8881ff074400c80ed01fe015450440ff89b6186c2d286ef1e7603fc29941d189a203b400c80550377138c2d286ef240506860dd825b03420bda0ddc3630b4a15c4271861b0d0e1154823855d04020fda07fc3630b4a46d2076c0ed00aa2824076805509a103b60768a0909a203b607f80ed134a26444f6897b11e207241728f2d0376049a076c0ff0afe03b20ddc6f51401066e21084dd241e0cd4823922d05223d22076c70f12a2237c4a6894f01da256a07fc2d90033006430c80ff0652330c3fa41698a8e41f207fc7f501fe00640b4861909c6169437786f30a66150c1ae819b178e49b20cdc4e30c3247f441f822303ea009c219416980aa1694379853500aa138c0b48bc7024d05a60939021021a1fc41da876c821b15fc2bd895c81ff05a40cd801910ba336c0dd82f7016e0434259820905ae2c7c07f410d8032066c66d885d1f162f0c2cd861903a2043410ec5470a5507460cd801919b621740dd82f701461f820cfc27912ca281c4c988f3031a278c10e817719a1066e00c91910d8205a60b4805483070f8c8fc41698032169430c84e30dde14cc379816906d2112408a823682d3015404484a30b4a432417b825b2401056e20e9106817b072436640198032056c3cc401982b60064153826f00320a140b485f504ba16cc041834502b60a9c05e416982b62d1c0ad8019054e1baa0adc019051e00643fa8287050a17d42f885f7245a0d040cd40b1809e1bf431487370e061c4c0b485830de1006e02786290e6e1c0c5c387fb16c5006600c81831012056c0588019030649b402a834f0035060e0ad86c102b602c43ff415b8032056c31e921303a1057e0ff867a82b70ff402a812b8862049a07fc1d715ce124c6354019816200640ad8772803302c4137801902be042c07f8469241e16cc1d7829a81ff166400c815f0216044407f80b100aa1a5426e818300aa48b4191812a830707fc1e58495070e0d520afc0b102be16ec2bf884082bf006407f92450aae057c05880550c860a6a0afc5b706b6089405b85ab07423cea07fc18301fe154c5008d9a81ff006407f82991e8903fe00c833d04fa16da058c019016201940cf80ae81630064152810b022209ec2078f4b0996057c25080ff10160a7c34680b1185d03fe07f85b684f7006413d85530dd6214c201815f0d4a132a152c019053209ec1e280bd079e0a94207859505b6176a1e7c27b078a006492280bd0aae10f42db40bd817a1b021e2c019022e206400c83c50b6e0d443c88595103a17bc2f686bb0ad61104015859c878b00648e2827b0aa628048f882790b1d0e96605879a84f71e8c00c818304f616dc1cdc80500ca187c7858589239109ee0c1801904f60a6430f438980920f1214dc339245909f614c922c84f7006414c84dd245a3c9418985f9065e0dcc41784ca83070a5400c416782ce22420b4c4991389059e2bb89ee82b71dfc3fa414382be1ecc73d40ff8f22165440e80b10ad60c5c41e8eb1081e31741be409ba45a0ce40934019803205a414d809b030609bc3fa80150b2a03fc180815b095601140a181670d121d1471985da84df1ffc360423f9ee61baa0c1c1832426192c0c141d180aa428a0c1c09b02d20a6c09383fd00aa1a8c321412b899e272400589d6824f133c07cc9630b0a26e204dc1690536006404d8015024e03e420481830e4204ac8bd4183847e0a7a07cc01902d20a6c04d812708a600540c1849701f2413c7948dfc830700640b4829b01361004093c12704de049c00a840310a6234435384cb1d723f440a184a10ace))) (q (q (ReplayFast.packedGroup 6 0x9e402584dd0aa6280407e40a7814e1baa057c83f0455029e014804b023201442ab810080ff02cc00f404b814e01fc02580af084603b45cc40af814e01fc00c861d050617e42718b98814f01fc01480a70d961baa053c553022e006430e8283084a10fc134407f8032012c0eb8029021e187414180cb00fe1cc473a84db084610fc057814b052e0ebc11e80a7000a04f4694876f0eca1dec3ae877517661daa0a5c029021e006414180cb00fe39d421f8530819747bc7a287d9019501fe0148117021e006430e828300fe1f54131407f8052043c00c861d050601fc2fc842502960a5c1d786230479052e01480190506187403f85f90626140203fc019009600a408b810f0c3a0a0c27084df08c614a4709809d1cf6105c19e837c809700a408b881900fe0064141802900961cc42d781170286043c097813d063a09e430e91f102d217cc0d98217108e0a5414c8ba70a4a027424181d5029506ce00c831d00520a0c30e812f021e04f402585af0e6201fc0b483130be6045c0a1925f04f206cc4238295053208f45d385190a4a144c2648d290ede1d943ae8775090a1daa0d9c019063a0a0c0148731025e497c25083a123f105a68f88117028609e408784411d920f540fa809d090607543948373052a052e605814b0ec901fe00c82830052012c398831d022e043c73a8313015e01fc129903e809700a408b8143003204bc92f84a1021e04f418e861d0506434c0b4855300960c4c1c0404b809600620b4c07f02d247ba03fc0290032043c18e807f06261094080ca59015f483c1d7922c80ff006430e82830bf2137452c404b8c3a0a0c14a8bf4805301fc01481b300fe00a400c81330096040405781e921721ccc737915523ed07a600c804b005201fc08080af0c3a0a0c85c840521a60e0a080c1330be618741418344815f01fc01484050a6a012c2f980af23520064416810103ae10647a381e905e22edc3b8832302ff05fc36841e98c3a00740dc82af032d05fe31787370e0610dc44c8579117900a6057804b005217cc8fe8b990052408403f402982fe075c13d807f009617cc804802917621622014c04b0be601fc804820102fe040400c861d03d20814014821d011e028c05282910f59087619c903e840b00942f99009040207fc00c861d050610cc41885291c86081400e82bf05e60fac3d083be840b187405982f50d4107a602585f300fe40240ff80190c3a0a0c11c820482ff01fc02585f3015e006418e812f24be12840bf91fd0b5e2bcc08081e9004b0084012843283d30fd442283c709a505fe00c831d00fe012c080816906c60d6c03f4169803218742f9812f003a0a6c80441019ee601fe057804b020247fc2f980190c3a01fc1d48cdb10ba166c0bf82f5003a05a40eb81e9051e00148328bb705d221bc2ba887083d3166c10e41698032217417a859b19b604cc124816880ff04043d3833b0032075c080804b0be6187440d9065040207a42c4807f013a029c73d801d05d22edc3ae433b8202197c19d43a9815e0404118d1ff14b10406080804b0be602bc1d491a9168d03066bf8c591aba339468c8c2b05d2030411887f311f10ea6375810180960ea41d68101009617cc82a410180960ea408083ad8eae1622080c01904f2012c2f982830c3a0ea417e8101015e0d721d4c04b0be6006430e828303d204cc82a83459f3a0816149823c83d302bc153804a8203012c2f980190c3a0a0c18e83450df6434c10281e90202103c28941e9868a006430e804b0be604bc00e905503fe07a41a2804b0be60a4c82a437b8a9a1cea102c37b003202bc0258205168d0dee02585f3233a0d121b1c4530ea50d1619d86ea840b0c742f982050add0cee00c804b063a02bc153ca59040a3b3a152c5a523590a6e0ff829303d317cc141823d125a0852080cc01106103f6605829a812715ac35c8288809700640f4804b0506424c049820300a60a4c15240938096024c22180af01fa04040d9c59b20d5040613c835c81fb0064141804b0c3a17e42718093088602bc18e829f036603f413c819f009e0d1207ec019063a0a0c30e85f90096138c0498c150b5e04bc7a38f810a1e040420182a70e520cec04e83d48097024c0f48019050618742fc80fd03d6114c10184ed008a012c02991cd069e0e7a07ec09303d202bc00c844306aa04cc07e82f11dea1ccc1aa42f19d860ddc93140fd80320a0c30e85f903d2024c221835b015e0d541a78e270266075c1ae8e6f04ee03f409e80d305e10d760eb8ae70536339c678822f19f50d3e1a7877e86b70064057831d025e497c1aa8133053e202c124822286ab154c5008279068b34bc6ae8d7f045e0a6a19ac0190c3a07c488f828e85e32edc174885e854b0a0c8498203008a00547ca82a502ae195a152c2830c3a17e414982c9119e14441c0409380320a0c049861d0bf207a415242d7852212cc13b80ab07b90a962718b46812707a400c861d012607ac22180190c3a0a0c229801504060eb4022839f02663e741499140812707a45a3801903d20b5c7a382e50266075c141861d0bf202bc27584e9054a45bc91a81210b2a3b8c254830105c60bd4178809308f2088c174826523ee2edc43983299f92218a172c1d704f50b5e0f48019050618742fc831d08860b5c0f582db88a6080c1d684ed008a10f41cf42d78032) (ReplayFast.packedGroup 6 0x8c30e82348053006c00c8bc51e9a080c0f6861d059e0a0c07b82c505e638641458f730511006e00d80e1003200a400d802d0086014430e828309b61ddc25b855b04021402021c043003600b4028cdf5009747fc5cc4043803200b400d8029050639d46fa82a500861e3c21d4043851e145c69f402d8052006c0258029003600b40218b988097166c86d404389c61694901404198121e6a019c483008100b600d84e70051006e01480190c3a006c016803303ce3e7472f911f015202cc0998eed1e3212940c0868b0506127c21c81371bfe473a019c019005a006c73880290c3a0a0c019804302f204cc2568d05042a02740f9924503e2332c8d4828f1e8e106481882b1055a3bb40cb845900960f4c82c83bd0d5e0c8c067853503ae2edc0bf4043806600b400d80290086491489d911f1dda3c64252868a808700cc00c802d003600a419a8f4708520ab4776868a8067006400d8033026600d685f821480670064016801b00521874019924504f900ce73880190c3a0cd41478f470be610a4215842d04c20ab480480930d4100b600d8029003218741418ccd084207cc142826e803700b414c802d006a49142ab80330032006c014861d0506020412284ed0026010c0288049226a034c04f81d7017e0af41c240bf82f2187408082bd04b6191a04fc0291042006a040c035005a006c00c80290c3a0a0c14a82c9026e0464028807f8a9a140a01ec797111900d601a80190066006c014893b095a0a0c666902b026600b401e82771d16018e8578b46807b00a476c80190c3a0a0c14a82c5005235340eb8421199a12b40bc91f1088200f418a802309d900f609980b9057a17741bb80e2806b11bc00d4033803200a400d813302f200b430e828306ae1e4491a81210b2a044c17186ad0c8e121c01980cb0446099401e8fc90d3a160c01a4033850633342758524803700b414c803300520ee449d82e50066018c01680f1248a08ac081801a80c71efc0144033803200a47a88019005200b41418357006601fc500855304f2043c08b863b0102010603e83a48037067c1c6801a806700a400c861d0336032a016c01900521874141802d0066018c22980bf013e041406982e321ca013c02040d38c3a335422b82cc813f0064014801502f204cc04f87910b2a0f4c1fd40bf8032201c0144063805200640bc8f51030200cc076809d03aa483c03e82e900bf1e4c2bc878a8083168c3b38e3a807b1ee44218583007a2a0201ac89511f2386c5204033805200b42568019026605e4225861d050624ec0198807009601040958e5b006a14d4241873307a602e40699058806b0eac0eb85bd00be0bc42029059077a3a2c1b48ae7006a33c46738d151a2208bc12083c904e5017e0eb87671a31010601680191e8e00a449d880703ae05e40c084ad026618743c892350242088c05c82e3055e09948fb80d30cee075c020404b8052027c5a34033805a1e1c0194041976e0ba41944033803200a4016893b050642fc01985350906140c27e804b07a100ce0148019127600b440381d702f206047a38041055e41542a68c770a060dac0194041805a006409984b50052201c0eb8179127606042a680411a5e30ac6728d5d1a3236cc17480bf00bd00f651c8a6901ca2282016c019005a00a401e8f5100fd00f601e8019005203bc03187e70df103be00c8029007a03b49078019007a00a43c780ed8506127c0258438807b00640168029127600f403fc8070d1500f60148019053a13bc03f803d201101fe277801900520a7403f803d89ba0ee4095803c80ff00a400c8f470c3a0a0c89a850109fa115c1b48461059a191407382f303ee46b452c404b8c3a473c09b818105ea0b32016cf49005300a414c8019009604cc014802d248a01fc10a80e18a8e166c1608ff480ff00a400c804b0c3a0a0c03f885d05ea03b203fc0ef005200b400c804b0c3a01fc2028787069e0914028838880ff0064141861d005200b4922807f01de012c07a80e1246a46a417a85f3052a007c5fa40e18052155c3ad8019026618741418245103e010c254835d21a609dc070837c81eb00a400c861d050603d40d8823c81eb0a5401440e5a31a2432016c019009604cc014861d0506043c08b80e5052a0cc47ca86571bea0bd40ab802d01ea336c0e782d681eb0064141861d022e0cc414a813317ea08541a78423087e008c81f83d30d5e1dc2016c01905061874198880b005a07cc17e91a9053d03960148117021e0064025861d05060394131812f19b6217439882f501ea083c2928e13013a1f84259412f80520064141861d0096039409980f5042a07c421f8659168d04062e7823681eb0064141861d0052043c14a914081cb045c08787d506a1012e01482990095029e1f58382809700a400c80e50506187402580a7020203d45cc41018aae138c61a901a81df0064077802881cb03940538df5046103f6021814281eb136c2ad850081cb006405380290096491430e8283046201fe1128e2300fd029e0148299003200a4025924501ca006413c802900964914053822b01de0d72053c0a7003200a402592450aae18741418c35107e382c2fc84dd06a903be30e8283025e03b600f844480ff01fc16640cb89ba156c91640a7803200a4025924501ca296400c861d0052029c07a828301de0b3434980f323e2)) (q (ReplayFast.packedGroup 6 0x10cc2fc81eb020a1dfc16d4035803600940148033005a006430e8283059e04cc70c815d022a110c2f991a905ae11243238ef700a640c41018023017201bc0b88eb900c500b600c81330b2e004c016403380320094099828300360b3c0ae861d178a01c4164815302aa3d2c16b86471dee434c01983810b9a0df2019c0190c3a0a0c012801b059e05740998029178a01c416481531e960b5c77b86470b2a04540818323062a1d6c2029059010a43942d186a90dfa02c40ad81930c0217fc0e48b6c805300cc00c8283004a00a430e801b059e04cc7ce828b02ba0a640be8e19040215340af9155013d00ce00c8283004a187400d82cf0266057420a915506f500a60128019003604cc01a8019178a042c08a9231059e187414180330c7a468c014846303f2030a019c0190c3a0a0c1ff846309c2158c014c07d22aa0102012c0190052006c0128e511bea47fc5cc8019050600a400d80251ca204c401982cf1cea206c002843b2486047a019c6ad093a0c92012c0250032006c167861d0066012c00280511d460444029816d0702055c7c7864880a300940258df5003200a410780510506080428d82a50f1d012e025802900660242025c0190506006c167815d0c3a0a2c0be802900660b1401280511cea136c2c4852b01061914240403381120094014801900360b3c01980050a2e024a019c01900360b3c14180810c3a00a402882c50066012a028c0250532009402f80050052006400d828301524584056836300be00a400c82830036009430e82cf015602b44008050815b3d344268ea28157009402f8005003200a400d8517053202a616780939d42055c0b6405f80be022614c802480bf0064141802900360b3c30e828b0112009402f8051012332fc5cc405189b6014427d4089804a022401180131e9a080a044c01900360b3c012802900be32fc30e828b04522e6202fc02900320a0c00d82cf20ea1874162828b00be0ae45cc80818a8600a202fc0250052017c01180130a86080a02fc0190036009407b861d035a08fa012c019003600a49188bc50216206c012827900be083c18c8b9880bf006400d82cf178a042c918861d05060b14019805f00cf01f4020405f8506159429781f9017500ce735808904b9009600c828300360b3c0149231178a0454085815d0c3a017c10782110066019c012856503a220c4048831b064216b404040258156009425982850c8d019e02f8df50052206c28891fd173100ce00c801b00be37d40148bc5022a09e40338033003600a400c805f182a084434640678032187414185110bf20094227405f80320a0c00d82cf00522f1408a810b10361874162907505722e6202ec6af0d02047a014c01900360b3c01491591ca21874141813117ea1da40f992410b9210a40f98e7120120a9a014c0190052017c72f81e700b9017e02f855300520064141801b059e057430e8bc51e8601c404983950722019c8698d05013a029a049c05f0dd502060dd838080e32f1408a861d00e2055c324911f043e07c2038c2cf050601c45fa821f2275017e01480190506006c167815d0c3a017c72f81ff1f3a0804038911f015202dc096864f075e118c186842f0bf1017e00c801b00522f14918810b008640248f8805e80cf02a410681d080bf39c413c83e0808707cc23180a9042900a600d802900860a6450085530032187414182cf059205540a2829d04f234bc6bf8d4117b2031c033404380321874141801b059e0b24014815502220a2c02f839b010207fc29480930086102c1fe409383fe006430e828309ea13e4061837d013a02ac5d884168103017c00d802902220064167861d0516020406284fc8103006400d82cf0052187414182c900be09e40a9815502220574145817d058a0bcc0408093240e2ec41f5877081270ce452c4081a41e48b4305843106e647c407180b901fe0e740fb405f8032006c167861d05060b24014815502220454145805f03fe01442948381003600a40888019059e1874145828300be07fc294811500a20b1417982c902aa057427a85f906fa010c01283eb14b1017e00c801b059e187414180290222045414583ff09ba0202014c0190506006c167815d0c3a0a2c0be82c505e62f1402f855308a600a40498b470722434c056804500a60e7a056c203004602e4053c06f014d024e00c801b059e187414182c502ba0a2c0be8bc500be00a41798e1907861baa014c01b00322f1402f84530aa600a416782830c3a0b141798e19051610cc7648105008a014c0c1838080bf006400d82cf050609e45e2861d058a0bcc70c815d051605f40ff82010086024c056805f013e118c061409f80fa120c92180c080bf006404982830c3a006c167828b178a07fc1008043015a05740be84f50186490c03e882900bd024e00c82830c3a006c167828b178a07fc100804300520b14179815d00a2024c27a85f9086600947218a5907d63952049cbc5040207fc09180818f1e118a028c4f71061010e90781da8053006c00c8bc50c3a0a0c01482fd024a13dc7ac40298032006c5e2884d1e9a28042a9801900360b3c1418bc504f2187416282f31c320574145817d005a00a43238291011e076406040298032006c167828302ba187416282f3178a3d34014802d1402154c13c8e19051605f42da80a504d6023c060402d8406) (ReplayFast.packedGroup 6 0x1414e80ed1a560ac40788d38800b003c0a280db06f203640778d871d8601140028e7b06e203b46d08dad1a72027405082ab056a016c01385f3003a01640ef8c4f007e0032013c14501b6011473d80ef1b0e003c07682b50556027401381370bf2438c27a8452804f003c06d8145008a39ec0778d8701da0ad415580a1027a009c765400f9b0e003c14b8d2a81e3090c39186b10d6619ac35f8c25019208ec75581c304e1003e06d8371028a0de406c802f001e3b0c6d28c251b4236b41d9803b019202346d086730dfe19b437386ed061639cc1f9832b0a0a16f47d940db81b203bc007814501ea036c73d80451b4236cc0788d2a81eb36b401780ef001e36cc1f682650b9602542ee8a0881b30dd4077800f01b202540de89a70396134c4f740d986ee36ca017c145005e011c73d80d91ad500be0778d87001e05146b58ec701b23abc73d8d2b1b4200bc6d6837901e236ca017cda11b0e03bc07682b11a7234ac0f0805b005e003c0a28ec301ea36cc1b88c4f001b309403a83b3001a19b47df40f58a6a03c604a84f30a0627e2077cd8721d2003e86c8145001e18c475d861701de03f4076400fa1b206f40fe400d8dce36846d2800d0616003a077c141027e028477340ed9946051c62740e98c26150431840e381c6099c5b840e5891a106c83c91010e961d3c381871b21823dea051c0a301420bda071c2670e3d038618d84b881a71ad489740cf92ae266c13689d6819b1844740406da21601b426540cb924e470c71c40bd90f221f443d885f017a221a063c3df0b710316189837c8183025417d40bf8fa6215205dc95d04da27da03ec40309961df4885807d097501b687d806c817312342608f77203902de6ef857f0ae62582058c333068e0fc2056c5230ba902ae173848b00d205dc2f140a99392278447889a5231a2642053d1411cbe3e74163809b816604f2040cbe101d208ec622407d814a0e4c1fc8fd080e3069483c406d9d063f42018c131104e0d847cb8fe9125a40bc0db820f093600c405c806d02dd01be1b9844080d305dc386403585f61f1477f401989de01c400c858300690066313801900de01a4040807c80d3189c00c806f00e2026c05386030c521cdc367857b15f601a492d40a780de189c00c897e8137189c00c89a880fb189c00c80710c521cdc367926b00aa01bc03e80a7135101f656a857f144501be02a809b09c601c4277807d00de200a04dc6270032026c03887c0814f086c4ca409b813601c427787f100fa0bac3da8f2c80fb01c403e409189de1fc2038c07124d602448c18054812314e429a8627003249ac2778527056e25dc202869680e349ac02a91830c4e006404f80a70c4e006485686290e7e1b8439a8deb24d6101404880a90dd2024405380a90c4e006485686290e7a1c6c39b87130e0649ac2c18071143223d450b8ead1db207241c38fa1142902a63138019215a18a439a8deb0b0629045228a3f116e4992053c6270032026c04fc58312cd026e3138019215a18a439f86e109de026c3ac8eff22be0c1204dc58312a1024e6d3850d1a75024602a926b0732478c202926b00aa0e643138019215a18a439a8deb0e6e1b3c7e880a10136024410d80930b0628ea048d26b00aa189c00c839909de160c0488a4c8137189c00c805524d60e6427785830122288a033c21b178e1b4c2c38066812740b43e28ff681231d646188f0680ff01fc4f0408982e6472a040c60312fd01fe16e899080fb160c2bd8a1e80e323d450c8a13142e1fec38681871eb901be31587370d9e209468f8ff880cf1d4481640519e7e014412f8e5080c7099402fc58704950176012803280a30104904404387ca19a2020d185003500f61bb85c2806b257429e89628057103c1dd40259036189c00d802b004a010c82a805c804b0094020803500fe0144313801b169d00d60128041067200f4313803480bb4024093404389c2137c1678bc52462042c0e880430cdd014631587351bd6377c01480cd222e15cc4c7403d8c4e006c014851f00a248bc01e40519d3a16144c182e7132d012e9078054808314d4792804e806b006c0c24033a4d600b64ae8585136500ae02a80259d2e026a011c0a1218d006e01280e1003600640118025095a04c472882cf02660a0c0ae861d0ed245647388d0517ea07cc5e28429235200ac206805d20b100ae00c801b004a008c728876922b239c40f991a9217e2d1a014c9510af2268a011c02501c200a401580190036009401680290046005430e8283059e04cc0ae8791006a088c14c80451c6605c2015c45f0b06053a011c0190c3a0a0c012802d0952434c099801b059e05740208d05004601bc209837c8047006c00c8283004a18740168bc5005248c4085803521ca006c00c8283059e057401281330c3a00b425480411a0a2f1408a802921a60854011802b0eb6029c29a81f12462042c01a8419020600ca020c01900360b3c30e8283004a00b49188bc5021600d48d184a921a60b14164815500820e041be82bd0ba6019a020c01b00322f1430e8283059e0b240aa82c505c600940169231021600d48d1815d1e8600a408a84a9062a1d6c202880d1bf6074429a8f6708fe19142ed826521ca3f242d140358b2a1fbc180856908ea17e2019d0e10d5100b601480250032006c30e828300660054229802d006a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c44580b9219e224a022c88700fe220c2de80532042433c2a792790672224c5ff837f017a16c424687431bae01140758e7a80ff432c029406b9ede014a033c57f10ed014e0298891004a07fc10088770ec616142bc887f111a16cc07a405380a621fc2c2887680a7224400d88931e6a1cf438d87370e061a6c440888710be21dc43e8ae7098e15e47ae83ed111a021444240518b0621da021cec1052a3d22008c011111e01440338a09008625ec4d2810b1db2044c50586111d763b0408280a880a32694021897b0022223c02889ed13ae19944c84011934a010c4bd8067141201444f682d51c06282c08089d700222724104807f11e1004617580110e0a014c8f44043934a010c4eb806714120b44760404380a227b447881c900ce282430b82d105061f3403589e101b60c1436d86d90dbe1c0c6f5871b0e8e45e45058487098a3ff483482f501de3d1c052896305923c1c2c184770086390c4fb9095075d03be0818f431ef63f644e440db80ce2824168899105ce380c505406b80a227b40e484c30e3a1c4c749899080cf01444f686270036282c03389d7091a01ac07b87351bd62694341899080d7189c00d8a0b00ce275c4bd805113da11444d24067934a019c4bd80950c4e006c505805113da23c403581c9111e492c74440678c4e006c505805113da3cd439f86e124ba23c2028c051134a25ec06d806b1412223c301801900ce27dc00d8a0b12c60bac07783030b0a1b744dc87390c5214d427f40db81b6282c03289e10f9a01444bd81e313ae107c30788f11cb2433c4ff89f709ae19c4243872f1321036e028897b134a044c44780db13210466875818881f318243e440f18402057a06dc06713c223c40bb805112f6010416a8a0b1d8203c44eb406780a225ec4d280651416264406d8a0905aa18d42f689630af22814033812681b726940328a0b00a225ec00c805513ee137403380f880a301440328a0b0232223c6f38a0901ee1cfc37087351bd602541c789d7134a23c43e587c7132244e406086831d1e06fc0e38491048e1af42c289b901b602da08cce4b00d501460288a0b1c96006a028c8f113c226944c8817705ce1d244eb80511c92040c08f811880a323c44d281c300a1047e478810700a3014444741199e92272208acec10c6e379c26984cd06f20d22035ca090036282c08a806b1391045600d8a0b141204545048963004a07fc10087cd0b0a26e41a182990001045647889f7003202544d281c30e322642035c5fd11e2041c72b8f3513c21cdc39e873f0e061a4437091bd064604544fb80190b060c9c04a89a5038648bc184806b02a1045605b80d5024d044e08981c311e1044e08a89ed022627244c882070546122c4f041158d6e04544f0811913ae1824478811f1392395c0808a08823f0a74361411b8b4e17a48774115822a275c08cc2eb17f21b7436487f7132104565dc81730d9a2642089c2eb0c1227b40e5900d1ef2275c24589e1085223c40838bf90db61b7c34d871b031d044638486e117f1042e86b89b9219616044fb4105911e0194252924d24e2331c4f681d711e2272409d836d020e2142080cec121ae185416a810113da435c86589f70b0226e4201871682030a740808bab11e10406243848b13c210a4938914708fd03de04a862a81eb0d0c1ac82ba81e30bbc3a4407d9db201f2077c18d00aa160c093801d09ba03bc29a819881df0634119826d12f6180c31487370d9e37744c840cd97161cfa032c065063a0332040c95501022202066c497019a120423e81a90bde3a02066c497019a41a400d40cd892e0f9407780f10142033400d40f1900a125c0b1838b0f064722077c4972316006a076c4c91f0902260448f4a814f17bc2fb8427014d039e8a784fc811315348bf84c90b8e45542ee407d9ed601f2042ce1f07320c8c1e08437010a10640448f2281b70b9c01a40bd817a3a6a060c2e70181036689482cc817b16342c589fc8177380c00d40b5823a244a059c61120d23b7432440ad8c1a0bac2c68fb4814b145c1308f9c813b12348209078810305240408834810711ac2584053820606f408d816a804f04540138442807f469c923402f85260092013c5ef1ebd007605d899e801f020c00e9025001e0e9c1d080a5016a02b2007c01d0bba4094017800f010600fc32a847b013a009c84684db00a61194731915307460f942964027813a00fc0138e6f204a02f423b81731e8602ca05ecee522960e8a059c4f71f2200bc812914b07461a3c12882571c660a4c0b58bb50179009e23b8fa3004d027600e84fd1c5a175201fc09d09fa020c01f858908fd027681285f309ba42ec23f403f88f2039c37b802f003a003c04185d502b238b427d831100a6157414c83af04ee459c22e80ea805f020c319401d81060f6401f84dd1e4a3b94753831100a600742c4855c803b00fc26e8ee51e4a00740ff85ef07b23a9c04184f108fe05ec017403fa09a0edc84c401d803a1374041802fa116093a00ec3d91dca3a9c79284dd01ce003c05981b9094e00742eb8593005e00fc02cc2930c6d00fe029831101061562017c0b31f3a009e14982c2803b3c9426e85d11c3215aa007c00f246a184400d400f801e0c4418f84fb0a96006a007c3a321760f94326400d84c2474c8b085170552068a002c1451d86361c077802f001e) (ReplayFast.packedGroup 6 0x3dac76c8015006e005476c801f066e1f648108f450c4a07fc10080f506b20004165831f1c0d01263d7807d1ed6007c76c8166806f016c071891515862ae455681c91ca5007e7b5801f0806101400a8ed909621ebc0eb803700ea012468480e30af60f32024c2951ee500de19b87d9006e09d47a24037a0421ebc19b8ed90882029c7a2401f9ed600dc00f8337009238541be4049866e0ef201bc7af1d860bb200fc6cb003e0cdc1de83970f5e0bb47618ed90be615ac0518f72803f012419b8447084e0ef48b882ed072e00dc3d78ed9003e089404d8096803f17bc00b81ef011e028400f40498d960bb40248337077a45c41cb80370f5e3b642f7835903de01240478e67003f007c00a80d8814703140518384806f17dc0e683f0803f007c01b813c81630044057c57f12cd029602d897480f30464052405f80be27742c1895880bf017c4f18079015e49e45c340af80f200442be89ae80ef15342b0405f80be02bc9098077010a1cfc37087351bd602bc00a89e513ba160c4808a2d147e44e43418e29037a121c83d8a7880ef006403b805b158101de03b80af802215fc4ac407780ee015203cc07712b215e44ef407789ba31cc02fc9590b0a26ba02dc29d0032267c14e8019008200544fd404180b601e413285350082175c14e8019003a01e2020c29d00aa0064020805b00be01dc92e807904ca007429a85930e762e3203cd10300ef167c36e405f803223aa02dc04105d60a7402a86030c520bec77f87350e7e1b143708303048e0f5c175855517f20674064805b0b82164202dc6d70dca01dc03c805b05410106175829d008202c413280b3015e017c17d40b381620a7400c801c81631414301862701622804066862881630a7402082eb0c06196c057c53520b6161c29a82eb0a0a180c3138fb504ca1cec5004041803223ac0209034815314ec5d040a584b24802051c3e90a2901f600a807c8133070c0888bee812f388c6fa8fc281270054069403d807a077202cc54b00b23d8201ec4e5012500be017803c810b0254317407b9722160c5454007800e042203cc0070cf901de003867e807b136c2a184fb0c42206c01e832f00ee120c1a083f11cea136c1d780fb01e645dc0b6804480ef150c6cd4075810a160c3af4073802a0be2029c2eb13f5013e02781750fb21fac3ca920f107620ac05f8812809f0cf40298117021e37c42318425009d014e19e87b11f71013e1d78500806f109c223400780ea013c39b800701ee02d2003c0b5009e1cdc03a87a50c5614d4003807700f21eac03a85fd05be161c02786db1d1e09942e285d70ff9001e03b80790f5601d42fe82df009e1cdc36380370aaa001c04c809723321984051862a809f00543d286cf0f5601dc03c8f570fad00de01b857500ee01e400a88570f5601d40278054806f01d43d58055006e01dc03c801510ae013e07b87370d9e029201bc075009e00dc39287390c5d00de2b980750f56015400a80b30f8601dc03c803700a601cc42480f70e6e1b3c7ab880e80e701d402a84db20a214fc2f08075009e01ec03c822d1ab22cac819800e80a701d402a801500a500de03a8055002a00dc029c85b01ee1cdc36780a8806f01d402a801501661f0c039807700f600dc26a85df0bca179c02987370d9e1c4c05790510a7e039c1bf847308ca15e42c487dc815f1eac03c88491192203a01bc01501661f0c03d80790abe15e42c387df00ea0154310807309b6414429f908d0bc2039c29580371fbe02c41b380c3015e429c2ec40b380f601e426c85790fd902be03a804f00f601e470a92211ab101d63d5878500ea06f40e481c30f761d8405987d080eb1e1403b807503221a7c36f80af0f3e2fe405ac0150fad02ce16a8114815f392c3e840a980ee01e440a8f57104502967ab881081473b44284820a80ff16042c2895c80cb043c33a40418392279a00dc3e71de61524707401581760a4c00d80a5002a1844020863100ca3534867854900fe1baa032c01b0c2202ec318828d00ca006c05d82d105b20052032c01500820194040c37906a5019605d801b002a010416882950c22152407080a3014a09e424780a90996134c1be8729090e034418a80650782194404040658176006c00a804105a20a54054837d014a09e43088065219e123c1a58017015e02060228081181225344ab878d11bd02a600d80bb0c22005402082d1091e03b405c40a3803602ec308801500820b442478e390166028c780872906f202e200ac01b230a0052010c1c5039602d443440158036029400a90cf0dd50056054801b1b860acc00d8e4b0c2202f42478e03036a04d486780a9002a3a0422d8dc30a920a1c13f80a504f2075c01080cb06fa101c07f8ae701b633a467b8cf519ce093467f40bd8036370c05e80a90565036e008857b003902f600d8e0303ae011414a8bb68153006c70182950036392c30880a9091e370c1bb81d701732edc02240a98036370c1b490cf014a331c7a4868a814b49dc00d4085810a218444a81c9113502163f9878111f101fe19b8449080603f43b8406b867e1c42033c3230ccd014e04a862880a31b2c7b28f72808b01140288888808b0114044806700210116035888100a6221c02280110ff2152c44186311b86106c2f6889320ce13ec3818f70808b014c02280e90b7a221c12a807f1106)) (q (ReplayFast.packedGroup 6 0x8e01a8067007d005e0118007800e160c00b4023a426016a009c041005a00dc0558048801b013c021800c8013004c72c80088027004c006c007086a0032009d1910013002421a833d000e00362c08012801300240068023009a01ac013807700f200f40294079880a1f6a03bc4050fd1009e00a800913e200544d4806b002a003401388930cca2652035c04d004614d475d84050b0226b2026c0270012003401185351d76016400a804d118a236445888cd210a21ba026c535004600240068ebb080a0164035899b1672013453781d7010e24c2035c01500d62ca45c8866515e101ae4f38d0115b200f624682eb0235008e0118010801b008c0088e310a6a427401e800906ce009c4b9896b0c6e01140eb81cb1a22141c2858d1b001a33b201ec02317922b3c02c8ac7080a160455840238a6a008c01e8537237625da01ec535004616f419e803d237601aa01ed1bb158d008e00483670a6a0cf46e1803d0a6e008c5014075801e110a011c5370a6a370c2de829d0002008c09c82ff090601d42e289a1053a0bac03b8d6b076236c203bc487205227545d2805680eb14dc29a8dc30b7a0a74011813905fe031c4d082eb1b69014e0138044807b14d46e185bd053a0004011813905fe267c2de80c7053a08644f9853500a600f2004c40f067a280429a8637052a0022036c535140218c430b897700d7004429b897480070f64001400b801e002a034c46b0975017e214805e809f3dbc02740678092072401a40658b06257a031c059080a00ca02ecd6919ae11b46b64013802600040144007800e27e2027c007009d016e00383fc80ab001c2cc4051800e49b2025c00721450126003890c8083001c5344037800e2a2201ac007149500c60038aa2805b001c51c402b800e2882014c007137500960038a74802f001c4b24013800e272a007c42300bd001e003800f000200943ab812700ca03c2003c00f000e0004016400f800e003c475800f11be15e4477857f0b0a13740088c7311c5003e00a8007001e262c4a7857f0b0a004403b8982801f00540098007001e27ec79a873f0dc238a44cf400f802a005c008800f00ee0612007c013002e004479a873f0dc238a479a87351bd617f400a80250a9a07fc03b8029226e003c1718e23114618fa00bc10d002e16f48108126802f005c2bf895e802f16f42bf812712aa17fc29d86290e6e1c4c086857f0b7a00540098339016e259c06a806900bd004e00380150026005c4cf89fb008225d200bc013002a005c01580890162022400887b700aa00c44a8894d05d602a44af807917ba0c8c01b403181120062015c01300aa13744ad857f00560042009c0070026267c4ce8089005f254400cc57f0021004e00a8007003227ec4f3810d0022103c009898a8033006400a895b0062161400880771361005e00b895b00620044017857913d500c62bf895a805f001c4f384dd005731cc2c289b0802f005400b8089002200ac017803105c202c417580a88063004400a80af002a3cd439f86e1006225340698d2280633cd439f86e105d60794691894e805f005c015802503fe080402587550112004400a896b1352266479a87370e0600bc4d0835f17ba019c4cd402fa3622602015c0170112004400c857f12a10066042873f0dc202240088015003200bc00a895f14061d044c64019810a1cd46f580af222e15fc4a74017800e23ac00a800713f6267c02281c300b625d404a87191315004e042873f0dc23a3c84180c0801711f402f40078b06001c00a894f00260064042873f0dc2002c00b87a880170244003c583129e004c25e84ef00fe005400c80850e7e1b842c18095001623e43c4890f11f63a3c38c80c1080a01d40e080070329002e00980150032021439f86e10e6e1c4c3818583012a005c9288a4d0fb60004202899900d2017c01a8e1f05c60c8c8de800b112a3cfc4cd40179c52259a009c049003213bc00a802b0026000400b805d1fb607b42c084ef0b061f6c5a38a5f0ad6289c2c380c08057160c00c8031002a01ac277857b0b0215d40158a6b0fc62a74786840314ee12bc70f402b810a1cfc370802b1732018c51a402b80da28a451b8a270056103c0288a2a80db021439f86e10e6a37ac06086831d1e161c2438265044e092c375406b802a26642c18a4d0af616045248a3d24a200ac207899b00a304a470f4031803213bc02f806b0062168c00a85830af615d451a8051153901ae00a8019010a1cfc370806b0b061ea447b890f00c703040318e8e80d7160c47c4031802a017c277806b0fe22664207806d0bfa160c72b87db112a00c4429406d802a26a2035c05f002a006404287370e2613bc2c1857b0b0201ac51d87e3154229ac0bb841d1e3611c41c3848723ca1e74937406b802a017c2aa85fd00a228a451b8a271cae10240228f4b006300c40364051810a1cfc37087351bd61cdc367809502ee030438c86831d1e455c7ab858707ae091c0df81c704ca0a0412587e50441012600c80850e7e1b8427785831312290400a807b0f9e15ec0608e8f150e161c13281a08027000403580130406017201bc57f12be139c01b8feb12a900de2bf8956806300dc00a8051059e3cfc02492150061014600a80370d12446479f40499ca21da479f820d223100de00c80a4803f39644ea400180a2007c03e80490032) (ReplayFast.packedGroup 5 0xbe40018db08013002425f400b86f20dd48868068800700dc045400181a60034005804f0002000c00b84d316d6160459b4017801a0104224808f00be2742001c00d0016000417c805506e60db402e837900de11244e8800f084a008c2088003009a051435580610992005a02ac0690bde00c4221400b85f20034005805500c6008c224844306e601ea031c001001a00241b6805d1f36015a004c0690bde11040048db280ab0be402a800906e636ca02ac2f900aa00342248441004617bc03483790d56013202ac03f0992021c02b83db00c5002e005803f00aa132c03f805f012201041be405f807e132c03f80410e52035c1be405580160be40438041007e0034220800f04d6020c03180568017134c006800b0073020c025400b806e0034383898905f2015c0058055007223a202ac04f00022e442c08b448053161c019802900e60154019806480ab00dc4698b2100aa2e3401e802d13a9015602e905a80530154019858700e618e455480dd00ba2abc2eb85d504ca3a3c36c8deb0c7201a403385fb081e00a43204055802200cc2c3858b12f225dc02f80550f7900ce2c3809500b201e401940958b1a0042023c0470129010601b81d70062110c2f78075001a005403480410f39008e8e38022812b381401140939d3e008a048c165004501ae0358022811f0584011408992be26841368010810f00340d54085806e075a03fc3e700c700341b2830f084a1102003c063000d016602c800680fb432c003407ba13a001a03cce3f000d01de75d800680e71514003406b85a6001a034c631000d019e30a800680bf184c003405d8aa2001a02dc541000d01562a4800680a7153c0034051800e3aec3524043802a010a00fc0071d76007a021c043009100ae01588e4809b00dc0224043804a18e417c804280370264474400b800e003c220832d001a396400d83170015012e01880748093001c04f89fb00b202c2021c0d31b59010633c81af00d100fe72c800680630a54011402b933200ac0128031138600fc842896e807f005401ac035006f001c16a8022806b009455b89990062270c01588bf0cca2b92018c015139a00944b78035000e26640188e59042602b44e34035933215ec2c080110daa26aa015c9bf000e00ac86589c48063001c4e28059002100ae4df857b005500b686b80068057001c86b801080532754562848d15a1009e03980259c96001a011c007002a319417c80931b0d005e13c8057019e0172009c4891a2d001e003804f002e005402a8051009602240138585006200b40118025005a00dc26e803500ce004c07c805f226a00aa011c089004600da013c0170051))) (q (q (ReplayFast.packedGroup 4 0x3c08388e0800b0054004800f020e0044006802504f2062c002400d802200940a280150026005c1368019003a3b0c049804705f2034c00f80430b96309c69d8d2d0e2a0784006401f802a009417c814506de037c2308057019d0076008801704da00540248025004e283400c88c300110066012814500ee1a1200bc03f037a005402480110012003c083802501a60c1c36c8deb200a23b2009c03f004a3c0410c400585f22444679814d000a2f2a007c0010055003601d81fb0119002e0008999138625bc01e89be80130044004802504f201dc01f800b1afe01b4006811d1892008c645400d80ee007c29b89d2801700fc004801d011214dc0188c5880130054024800100fa00244cd8999004a00645078f7b0e021b143938a24801300442bf8001000601f401280110012084c067894d0132062a004c00300fa09e40128011002a002c50a86090011002e00a8011004a09e4001860700130be445b8d6f0b7e3ed2001c0150091000600a8025000212f4042800d000212f401c800105f20034001800b097e0024037800f091612244ed400b8006000400681d30912012a001c2f91b62000c000800d001601d401181450042345a005c00105f2003400b81450e0e004c25f800b0d55004e0068017028a1c1c00081d3002600860108cb8802f) (ReplayFast.packedGroup 3 0x3401689d50026006c58c8025158a026449c401b81ca003e007801a8033003400f89e9008a003c00f802d13aa000c03580130052006200fc037008a0034001801d005a00dc005802d006600044cd80e5133a007601f805d081e0144265401b804a00a200cc607091a01c404e907906460fb43a6837d0dc60d32005c00f002a00940228049001600a400b89730036274200bc1cb01ca43f44b8400180022662009c001138d00460008984801f01640298004801b00540068049005e0bac0088005006e01140d381c30e5a15cc007805b131a03e44fe400f821a0042006c011004a0b82004c0010069001602680050012)) (q (ReplayFast.packedGroup 2 0x141bc8018800b00140038001801200044ce4009801200dc006802d0015002600c80370012001e0038002801302040024003806e0d4c00c40018006003401680250002013400d800f002e266a000c03f006e011400a80090002072c00980010066181487f8010803300fc00c801d0019006600f80030032) (ReplayFast.packedGroup 0 0x140018000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25257 : (runProg 6 (evenMask 217) (s25257,get4 s25257 0) p25257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h54 h64 h84 h90 h94 h100 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s25257 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4364,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z5185 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2064,Z6937,Z2064,Z2064⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4758 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1253 57),(R Z5290 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7236,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3413⟩,⟨⟨Z436,(R (R Z4929 u78 78) u86 86),Z436,Z436⟩,⟨Z1614,(R Z5609 u96 96),Z1614,Z1614⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7444 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3707⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5825,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7729 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4443 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5220 u86 86),Z1046,Z1046⟩,⟨(R u121 Z2112 121),(R Z6998 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z320 71),(R Z4782 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1362 u28 28),(R Z5311 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2435,Z7260,Z2435,Z2435⟩,Z3469⟩,⟨⟨Z512,(R (R Z4978 u78 78) u93 93),Z512,Z512⟩,⟨Z1706,(R Z5638 u96 96),Z1706,Z1706⟩,⟨Z2656,(R (R Z7508 u44 44) u108 108),Z2656,Z2656⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,Z5864,Z1919,Z1919⟩,⟨Z2859,(R (R Z7772 u44 44) u108 108),Z2859,Z2859⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4678,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R Z5240 u86 86) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7083,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7292,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨Z544,(R Z5044 u78 78),Z544,Z544⟩,⟨(R u100 Z1754 100),Z5734,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2694,(R (R Z7628 u44 44) u108 108),Z2694,Z2694⟩,Z3866⟩,⟨⟨Z768,(R (R Z5149 u20 20) u84 84),Z768,Z768⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6789 u44 44) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2882 54),(R (R Z7823 u44 44) u108 108),(R u54 Z2882 54),(R u54 Z2882 54)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4734 u78 78) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5270 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2237 u108 108),Z7173,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3341⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5540 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7366 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨Z584,(R (R (R Z5069 u20 20) u84 84) u86 86),Z584,Z584⟩,⟨(R u100 Z1799 100),Z5781,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2757,Z7687,Z2757,Z2757⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5169 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R (R Z6897 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57),(R Z4232 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4386 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5190 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2070,(R (R Z6955 u44 44) u108 108),Z2070,Z2070⟩,(R u57 Z3031 57)⟩,⟨⟨Z268,(R (R Z4762 u20 20) u84 84),Z268,Z268⟩,⟨(R u121 Z1276 121),(R Z5296 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z7243,Z2402,Z2402⟩,Z3425⟩,⟨⟨(R Z461 u26 26),(R (R Z4933 u78 78) u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5619 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z7450 u28 28),Z2620,Z2620⟩,Z3715⟩,⟨⟨Z654,(R (R (R Z5108 u20 20) u84 84) u93 93),Z654,Z654⟩,⟨Z1879,Z5835,Z1879,Z1879⟩,⟨Z2826,(R Z7738 u28 28),Z2826,Z2826⟩,(R (R Z4053 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5225 u86 86) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2121 121),Z7030,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4813 u93 93) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5426 u93 93),Z1369,Z1369⟩,⟨Z2441,Z7264,Z2441,Z2441⟩,Z3475⟩,⟨⟨Z519,(R (R Z4988 u78 78) u96 96),Z519,Z519⟩,⟨(R Z1734 u36 36),(R Z5642 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2660,Z7520,Z2660,Z2660⟩,Z3824⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,Z5870,Z1923,Z1923⟩,⟨Z2865,Z7781,Z2865,Z2865⟩,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R Z5244 u86 86) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z7124 u44 44) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4876,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨Z2489,Z7305,Z2489,Z2489⟩,Z3575⟩,⟨⟨Z548,(R Z5054 u78 78),Z548,Z548⟩,⟨Z1758,Z5740,Z1758,Z1758⟩,⟨(R u100 Z2700 100),Z7641,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3881⟩,⟨⟨Z774,(R (R Z5154 u20 20) u84 84),Z774,Z774⟩,⟨(R u7 Z1984 7),Z6818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2891 54),(R (R Z7837 u44 44) u108 108),(R u54 Z2891 54),(R u54 Z2891 54)⟩,(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4742 u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1191,(R Z5275 u86 86),Z1191,Z1191⟩,⟨Z2241,Z7186,Z2241,Z2241⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,(R Z5568 u93 93),Z1558,Z1558⟩,⟨(R u121 Z2550 121),Z7412,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u100 Z1847 100),Z5793,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7699,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3994 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5173 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),(R Z6907 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57),(R Z4246 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4407 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5211 u86 86),Z961,Z961⟩,⟨(R u100 Z2074 100),(R (R Z6978 u44 44) u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z295 u78 78),(R (R Z4766 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1322 90),(R Z5301 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2418,(R Z7248 u28 28),Z2418,Z2418⟩,Z3437⟩,⟨⟨(R u90 Z480 90),(R (R Z4952 u78 78) u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1692 65),(R Z5626 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,(R (R Z7470 u44 44) u108 108),Z2643,Z2643⟩,Z3733⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1899,Z5842,Z1899,Z1899⟩,⟨Z2848,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2848,Z2848⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R (R Z5229 u86 86) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3118 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z4832 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨Z2448,Z7281,Z2448,Z2448⟩,Z3500⟩,⟨⟨Z529,(R Z5023 u78 78),Z529,Z529⟩,⟨Z1743,(R Z5652 u96 96),Z1743,Z1743⟩,⟨Z2664,(R (R Z7584 u44 44) u108 108),Z2664,Z2664⟩,Z3841⟩,⟨⟨(R u71 Z742 71),(R (R Z5141 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u54 Z1934 54),Z6719,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2872,(R (R Z7791 u44 44) u108 108),Z2872,Z2872⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z5259 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z7156,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3318⟩,⟨⟨(R u71 Z362 71),Z4888,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),Z5502,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7332,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3595⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1782,Z5748,Z1782,Z1782⟩,⟨(R u100 Z2709 100),(R (R Z7656 u44 44) u108 108),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3886⟩,⟨⟨Z791,(R (R Z5158 u20 20) u84 84),Z791,Z791⟩,⟨(R u7 Z1992 7),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R (R Z7844 u44 44) u108 108),Z2914,Z2914⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4747 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1203 u20 20),(R Z5281 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7200,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3378⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1578,(R Z5576 u93 93),Z1578,Z1578⟩,⟨(R u54 Z2566 54),(R (R Z7430 u44 44) u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3649⟩,⟨⟨(R Z598 u108 108),(R (R Z5093 u20 20) u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1854 100),Z5806,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2771 u125 125),Z7704,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4010⟩,⟨⟨(R u65 Z851 65),(R (R Z5177 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2046,Z6920,Z2046,Z2046⟩,(R u121 Z2957 121),(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5215 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,Z6990,Z2083,Z2083⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z310 7),(R Z4774 u86 86),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5307 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2431,(R Z7254 u28 28),Z2431,Z2431⟩,Z3451⟩,⟨⟨(R Z488 u78 78),(R Z4965 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5633 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z7484 u44 44) u108 108),Z2649,Z2649⟩,Z3741⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1905,Z5857,Z1905,Z1905⟩,⟨Z2855,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2855,Z2855⟩,(R (R (R Z4122 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u54 Z1086 54),(R (R Z5233 u86 86) u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7064 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R u71 Z333 71),Z4856,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,Z5475,Z1379,Z1379⟩,⟨Z2452,(R (R Z7287 u44 44) u108 108),Z2452,Z2452⟩,Z3519⟩,⟨⟨Z538,(R Z5037 u78 78),Z538,Z538⟩,⟨(R u100 Z1750 100),Z5719,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2668,(R (R Z7601 u44 44) u108 108),Z2668,Z2668⟩,Z3860⟩,⟨⟨(R u71 Z749 71),(R (R Z5145 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,(R Z6754 u28 28),Z1957,Z1957⟩,⟨Z2876,(R (R Z7812 u44 44) u108 108),Z2876,Z2876⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5264 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,(R (R Z7168 u44 44) u108 108),Z2232,Z2232⟩,Z3328⟩,⟨⟨(R u71 Z366 71),Z4893,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R Z5515 u93 93) u96 96),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7353 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩,⟨⟨Z577,(R (R (R Z5065 u20 20) u84 84) u86 86),Z577,Z577⟩,⟨Z1791,Z5766,Z1791,Z1791⟩,⟨(R u54 Z2723 54),Z7676,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3939⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5163 u20 20) u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u71 Z2007 71),(R (R Z6879 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2927 u118 118),(R (R Z7851 u44 44) u108 108),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4753 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5285 u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2336,Z7227,Z2336,Z2336⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5584 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2602,Z7439,Z2602,Z2602⟩,Z3689⟩,⟨⟨Z621,(R (R Z5098 u20 20) u84 84),Z621,Z621⟩,⟨(R u100 Z1863 100),Z5814,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7721,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4030⟩,⟨⟨Z859,(R (R Z5181 u20 20) u84 84),Z859,Z859⟩,⟨Z2058,Z6927,Z2058,Z2058⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4366,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5186 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u100 Z2067 100),Z6941,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4759 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5292 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7237,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3415⟩,⟨⟨Z440,(R (R Z4930 u78 78) u86 86),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5611 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7446 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3708⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5826,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7732,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R (R Z4050 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4459 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1062,(R Z5221 u86 86),Z1062,Z1062⟩,⟨(R u121 Z2115 121),(R Z6999 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z321 71),(R Z4799 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5312 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2437,(R (R Z7261 u44 44) u108 108),Z2437,Z2437⟩,Z3470⟩,⟨⟨Z514,(R (R Z4982 u78 78) u96 96),Z514,Z514⟩,⟨Z1712,(R Z5639 u96 96),Z1712,Z1712⟩,⟨Z2657,Z7510,Z2657,Z2657⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1920,Z5866,Z1920,Z1920⟩,⟨Z2860,Z7774,Z2860,Z2860⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4681,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5241 u86 86) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7084,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3254⟩,⟨⟨(R u7 Z338 7),Z4869,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,Z5488,Z1388,Z1388⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7297 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3551⟩,⟨⟨Z545,(R Z5045 u78 78),Z545,Z545⟩,⟨Z1755,Z5735,Z1755,Z1755⟩,⟨(R u100 Z2695 100),(R (R Z7629 u44 44) u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3868⟩,⟨⟨Z770,(R (R Z5150 u20 20) u84 84),Z770,Z770⟩,⟨(R (R Z1975 u110 110) u118 118),Z6794,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2884,(R (R Z7827 u44 44) u108 108),Z2884,Z2884⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4738 u78 78) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5271 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),(R Z7178 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨Z386,(R (R (R Z4910 u20 20) u78 78) u84 84),Z386,Z386⟩,⟨Z1553,(R Z5549 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R (R Z7392 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z586,(R (R (R Z5070 u20 20) u84 84) u86 86),Z586,Z586⟩,⟨Z1805,Z5783,Z1805,Z1805⟩,⟨Z2758,(R Z7688 u28 28),Z2758,Z2758⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5170 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),Z6903,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2941 57),(R Z4240 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R Z5191 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2071,Z6957,Z2071,Z2071⟩,(R u57 Z3032 57)⟩,⟨⟨Z269,(R (R Z4763 u20 20) u84 84),Z269,Z269⟩,⟨(R u121 Z1277 121),(R Z5297 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R (R Z7244 u44 44) u108 108),Z2404,Z2404⟩,Z3427⟩,⟨⟨(R u90 Z469 90),(R (R Z4934 u78 78) u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u1 Z1663 1),(R Z5620 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7451 u28 28),Z2623,Z2623⟩,Z3716⟩,⟨⟨Z657,(R (R (R Z5109 u20 20) u84 84) u93 93),Z657,Z657⟩,⟨Z1893,Z5836,Z1893,Z1893⟩,⟨Z2827,(R Z7740 u28 28),Z2827,Z2827⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5226 u86 86) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),(R (R Z7032 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4820 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z5434 u96 96),Z1370,Z1370⟩,⟨Z2443,(R (R Z7274 u44 44) u108 108),Z2443,Z2443⟩,Z3489⟩,⟨⟨Z520,(R (R Z4989 u78 78) u96 96),Z520,Z520⟩,⟨(R Z1735 u36 36),(R Z5646 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2661,(R (R Z7535 u44 44) u108 108),Z2661,Z2661⟩,Z3825⟩,⟨⟨(R u71 Z736 71),(R (R Z5138 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,⟨Z2866,(R (R Z7783 u44 44) u108 108),Z2866,Z2866⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4698,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z5245 u86 86) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2189,Z2189⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5496,Z1392,Z1392⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7308,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3579⟩,⟨⟨Z551,(R Z5055 u78 78),Z551,Z551⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨Z2703,Z7642,Z2703,Z2703⟩,Z3882⟩,⟨⟨Z777,(R (R Z5155 u20 20) u84 84),Z777,Z777⟩,⟨(R u7 Z1986 7),Z6830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,(R (R Z7838 u44 44) u108 108),Z2897,Z2897⟩,(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4743 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1196,(R Z5276 u86 86),Z1196,Z1196⟩,⟨Z2295,(R Z7192 u28 28),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R Z5573 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R Z7413 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u100 Z1848 100),Z5796,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7701 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5174 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R (R Z6913 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4408 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5212 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2075 100),Z6980,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4767 u20 20) u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5302 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2428,(R Z7250 u28 28),Z2428,Z2428⟩,Z3445⟩,⟨⟨Z481,(R (R Z4953 u78 78) u96 96),Z481,Z481⟩,⟨(R u65 Z1694 65),(R Z5630 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,(R (R Z7475 u44 44) u108 108),Z2644,Z2644⟩,Z3735⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1900,Z5850,Z1900,Z1900⟩,⟨Z2852,(R Z7757 u28 28),Z2852,Z2852⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 Z1080 54),(R (R Z5230 u86 86) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2131,Z7051,Z2131,Z2131⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4834 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨Z2449,(R (R Z7283 u44 44) u108 108),Z2449,Z2449⟩,Z3501⟩,⟨⟨Z531,(R Z5026 u78 78),Z531,Z531⟩,⟨Z1744,Z5713,Z1744,Z1744⟩,⟨Z2665,(R Z7588 u28 28),Z2665,Z2665⟩,Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z5142 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,Z6720,Z1937,Z1937⟩,⟨Z2873,(R (R Z7792 u44 44) u108 108),Z2873,Z2873⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5260 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R (R Z7159 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3319⟩,⟨⟨(R u71 Z363 71),Z4889,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,Z5506,Z1430,Z1430⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7333 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3596⟩,⟨⟨Z573,(R (R (R Z5062 u20 20) u84 84) u86 86),Z573,Z573⟩,⟨(R Z1787 u36 36),Z5749,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2714 u84 84),(R (R Z7669 u44 44) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3895⟩,⟨⟨Z802,(R (R Z5159 u20 20) u84 84),Z802,Z802⟩,⟨(R u7 Z1995 7),(R Z6846 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,(R (R Z7845 u44 44) u108 108),Z2923,Z2923⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4749 u78 78),Z194,Z194⟩,⟨(R Z1205 u20 20),(R Z5282 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7203,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3380⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1597,(R Z5580 u93 93),Z1597,Z1597⟩,⟨Z2576,Z7435,Z2576,Z2576⟩,Z3651⟩,⟨⟨Z599,(R (R Z5095 u20 20) u84 84),Z599,Z599⟩,⟨(R u100 Z1856 100),Z5810,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z7708 u44 44) u108 108),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4014⟩,⟨⟨(R u65 Z853 65),(R (R Z5178 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u36 36),Z6921,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2961 121),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4418 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5216 u86 86),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6991,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z317 7),(R Z4777 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5308 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2432,(R Z7255 u28 28),Z2432,Z2432⟩,Z3452⟩,⟨⟨Z493,(R (R (R Z4966 u78 78) u93 93) u96 96),Z493,Z493⟩,⟨(R u65 Z1701 65),(R Z5634 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z7485 u44 44) u108 108),Z2651,Z2651⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1909,Z5858,Z1909,Z1909⟩,⟨Z2856,(R (R (R Z7764 u28 28) u44 44) u108 108),Z2856,Z2856⟩,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5234 u86 86) u93 93),Z1088,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7072 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3231⟩,⟨⟨Z334,Z4857,Z334,Z334⟩,⟨Z1381,Z5476,Z1381,Z1381⟩,⟨Z2453,(R (R Z7288 u44 44) u108 108),Z2453,Z2453⟩,Z3524⟩,⟨⟨Z540,(R Z5038 u78 78),Z540,Z540⟩,⟨(R u100 Z1751 100),Z5722,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2671,Z7603,Z2671,Z2671⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R (R Z5146 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1963,(R (R Z6760 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2877,(R (R Z7819 u44 44) u108 108),Z2877,Z2877⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4727,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5265 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,(R (R Z7169 u44 44) u108 108),Z2233,Z2233⟩,Z3333⟩,⟨⟨(R u71 Z367 71),Z4899,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5516 u93 93) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7356 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨Z578,(R (R (R Z5066 u20 20) u84 84) u86 86),Z578,Z578⟩,⟨(R u100 Z1793 100),Z5775,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u54 Z2726 54),(R (R Z7678 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z3974 u78 78)⟩,⟨⟨(R Z809 u96 96),(R (R Z5164 u20 20) u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2010 71),(R (R Z6880 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2928 u118 118) u128 128),(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5286 u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2339,Z7229,Z2339,Z2339⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R (R Z4926 u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5585 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7440 u44 44) u108 108),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3690⟩,⟨⟨Z638,(R (R Z5099 u20 20) u84 84),Z638,Z638⟩,⟨(R (R u100 Z1865 100) u108 108),Z5815,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R (R Z7723 u44 44) u108 108),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4036⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5182 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2059,(R (R Z6928 u44 44) u108 108),Z2059,Z2059⟩,Z3018,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4368,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,(R (R Z5187 u20 20) u84 84),Z932,Z932⟩,⟨(R u100 Z2068 100),(R (R Z6942 u44 44) u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3029 57)⟩,⟨⟨Z247,(R (R Z4760 u20 20) u84 84),Z247,Z247⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5294 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2347 u125 125),(R Z7238 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩,⟨⟨Z444,(R (R Z4931 u78 78) u86 86),Z444,Z444⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5615 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7447 u28 28),Z2613,Z2613⟩,Z3710⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5827,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7734 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R (R Z4051 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4464 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5222 u86 86) u93 93) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R (R Z7005 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3069⟩,⟨⟨(R u71 Z322 71),(R Z4800 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5422 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2439,Z7262,Z2439,Z2439⟩,Z3471⟩,⟨⟨Z515,(R (R Z4985 u78 78) u96 96),Z515,Z515⟩,⟨Z1729,(R Z5640 u96 96),Z1729,Z1729⟩,⟨Z2658,Z7513,Z2658,Z2658⟩,Z3805⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1921,Z5868,Z1921,Z1921⟩,⟨Z2862,(R (R Z7778 u44 44) u108 108),Z2862,Z2862⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5242 u86 86) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7107,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3257⟩,⟨⟨(R u7 Z339 7),Z4870,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨(R (R Z2479 u44 44) u64 64),Z7298,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3572⟩,⟨⟨Z546,(R Z5051 u78 78),Z546,Z546⟩,⟨Z1756,Z5737,Z1756,Z1756⟩,⟨Z2697,Z7634,Z2697,Z2697⟩,Z3875⟩,⟨⟨Z771,(R (R Z5151 u20 20) u84 84),Z771,Z771⟩,⟨(R (R Z1976 u110 110) u118 118),Z6795,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2885,(R (R Z7828 u44 44) u108 108),Z2885,Z2885⟩,(R (R Z4174 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4740 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5273 u86 86),Z1182,Z1182⟩,⟨(R Z2239 u108 108),Z7179,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3352⟩,⟨⟨Z387,(R (R (R Z4911 u20 20) u78 78) u84 84),Z387,Z387⟩,⟨Z1554,(R Z5550 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R (R Z7393 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨Z589,(R (R (R Z5071 u20 20) u84 84) u86 86),Z589,Z589⟩,⟨Z1817,Z5784,Z1817,Z1817⟩,⟨Z2761,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2761,Z2761⟩,(R Z3984 u86 86)⟩,⟨⟨(R u1 Z823 1),(R (R Z5171 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),Z6905,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57),(R Z4241 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4396 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R (R Z5208 u86 86) u93 93),Z954,Z954⟩,⟨Z2072,Z6973,Z2072,Z2072⟩,(R u57 Z3033 57)⟩,⟨⟨Z270,(R (R Z4764 u20 20) u84 84),Z270,Z270⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5299 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2407,Z7246,Z2407,Z2407⟩,Z3428⟩,⟨⟨Z470,(R (R Z4935 u78 78) u86 86),Z470,Z470⟩,⟨(R u1 Z1672 1),(R Z5622 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7456,Z2632,Z2632⟩,Z3719⟩,⟨⟨Z663,(R (R (R Z5110 u20 20) u84 84) u93 93),Z663,Z663⟩,⟨Z1894,Z5838,Z1894,Z1894⟩,⟨Z2830,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2830,Z2830⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u93 93),(R (R Z5227 u86 86) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2125 121),Z7036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4825 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,(R Z5437 u96 96),Z1372,Z1372⟩,⟨Z2444,Z7276,Z2444,Z2444⟩,Z3491⟩,⟨⟨Z522,(R (R Z4990 u78 78) u96 96),Z522,Z522⟩,⟨(R u100 Z1740 100),(R Z5647 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2662,Z7537,Z2662,Z2662⟩,Z3835⟩,⟨⟨(R u71 Z739 71),(R (R Z5139 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1925,Z5872,Z1925,Z1925⟩,⟨Z2868,(R (R Z7787 u44 44) u108 108),Z2868,Z2868⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4702,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R Z5246 u86 86) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z7135 u28 28),Z2207,Z2207⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z5498,Z1393,Z1393⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7309,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3589⟩,⟨⟨Z557,(R (R (R Z5058 u20 20) u84 84) u86 86),Z557,Z557⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u100 Z2704 100),(R Z7643 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3883⟩,⟨⟨Z779,(R (R Z5156 u20 20) u84 84),Z779,Z779⟩,⟨(R u7 Z1987 7),(R (R Z6835 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2910,(R (R Z7839 u44 44) u108 108),Z2910,Z2910⟩,(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4744 u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1197,(R Z5278 u86 86),Z1197,Z1197⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3375⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1562,(R Z5574 u93 93),Z1562,Z1562⟩,⟨Z2556,(R (R Z7419 u44 44) u108 108),Z2556,Z2556⟩,Z3645⟩,⟨⟨(R Z596 u108 108),(R (R Z5091 u20 20) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u100 Z1850 100),Z5797,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7702,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4006⟩,⟨⟨(R u65 Z847 65),(R (R Z5175 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,Z6915,Z2030,Z2030⟩,(R u121 Z2955 121),(R Z4251 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4411 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5213 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2076,Z6983,Z2076,Z2076⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4771 u86 86) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5303 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2429,(R Z7251 u28 28),Z2429,Z2429⟩,Z3446⟩,⟨⟨(R u90 Z482 90),(R Z4960 u78 78),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1695 65),(R Z5631 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,(R (R Z7479 u44 44) u108 108),Z2645,Z2645⟩,Z3737⟩,⟨⟨Z705,(R (R (R Z5114 u20 20) u84 84) u93 93),Z705,Z705⟩,⟨Z1902,Z5851,Z1902,Z1902⟩,⟨Z2853,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2853,Z2853⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5231 u86 86) u93 93),Z1082,Z1082⟩,⟨Z2136,(R Z7058 u28 28),Z2136,Z2136⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4836 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,Z5471,Z1377,Z1377⟩,⟨Z2450,Z7285,Z2450,Z2450⟩,Z3505⟩,⟨⟨Z532,(R Z5033 u78 78),Z532,Z532⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨Z2666,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2666,Z2666⟩,Z3858⟩,⟨⟨(R u71 Z746 71),(R (R Z5143 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u54 Z1940 54),(R Z6738 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2874,(R (R Z7793 u44 44) u108 108),Z2874,Z2874⟩,(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z4716,Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z5261 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,(R (R Z7163 u44 44) u108 108),Z2226,Z2226⟩,Z3321⟩,⟨⟨(R u71 Z364 71),Z4891,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1436 90),Z5507,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2507,Z7341,Z2507,Z2507⟩,Z3611⟩,⟨⟨Z574,(R (R (R Z5063 u20 20) u84 84) u86 86),Z574,Z574⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2719,Z7671,Z2719,Z2719⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5160 u20 20) u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1996 7),(R (R Z6852 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7849 u44 44) u108 108),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R (R Z4186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4750 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,(R Z5283 u86 86),Z1206,Z1206⟩,⟨Z2332,Z7204,Z2332,Z2332⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R Z4922 u78 78) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,(R Z5581 u93 93),Z1598,Z1598⟩,⟨Z2590,Z7436,Z2590,Z2590⟩,Z3663⟩,⟨⟨Z603,(R (R Z5096 u20 20) u84 84),Z603,Z603⟩,⟨(R u100 Z1857 100),Z5812,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7714 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4020⟩,⟨⟨(R u65 Z854 65),(R (R Z5179 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u36 36),(R Z6922 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2962 121),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4420 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5218 u86 86),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z6992 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z318 71),(R Z4778 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5309 u86 86),Z1341,Z1341⟩,⟨Z2433,Z7257,Z2433,Z2433⟩,Z3454⟩,⟨⟨Z503,(R (R Z4973 u78 78) u93 93),Z503,Z503⟩,⟨(R u65 Z1703 65),(R Z5636 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z7488,Z2652,Z2652⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1911,Z5860,Z1911,Z1911⟩,⟨Z2857,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2857,Z2857⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4646,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1092 54),(R (R Z5236 u86 86) u96 96),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7073,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5478,Z1384,Z1384⟩,⟨Z2454,(R (R Z7289 u44 44) u108 108),Z2454,Z2454⟩,Z3545⟩,⟨⟨Z541,(R Z5041 u78 78),Z541,Z541⟩,⟨(R u100 Z1752 100),Z5729,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2677,Z7604,Z2677,Z2677⟩,Z3863⟩,⟨⟨Z758,(R (R Z5147 u20 20) u84 84),Z758,Z758⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6769 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2878,Z7821,Z2878,Z2878⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5266 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,Z7170,Z2234,Z2234⟩,Z3337⟩,⟨⟨(R u71 Z368 71),Z4901,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5519 u93 93) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨Z580,(R (R (R Z5067 u20 20) u84 84) u86 86),Z580,Z580⟩,⟨(R u100 Z1794 100),Z5776,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2735,(R (R Z7683 u44 44) u108 108),Z2735,Z2735⟩,(R Z3976 u78 78)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5166 u20 20) u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2930 u118 118) u128 128),(R Z4223 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5288 u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7233,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R u65 Z430 65),(R (R Z4927 u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5604 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7442,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3691⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5100 u20 20) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5817,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z7727 u44 44) u108 108),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4038⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5183 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u100 Z2061 100),Z6930,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3019 57),Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4382 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z5188 u20 20) u84 84),Z935,Z935⟩,⟨(R u100 Z2069 100),Z6950,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3030 57)⟩,⟨⟨Z267,(R (R Z4761 u20 20) u84 84),Z267,Z267⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5295 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2401,Z7239,Z2401,Z2401⟩,Z3424⟩,⟨⟨Z453,(R (R Z4932 u78 78) u86 86),Z453,Z453⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5617 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2619,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2619,Z2619⟩,Z3713⟩,⟨⟨Z653,(R (R (R Z5106 u20 20) u84 84) u93 93),Z653,Z653⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨Z2825,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2825,Z2825⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),(R (R Z5224 u86 86) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),Z7007,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071⟩,⟨⟨(R u71 Z324 71),Z4812,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),(R Z5425 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2440,Z7263,Z2440,Z2440⟩,Z3473⟩,⟨⟨Z518,(R (R Z4987 u78 78) u96 96),Z518,Z518⟩,⟨Z1732,(R Z5641 u96 96),Z1732,Z1732⟩,⟨Z2659,(R (R Z7518 u44 44) u108 108),Z2659,Z2659⟩,Z3823⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1922,Z5869,Z1922,Z1922⟩,⟨Z2863,Z7780,Z2863,Z2863⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R Z5243 u86 86) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7114 u44 44) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7303 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3574⟩,⟨⟨Z547,(R Z5052 u78 78),Z547,Z547⟩,⟨Z1757,Z5739,Z1757,Z1757⟩,⟨(R u100 Z2698 100),(R (R Z7639 u44 44) u108 108),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3880⟩,⟨⟨Z772,(R (R Z5152 u20 20) u84 84),Z772,Z772⟩,⟨(R u7 Z1981 7),(R (R Z6814 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R (R Z7829 u44 44) u108 108),Z2888,Z2888⟩,(R (R Z4177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4741 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1184,(R Z5274 u86 86),Z1184,Z1184⟩,⟨(R Z2240 u108 108),(R (R Z7184 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3353⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,(R Z5558 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R (R Z7407 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨Z593,(R (R (R Z5072 u20 20) u84 84) u86 86),Z593,Z593⟩,⟨(R u100 Z1845 100),Z5790,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2764,(R Z7695 u28 28),Z2764,Z2764⟩,Z3990⟩,⟨⟨(R u65 Z840 65),(R (R Z5172 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2021 71),Z6906,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57),(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4399 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5209 u86 86) u96 96),Z958,Z958⟩,⟨(R u100 Z2073 100),Z6976,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4765 u20 20) u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5300 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2413,Z7247,Z2413,Z2413⟩,Z3430⟩,⟨⟨(R u90 Z476 90),(R (R Z4936 u78 78) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1689 65),(R Z5624 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,(R (R Z7457 u44 44) u108 108),Z2640,Z2640⟩,Z3722⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5111 u20 20) u84 84) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1898,Z5840,Z1898,Z1898⟩,⟨Z2836,(R Z7752 u28 28),Z2836,Z2836⟩,(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨Z35,Z4586,Z35,Z35⟩,⟨Z1077,(R (R Z5228 u86 86) u93 93),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z7043 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4829 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,(R Z5438 u96 96),Z1373,Z1373⟩,⟨Z2446,(R (R Z7279 u44 44) u108 108),Z2446,Z2446⟩,Z3498⟩,⟨⟨Z525,(R Z5007 u78 78),Z525,Z525⟩,⟨(R u100 Z1741 100),(R Z5650 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2663,(R (R Z7562 u44 44) u108 108),Z2663,Z2663⟩,Z3837⟩,⟨⟨(R u71 Z740 71),(R (R Z5140 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1928,Z6717,Z1928,Z1928⟩,⟨Z2869,Z7789,Z2869,Z2869⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5258 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u44 44),(R (R Z7141 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z361 71),Z4885,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1423 90),Z5500,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7322 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3591⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1779,Z5747,Z1779,Z1779⟩,⟨(R u100 Z2706 100),(R Z7650 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3885⟩,⟨⟨Z783,(R (R Z5157 u20 20) u84 84),Z783,Z783⟩,⟨(R u7 Z1990 7),(R Z6839 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,(R (R Z7843 u44 44) u108 108),Z2911,Z2911⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4745 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1202,(R Z5279 u86 86),Z1202,Z1202⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7198 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z5575 u93 93),Z1566,Z1566⟩,⟨Z2560,Z7429,Z2560,Z2560⟩,Z3647⟩,⟨⟨(R Z597 u108 108),(R (R Z5092 u20 20) u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u100 Z1851 100),Z5799,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7703,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4008⟩,⟨⟨(R u65 Z849 65),(R (R Z5176 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,Z6918,Z2044,Z2044⟩,(R u121 Z2956 121),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4414 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5214 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2080,(R (R Z6988 u44 44) u108 108),Z2080,Z2080⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z309 7),(R Z4773 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 Z1328 90),(R Z5304 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2430,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2430,Z2430⟩,Z3449⟩,⟨⟨(R u90 Z486 90),(R Z4963 u78 78),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1698 65),(R Z5632 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R (R Z7483 u44 44) u108 108),Z2646,Z2646⟩,Z3739⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1903,Z5854,Z1903,Z1903⟩,⟨Z2854,(R Z7761 u28 28),Z2854,Z2854⟩,(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1083 54),(R (R Z5232 u86 86) u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7059,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4837 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,Z5472,Z1378,Z1378⟩,⟨Z2451,Z7286,Z2451,Z2451⟩,Z3506⟩,⟨⟨Z535,(R Z5036 u78 78),Z535,Z535⟩,⟨(R u100 Z1749 100),Z5718,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2667,Z7598,Z2667,Z2667⟩,Z3859⟩,⟨⟨(R u71 Z748 71),(R (R Z5144 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1951,(R (R Z6744 u44 44) u108 108),Z1951,Z1951⟩,⟨Z2875,Z7796,Z2875,Z2875⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5262 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2228,(R (R Z7167 u44 44) u108 108),Z2228,Z2228⟩,Z3326⟩,⟨⟨(R u71 Z365 71),Z4892,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5512 u93 93) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2509 57),Z7344,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z575,(R (R (R Z5064 u20 20) u84 84) u86 86),Z575,Z575⟩,⟨(R Z1790 u36 36),Z5759,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u54 Z2720 54),(R (R Z7674 u44 44) u108 108),(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z3918 u93 93)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5162 u20 20) u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1997 7),(R (R Z6878 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7850 u44 44) u108 108),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5284 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2334,(R (R Z7223 u44 44) u108 108),Z2334,Z2334⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5583 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2596,Z7437,Z2596,Z2596⟩,Z3670⟩,⟨⟨Z609,(R (R Z5097 u20 20) u84 84),Z609,Z609⟩,⟨(R u100 Z1860 100),Z5813,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7719 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4026⟩,⟨⟨(R u65 Z856 65),(R (R Z5180 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2057 100),Z6923,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2963 121),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4440 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5219 u86 86),Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z319 71),(R Z4781 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5310 u86 86),Z1358,Z1358⟩,⟨Z2434,Z7259,Z2434,Z2434⟩,Z3456⟩,⟨⟨Z509,(R (R Z4976 u78 78) u93 93),Z509,Z509⟩,⟨(R u65 Z1704 65),(R Z5637 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z7503,Z2655,Z2655⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1914,Z5863,Z1914,Z1914⟩,⟨Z2858,(R Z7768 u28 28),Z2858,Z2858⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z5239 u86 86) u96 96),Z1129,Z1129⟩,⟨Z2171,(R (R Z7078 u44 44) u108 108),Z2171,Z2171⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4867,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,Z5480,Z1386,Z1386⟩,⟨Z2463,Z7290,Z2463,Z2463⟩,Z3547⟩,⟨⟨Z543,(R Z5043 u78 78),Z543,Z543⟩,⟨(R u100 Z1753 100),Z5730,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2693,(R (R Z7627 u44 44) u108 108),Z2693,Z2693⟩,Z3864⟩,⟨⟨Z761,(R (R Z5148 u20 20) u84 84),Z761,Z761⟩,⟨(R Z1973 u118 118),(R Z6783 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2879 54),Z7822,(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4733 u20 20) u78 78) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5267 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2236 u108 108),Z7172,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3339⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5538 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z7359 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨Z583,(R (R (R Z5068 u20 20) u84 84) u86 86),Z583,Z583⟩,⟨(R u100 Z1797 100),Z5777,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2745 u61 61),(R (R Z7684 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z5168 u20 20) u84 84),Z811,Z811⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2939 57),(R Z4231 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4757 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5289 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7234 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R u65 Z431 65),(R (R Z4928 u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u96 96),(R Z5606 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2610 u122 122),Z7443,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩,⟨⟨(R Z647 u78 78),(R (R Z5101 u20 20) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1867 100),Z5820,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z7728 u44 44) u108 108),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4042⟩,⟨⟨(R u90 Z899 90),(R (R Z5184 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z2062 100),(R Z6936 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z3020 57),Z4362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25257 ok25257)
