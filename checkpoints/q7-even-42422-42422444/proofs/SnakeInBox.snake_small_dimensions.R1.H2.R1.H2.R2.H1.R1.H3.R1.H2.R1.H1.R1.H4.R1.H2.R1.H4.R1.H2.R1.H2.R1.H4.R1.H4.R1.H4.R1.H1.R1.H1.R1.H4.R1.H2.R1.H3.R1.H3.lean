import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s35842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 1044957171689521246) (lf 57349)) (node (lf 10625473221738958618640) (lf 125352379449355) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 94566456623148) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 116556689047636) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 810733698323546123) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 954846692342661144) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 1035926877187604532) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 1053968764695822438) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 837755300114546716) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 100063611977782) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 1044936278686892054) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 14362001419) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322647) (lf 7896044227642150830124) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 128657088397396) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522871) (lf 8781532975879558823974) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597573) (lf 3408241) (lf 8560199086184591867974) (lf 1597573)) (node (lf 11476967587) (lf 85772107743256) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 837768493180338228) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 8486484176279750525014) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 85770967646236) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230564) (lf 83570400690200) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114362968211596) (lf 1053941277307781172) (lf 114362968211596) (lf 114362968211596)) (node (lf 1076488969238724782) (lf 936849886690279432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537345171) (lf 98965107228724) (lf 10537345171) (lf 10537345171)) (node (lf 1369121227842879504) (lf 918820092333621276) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 126456320278586) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 999900282681540634) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 15704342539) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515673) (lf 11543642156) (lf 1515673) (lf 1515673)) (node (lf 69825498701911) (lf 14630649946) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 972878685991010346) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 7896017195049270280216) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 7822338320538517733428) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 1053962166686449754) (lf 1908841) (lf 1908841))) (node (node (lf 1187975) (lf 954857688331354156) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 7822194192156302082076) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 119858981978166) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7969732107153134878732) (lf 679987) (lf 679987))) (node (node (lf 810733705035399300) (lf 100064618856502) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12282405043) (lf 1035913683719208988) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 963872583295090746) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326231) (lf 8191327234213792120864) (lf 3326231) (lf 3326231))) (node (node (lf 1946378253) (lf 112159515148364) (lf 1946378253) (lf 1946378253)) (node (lf 434221) (lf 954857687056285740) (lf 434221) (lf 434221)) (node (lf 122609909481630) (lf 15436021862) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260753) (lf 7969930285327948841008) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 837753102903230488) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 116558433779736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 954862085505450036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 119855224062042) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 94567060668460) (lf 2214731789) (lf 2214731789)) (node (lf 3288702989) (lf 8486313007608072929308) (lf 3288702989) (lf 3288702989)) (node (lf 14027423888) (lf 954863184077553718) (lf 14027423888) (lf 14027423888)) (node (lf 8523800631) (lf 1044936278015803404) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 1053944574500093963) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 810742498443296812) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 102263038017594) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 7969903257133114802212) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 117655797940235) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1053936877919010860) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 8043744303011894837332) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 972886383511928902) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548869) (lf 3359079) (lf 8560181067388035842110) (lf 548869)) (node (lf 10805829789) (lf 128650914381835) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 7527091336166825705524) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 1026937271326900308) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 15637880999) (lf 8486466127796380549144) (lf 15637880999) (lf 15637880999)) (node (lf 1495239061920104460) (lf 98964503003188) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574767) (lf 128650914431082) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 116558702215196) (lf 7449600047) (lf 7449600047)) (node (lf 186922882998354) (lf 1035927978309894198) (lf 186922882998354) (lf 186922882998354)) (node (lf 3350935) (lf 8191246163922941165590) (lf 3350935) (lf 3350935))) (node (node (lf 10805780617) (lf 1106016) (lf 10805780617) (lf 10805780617)) (node (lf 9076626847213796245654) (lf 8633913990591875072044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 119861129461846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211583) (lf 8191291208715307974694) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3506545) (lf 8781695123058330501190) (lf 1597575)) (node (lf 12013854883) (lf 702645112269930520) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 837768495193604148) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526567) (lf 1026938369496318038) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 85770362912779) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936280432214152) (lf 1026904285978066968) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6376005711) (lf 102266795671606) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 1071957875511640072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295474323) (lf 12214919222) (lf 14295474323) (lf 14295474323)) (node (lf 11879702701) (lf 918820093407363100) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 12483280954) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326221) (lf 8781587012478017601562) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 983047) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 8043699245025388494892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364451415) (lf 15435874400) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 8560226092389193351210) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 8486313005409049673752) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 8486421107193269551156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 8486529214475047567450) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302667) (lf 981879286095626284) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 8633850931400998748188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 128655075131446) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519223940) (lf 918836587625283642) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12550856883) (lf 85769960947740) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 981886980865081402) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195163) (lf 828755800930730020) (lf 3195163) (lf 3195163))) (node (node (lf 10537361549) (lf 1053958868151468039) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 8634040091381441675308) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 15704506474) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391829) (lf 8781623053369664536624) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 981868290710913048) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 125354526933016) (lf 11745419427) (lf 11745419427)) (node (lf 129207314784459) (lf 8634040095779488186420) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 125352379449440) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 94566456066059) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 6863008536317934354460) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 963870383332311094) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7969903243938975268876) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 102263910498362) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 100067101294636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438565912) (lf 13690994764) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 1053962166686400523) (lf 12819112095) (lf 12819112095)) (node (lf 1564849) (lf 8486529189186280128556) (lf 1564849) (lf 1564849)) (node (lf 15504007331) (lf 8634040113371674230868) (lf 15504007331) (lf 15504007331)) (node (lf 3162463) (lf 936859785516154954) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 8781623061066245931070) (lf 286739)) (node (lf 10805813393) (lf 8053981195) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 8633895980591412068404) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1035944470984310868) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 918820090991050759) (lf 1155085) (lf 1155085)) (node (lf 15637815461) (lf 8486484142194890063896) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082829) (lf 1026919679140855860) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 8191029983444245594120) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269907) (lf 98963563118599) (lf 1269907) (lf 1269907)) (node (lf 11745452199) (lf 125354795368476) (lf 11745452199) (lf 11745452199)) (node (lf 14564368595) (lf 100064014762038) (lf 14564368595) (lf 14564368595)) (node (lf 3383707) (lf 8781695096670051434518) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 15301927012) (lf 14564139161) (lf 14564139161)) (node (lf 12416639157) (lf 112161729380396) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 128657222615126) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326271) (lf 8560262118987189125158) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1335443) (lf 3506547) (lf 8191327260602071187536) (lf 1335443)) (node (lf 8338730055520019054755) (lf 7822194189957278826520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 119858847760436) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 819749699509993516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 83570937692184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8412553067204515938358) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662138928) (lf 8781559980984648679432) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14295474329) (lf 981884780365135879) (lf 14295474329) (lf 14295474329)) (node (lf 11879686289) (lf 8412679153700431380508) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 8633995063081749282874) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260687) (lf 7674593220167616217120) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 1138814) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 918828890439909420) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 1032288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260747) (lf 936849889374634032) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 810731504266543128) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 918833288486420532) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 1026940570264436826) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433735) (lf 1026915282369413164) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 6862999529118679597084) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 7822338321638029361206) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 7969786150348663422988) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 30238650343447) (lf 963872580610506763) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 98967589650476) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 102262098362426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 8560081973902582349860) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 116556286296075) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 981879283209945132) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457250336) (lf 8486457149184428113996) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359063) (lf 999903583229689918) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 83571944390680) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 10201530392) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 981883681256456244) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 8053981280) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436219409) (lf 837768496066019380) (lf 5436219409) (lf 5436219409)) (node (lf 95119165653132) (lf 102265050841116) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430150867) (lf 8486484158687564480566) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 8560262104693537964044) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1253401) (lf 13690830855) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 8043600165833586163756) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647448) (lf 13691125836) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211569) (lf 891813892429758502) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 125351037239307) (lf 14966579355) (lf 14966579355)) (node (lf 1450145) (lf 1026915281496997932) (lf 1450145) (lf 1450145)) (node (lf 1876069) (lf 8634058127770183745620) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 1071967774337515594) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7969930296323065118788) (lf 1106053)) (node (lf 2617548835) (lf 8456699915) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910645915652) (lf 102266661453876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777123) (lf 116556286525524) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637881009) (lf 981868290106933272) (lf 15637881009) (lf 15637881009)) (node (lf 936861435992506508) (lf 1035926878395613236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 828753600028393480) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013723795) (lf 98965107179572) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 10469965852) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 117660227125306) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 828759098794573850) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 15435874315) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 11543511084) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 14630518874) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195205) (lf 7969786166841337839658) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3424633) (lf 8560289168072744091736) (lf 1089541)) (node (lf 55528357404677) (lf 8486276976612030644248) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 128654940913716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 117656200806486) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647199) (lf 11543085067) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 6715389547731715719196) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 837769594705231926) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 8781695088973470040072) (lf 974931) (lf 974931))) (node (node (lf 12147990661) (lf 100064618807350) (lf 12147990661) (lf 12147990661)) (node (lf 3959857203) (lf 8634103132980131954716) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 8043744288718243676218) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 972878685319921696) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 1053954470104891403) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 8412670155297269645356) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610177982670) (lf 15301804132) (lf 122610177982670) (lf 122610177982670)) (node (lf 3457357) (lf 1071957878195994672) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 774702708119928856) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 8412553050711841521688) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 8412670159695316156468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 1053962167089184858) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 94565516541959) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 7896017197248293535772) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755344) (lf 918834387998048310) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121147479) (lf 909828289194442764) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 102263910301754) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347856932) (lf 810742497369554988) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106603545) (lf 1035930176393625658) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326241) (lf 1044936279626416164) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 117656804655190) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 981879284283686956) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 8634058123372137234508) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 936856486981271620) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10268778629) (lf 774704906874748956) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 8412670144302153367576) (lf 11879637157) (lf 11879637157)) (node (lf 8634058123378647646346) (lf 981883682330198068) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1053967665184194660) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 918833285130780679) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 837755299040804892) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 981884782781349942) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 828752501456273430) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233353) (lf 14228185172) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 819749698637578284) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 119860995244116) (lf 1794139) (lf 1794139)) (node (lf 3473717) (lf 999900283486847014) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 9060728928) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1053936878321745964) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 1035944469373648980) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473761) (lf 1071971072872398928) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 1071978769453793374) (lf 90117)) (node (lf 87046200935750735069642768) (lf 125352782102539) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 94566456688684) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 8486529211176512684116) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 221195) (lf 819740903148535836) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 8043744270026546003992) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 1053941275965521972) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 126451891175526) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027071633) (lf 963869282075574283) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 837755300651417628) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 100064014630966) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3187075) (lf 1071957876451164182) (lf 3187075) (lf 3187075))) (node (node (lf 14563877015) (lf 14630838362) (lf 14563877015) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 837764095133827116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 14227996756) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391803) (lf 8560181054193896308774) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3441009) (lf 8560226107782356140102) (lf 1138823)) (node (lf 12013838499) (lf 7526974227183351070744) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 8486340042399976734772) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 8634058128869695373398) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 85769960259595) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044931881714614408) (lf 83571340214296) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695823) (lf 98964100481076) (lf 1695823) (lf 1695823)) (node (lf 131407344681134) (lf 972878683709308936) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12147957907) (lf 98964502642699) (lf 12147957907) (lf 12147957907)) (node (lf 11216124826914795126800) (lf 8412634117704157593628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 128655343566906) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 1044936278955327514) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 15704612970) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 11543707692) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 14630715482) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227975) (lf 999900283755282474) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 8043591147639215128600) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 7896125296833490157620) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 119854284406874) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 981879282806915079) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 7895981168451274506268) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 12214599734) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 8560027917512914272268) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954848893111255172) (lf 100064014286859) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12550840499) (lf 1035913684658733084) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 981886979791339578) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 8781695102167609573408) (lf 3408153) (lf 3408153))) (node (node (lf 2214830093) (lf 112158642372619) (lf 2214830093) (lf 2214830093)) (node (lf 434205) (lf 954857687458938924) (lf 434205) (lf 434205)) (node (lf 1004422578034032798) (lf 15436071014) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293521) (lf 8560226095687728234544) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 10201653272) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 117657945423896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 8043744285419708792884) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 119855224127578) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 94566053412875) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 810733702350274588) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 954863184614424630) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1071957875780075532) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 1053944576715079738) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 810742498980167724) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 116561923440716) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260711) (lf 7969930278730879074340) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 117656804900950) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 94565516967980) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 963886874932985940) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 999907981276201030) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548871) (lf 3424615) (lf 7969903271426765963326) (lf 548871)) (node (lf 10805829785) (lf 128652189565034) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 7896026217641687826484) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 1026937271729553492) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1269899) (lf 10470088732) (lf 1269899) (lf 1269899)) (node (lf 15637733513) (lf 963853891597418520) (lf 15637733513) (lf 15637733513)) (node (lf 1495237412451287052) (lf 8486529193584326639668) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 128651317149802) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 117658213859356) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647172) (lf 1053942375879884854) (lf 186922681647172) (lf 186922681647172)) (node (lf 3482023) (lf 7969930271034297679894) (lf 3482023) (lf 3482023))) (node (node (lf 12416458905) (lf 786443) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 837764096207568940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 14362083414) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 8560226090190170095654) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3359091) (lf 8560226109981379395658) (lf 1204363)) (node (lf 15235080355) (lf 6641602569237720039448) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 112162266251316) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 1035945568885276758) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 85771236130844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 1026904286380720152) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 7527109351664846848054) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 8781532959386884407304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295670931) (lf 12214255627) (lf 14295670931) (lf 14295670931)) (node (lf 1450159) (lf 918820094346887196) (lf 1450159) (lf 1450159)) (node (lf 119311441748167) (lf 7822338323837052616762) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 8191327230915257237530) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 1106040) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 8633995055385167888428) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 15704342624) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162443) (lf 8781650071668893925418) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 8633886957998994522136) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 8633995059783214399540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 8634103167064992415834) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433739) (lf 94564442800139) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 774704905331245084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 12214730806) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 7969759128750899150860) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519273092) (lf 918836583665713163) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12282388643) (lf 85770363600924) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 981886981401952314) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244315) (lf 7969759141945038684196) (lf 3244315) (lf 3244315))) (node (node (lf 10805813389) (lf 1053958868151468043) (lf 10805813389) (lf 10805813389)) (node (lf 69823216705591) (lf 963864885774172204) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 983152) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424597) (lf 8781695110963702595632) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 83571944194072) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 126454038577176) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 963869283820683316) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 125352782102624) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 819754097288069172) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 100066027552796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 963870384271835190) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 7969930265536739541004) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 102263642112058) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091763) (lf 7527091331768779194412) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441764505) (lf 125358016593996) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 119855828107354) (lf 14966595743) (lf 14966595743)) (node (lf 1564833) (lf 8634103141776224976940) (lf 1564833) (lf 1564833)) (node (lf 15772442819) (lf 963886876006727764) (lf 15772442819) (lf 15772442819)) (node (lf 3244383) (lf 972888582535184458) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 7674737355146901635140) (lf 548883)) (node (lf 10805780625) (lf 9329115248) (lf 10805780625) (lf 10805780625)) (node (lf 55531042086981) (lf 819754095744565300) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1053958868554301524) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 8634058094784834912280) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1026919679543509044) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 828750301493461000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1466515) (lf 98965107114036) (lf 1466515) (lf 1466515)) (node (lf 12819226795) (lf 126454307012636) (lf 12819226795) (lf 12819226795)) (node (lf 14295916741) (lf 100064014827574) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 828750302701420570) (lf 3178761) (lf 3178761))) (node (node (lf 119307817394313) (lf 15301640203) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107974297) (lf 116559775957036) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489244826) (lf 14362214486) (lf 122060489244826) (lf 122060489244826)) (node (lf 3350935) (lf 8781695105466144456742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8560262142076933308496) (lf 1597587)) (node (lf 1351717) (lf 8043555118842196099096) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 12080382004) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1026938371241181270) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 837764092583575563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 83571340345368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8486340043499488362550) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 8781587002582412951560) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147957893) (lf 1026920777309929483) (lf 12147957893) (lf 12147957893)) (node (lf 1450129) (lf 8634040082585348653084) (lf 1450129) (lf 1450129)) (node (lf 122610110881943) (lf 954865382027067450) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 828755800662294560) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 1026932871938015243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 7896161321232462676012) (lf 104466155454634) (lf 104466155454634)) (node (lf 105785658228184424395685918) (lf 126459138850916) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342667) (lf 972878686393663536) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 7822239225953552613400) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 7896161325630509187124) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638249700) (lf 1035947768579670106) (lf 15638249700) (lf 15638249700))) (node (node (lf 1695879) (lf 1053936877918584839) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 98966515908636) (lf 3288703019) (lf 3288703019)) (node (lf 12396644407632502292496) (lf 7896125297933001785398) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 8560081960708442816524) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 981886982408585274) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 7527082324569524437036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 102263037886522) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 855785095276511268) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 116557293273172) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 8412697176895033917484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401054597152) (lf 8634031101774372962380) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408215) (lf 1044939579503476798) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 83570936971275) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503646887) (lf 10201579544) (lf 15503646887) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 8412697181293080428596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857655943338) (lf 8456634464) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9731940489) (lf 12080701492) (lf 9731940489) (lf 9731940489)) (node (lf 96768634421388) (lf 7527109337371195686940) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 8634058111277509328950) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161176) (lf 8781695091172493295628) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 13691314252) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 8412535047308448284716) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374647448) (lf 13691191372) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244337) (lf 909828290939273254) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 128649974775819) (lf 12819095703) (lf 12819095703)) (node (lf 104465954111648) (lf 1035922479812231212) (lf 104465954111648) (lf 104465954111648)) (node (lf 55531981545509) (lf 981901274516242516) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375457) (lf 972891881070067792) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 8191327254005001420868) (lf 1138821)) (node (lf 2885984291) (lf 9329164408) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 7527109350565335220276) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 116556689178708) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017453136398098442) (lf 1053928081825431559) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637815433) (lf 1026904284635856920) (lf 15637815433) (lf 15637815433)) (node (lf 936861435992506508) (lf 1035926878798266420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994799) (lf 8191102041038283653128) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161207443) (lf 98964099989515) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 10470015004) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 119859250413626) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 909828290133966874) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 15436177510) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515701) (lf 125355869110316) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 125358956118106) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 8560081977201117233194) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3449251) (lf 8781695132953935151192) (lf 872488965)) (node (lf 55528894275589) (lf 8633850929201975492632) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504854511622) (lf 12080513076) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076843046387410583718) (lf 117656200872022) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647215) (lf 11543863340) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 6862963500321660567580) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 112162400469046) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899))) (node (node (lf 14295474309) (lf 100063611633675) (lf 14295474309) (lf 14295474309)) (node (lf 3557187619) (lf 1026906484464451612) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631495) (lf 963872581281824826) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 999900283084193824) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 112159515082828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 483381) (lf 8486457131592242069548) (lf 483381) (lf 483381)) (node (lf 1004422578034032798) (lf 15301853284) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178833) (lf 7969885249331675054128) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 810731504870522904) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 837753101091291160) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 8634031088580233429044) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 1053962167626055770) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7600842271574581133446) (lf 94567060602924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020251149) (lf 8043591149838238384156) (lf 3020251149) (lf 3020251149)) (node (lf 14027440332) (lf 954863183003811894) (lf 14027440332) (lf 14027440332)) (node (lf 8121147447) (lf 936849886958714892) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279848181766) (lf 1026922976333217803) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170917) (lf 8412526040109193527340) (lf 12148170917) (lf 12148170917)) (node (lf 66526963769431) (lf 1053944574903140410) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 1035945571099918422) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 981879284820557868) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 981896876469731404) (lf 7181492323) (lf 7181492323)) (node (lf 3227993) (lf 972885284000301124) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10268844169) (lf 774704900767711243) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 8486457120597125791768) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478159274122) (lf 981883682867068980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 1053967665586847844) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 918833285130780683) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 8412553052910864777244) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1035927976699232310) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 828753600967917590) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261056276323049494) (lf 14228217940) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 100617327796375) (lf 102266124582956) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 14227865684) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522869) (lf 1044936279760633894) (lf 3522869) (lf 3522869))) (node (node (lf 53328528793625) (lf 8456503307) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 1053936878858616876) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1053958868151566420) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 999917876880851032) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 1071984267011932264) (lf 155653)) (node (lf 10625756950164884652048) (lf 126452897874022) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 6863008549512073887796) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 8634103163766457532500) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 352267) (lf 837755296490422279) (lf 352267) (lf 352267)) (node (lf 15637815463) (lf 963853889584152600) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 98963563479092) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 126452293828710) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027202705) (lf 981883683873701940) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 837755301054070812) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1026920778652483638) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 8191210135125922136086) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 14630871130) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925158) (lf 8412553061706957799468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 14228062292) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473723) (lf 8781541983078813581350) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3457393) (lf 8191327255104513048646) (lf 1204359)) (node (lf 15235063971) (lf 8486204919017992585240) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 837768494254080052) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 981902374027870294) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 85770362912775) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279761125512) (lf 8486529178191163850776) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465227) (lf 98964503134260) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 999900281473581064) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295441555) (lf 837769595577647158) (lf 14295441555) (lf 14295441555)) (node (lf 1369155862660497424) (lf 8486421093999130017820) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151126) (lf 12483166266) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 1071957876719599642) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 1106032) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341787) (lf 11543756844) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701855) (lf 14630764634) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260743) (lf 1044936280029069354) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 810731502253277208) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 8043699249423435006004) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 119854821277786) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 981879285827190828) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 8412490002516081475612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 125356540198966) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 828753600296828940) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519273106) (lf 12483354682) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12148170915) (lf 1053928082765594652) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 8412697184591615311930) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522841) (lf 828753601907441700) (lf 3522841) (lf 3522841))) (node (node (lf 10805813403) (lf 963886877550231636) (lf 10805813403) (lf 10805813403)) (node (lf 368669) (lf 8043744281021662281772) (lf 368669) (lf 368669)) (node (lf 53332690018385) (lf 15704391786) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 8191327243009885143088) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 10201686040) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 119856968712216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 963869282746941492) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 1035953265466703968) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957261) (lf 94567329103916) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 810733702887145500) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 954863185017077814) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7969849200743446724620) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 102263910432826) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 810742499382820908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 117661435084876) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 8191327236412815376420) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 1035947770123173978) (lf 10805829787) (lf 10805829787)) (node (lf 1564857) (lf 94566053838892) (lf 1564857) (lf 1564857)) (node (lf 15772475619) (lf 8412679184486756958292) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 1044943977549987910) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 7969930293024530235454) (lf 155659)) (node (lf 88521223381137) (lf 128651317035019) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235375299) (lf 8043600170231632674868) (lf 15235375299) (lf 15235375299)) (node (lf 127558718357668) (lf 8634112170965712289876) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1400971) (lf 10469212171) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 981868288093667352) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920055308) (lf 8634103146174271488052) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076833839) (lf 8456700016) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 1053941275965161479) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 119857237147676) (lf 11879702695) (lf 11879702695)) (node (lf 186922882998340) (lf 1053942376416755766) (lf 186922882998340) (lf 186922882998340)) (node (lf 3514795) (lf 8781587010278994346006) (lf 3514795) (lf 3514795))) (node (node (lf 14563942553) (lf 1138784) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 837764096744439852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 125358687682646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 8781587019075087368230) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3391859) (lf 8781587038866296668234) (lf 1335435)) (node (lf 12013887651) (lf 6862963498122637312024) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 116560312827956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 117655261151318) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 810742494416699403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 1053925883742339096) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 7822257256844736544822) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 8191246156226359771144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537345157) (lf 918834384642424839) (lf 10537345157) (lf 10537345157)) (node (lf 1450157) (lf 8412670146501176623132) (lf 1450157) (lf 1450157)) (node (lf 119311441748119) (lf 8043699252721969889338) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 828752502127362080) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 1138808) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 918828889500385324) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 917600) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195211) (lf 8781695107665167712298) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 810731503327019032) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575865442438) (lf 918833287546896436) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361844068098150) (lf 1026940569324912730) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695883) (lf 94567328907308) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 774704905868115996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 12214796342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 8191120057635816423436) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 954865381221548043) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 6715425585324827770924) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 981886981804605498) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277083) (lf 8560054952304818077732) (lf 3277083) (lf 3277083))) (node (node (lf 87971467575436) (lf 116557293158484) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823216672815) (lf 963864886311043116) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315920) (lf 1032304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473749) (lf 936853188446388286) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 128653061865496) (lf 15503515811) (lf 15503515811)) (node (lf 129206509461699) (lf 963869284357554228) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207851638955) (lf 126452293746784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 837768495797583924) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470564) (lf 7896026204447548293148) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586627) (lf 981884780768084022) (lf 6107586627) (lf 6107586627)) (node (lf 135805122822326) (lf 8560226075896518934540) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026202252887867526) (lf 102263037575179) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564376788) (lf 126457528238156) (lf 14564376788) (lf 14564376788)) (node (lf 3309867) (lf 855785095410728998) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 119854821228555) (lf 10671579287) (lf 10671579287)) (node (lf 1515697) (lf 1026915280557473836) (lf 1515697) (lf 1515697)) (node (lf 15772442787) (lf 981901273442500692) (lf 15772442787) (lf 15772442787)) (node (lf 3277151) (lf 999910180299456586) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 7674755369545411149892) (lf 548899)) (node (lf 725166411895472272) (lf 8456634379) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11953868503918561476612) (lf 819754096281436212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798918) (lf 1053958869091172436) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 963856091224653852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637880997) (lf 981868289167409176) (lf 15637880997) (lf 15637880997)) (node (lf 114912724033677) (lf 8634112153373526245428) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 828752500516749320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1728659) (lf 98963563118603) (lf 1728659) (lf 1728659)) (node (lf 16040452267) (lf 128653330300956) (lf 16040452267) (lf 16040452267)) (node (lf 14564368581) (lf 112162668904506) (lf 14564368581) (lf 14564368581)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576584) (lf 15301959780) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515703) (lf 117659287601196) (lf 1515703) (lf 1515703)) (node (lf 122060489179290) (lf 14362280022) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3375481) (lf 8560289163674697580624) (lf 1597603)) (node (lf 55528357404707) (lf 774702705234247704) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687883331) (lf 125356405981236) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 1035945570495938646) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 837764098019508268) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 83571340410904) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 8633913996089433210934) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792259289136) (lf 8191327221019652587528) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14295441541) (lf 1053942375476805639) (lf 14295441541) (lf 14295441541)) (node (lf 1466419) (lf 963856090620674076) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8634031091878768312378) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 7674638256163890004000) (lf 3326223) (lf 3326223))) (node (node (lf 8043492070650799079562) (lf 1026932874555457612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 8043735273822407524396) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245099727) (lf 128658162139236) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375437) (lf 999900284157935664) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1351813) (lf 1105931) (lf 1351813) (lf 1351813)) (node (lf 15369281669) (lf 819738703118647320) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 8043735278220454035508) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1035947769116541018) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 1053936877918584843) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 7527082315773431414812) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 8633995060882726027318) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523817079) (lf 855785093665898508) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 981886979388424203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 8486529196882861523002) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 972878685588357156) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 116557561708628) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 8486484153190006341676) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 954875278705459276) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 1071961177267748926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496369373188) (lf 83571944439832) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127005875298467) (lf 8043735262827291246616) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 8486484157588052852788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 8456700000) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715085) (lf 12080021515) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 981884781841825846) (lf 14295916739) (lf 14295916739)) (node (lf 206716307046488) (lf 828747003898052630) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233367) (lf 13690830859) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 819749697698054188) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376728) (lf 13691240524) (lf 14564376728) (lf 14564376728)) (node (lf 3309873) (lf 936849888703545382) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 9060679776) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1035922480349102124) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 981901275053113428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408225) (lf 999913478834339920) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 8560262135479863541828) (lf 1204357)) (node (lf 2886000675) (lf 6346382606463792283672) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 7822257255745224917044) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 116556689244244) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293082253) (lf 1053928083772227612) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880969) (lf 1035911484024815640) (lf 15637880969) (lf 15637880969)) (node (lf 114362968260748) (lf 1053941276368257076) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407344877774) (lf 8781397851398063046664) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013756563) (lf 98965375615028) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 7896125283639350624284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 12483035194) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 936849887898239002) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 15704342535) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 126455380754476) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 126458467762266) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 909828291207708714) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 8781695136252470034526) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 774702706844860440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 12080578612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1026940568519573594) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590002182) (lf 918828887084204043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 94568469331996) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 116560447045686) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 828747003226963980) (lf 811091) (lf 811091))) (node (node (lf 14295670941) (lf 100064887242806) (lf 14295670941) (lf 14295670941)) (node (lf 3557187603) (lf 1026906485001322524) (lf 3557187603) (lf 3557187603)) (node (lf 122609976631447) (lf 8412679170193105797178) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277079) (lf 1044936279357980704) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 112159246712908) (lf 1286173) (lf 1286173)) (node (lf 483373) (lf 8634031084182186917932) (lf 483373) (lf 483373)) (node (lf 122610177982622) (lf 128658296356966) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211601) (lf 8560181059691454447664) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 819738704125280280) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 837753101628162072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 954862084565925940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 1053962168028708954) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 94565516541963) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 810733701276532764) (lf 3288703013) (lf 3288703013)) (node (lf 114912791199888) (lf 8412670160794827784246) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523800679) (lf 972878683977744396) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 1026922978950807610) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622757) (lf 8486313016404165951532) (lf 12416622757) (lf 12416622757)) (node (lf 53332287348761) (lf 1053944575440011322) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162407) (lf 8781532974780047196196) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1053959967663112203) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 981879285223211052) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 1035940071327137868) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 1044942878038360132) (lf 3277145) (lf 3277145)))) (node (node (node (lf 684626317392527492) (lf 774704907143184412) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11208532105) (lf 8634031073187070640152) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 981883683269722164) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 125352782200932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456905) (lf 918833289358835764) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 8486340029205837201436) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1053942375477149750) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 972878684648833046) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805780631) (lf 14362001415) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 7527109346167288709164) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 125358553464916) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777241) (lf 1053967664244621323) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 1053936879261270060) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 116555749523540) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3514795) (lf 1044953873154637912) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 7969885257028256448574) (lf 286725)) (node (lf 10625756950164884619280) (lf 128651921129578) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 100067638165556) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 1026937270790029396) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 614411) (lf 837755301658050588) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 8412679151501408124952) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104516) (lf 98964100350004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574799) (lf 126452293894246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252833928) (lf 981883680853491723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 112160655638556) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 1026920779055136822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394327) (lf 786439) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651925142) (lf 8486340038001930223660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 14228111444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178813) (lf 8781559997477323096102) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1335431) (lf 3482023) (lf 8560262136579375169606) (lf 1335431)) (node (lf 11476983971) (lf 8633778871607937433624) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 837768494790950964) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 981902374564741206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 85770967695388) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230536) (lf 8634103130781108699160) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436465223) (lf 98964503199796) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 1044936277747367944) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12147990675) (lf 12214255623) (lf 12147990675) (lf 12147990675)) (node (lf 11879702701) (lf 8633995046589074866204) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 12483231802) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293453) (lf 7674728324857902694426) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 1138800) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 15301640288) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293511) (lf 8560181056392919564330) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 8412526029114077249560) (lf 125905692565667) (lf 125905692565667)) (node (lf 963883583311200390) (lf 918833286473154612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642343) (lf 119855223930970) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 8486276978811053899804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 126456051843126) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 954862087250788484) (lf 12483387450) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12148170899) (lf 1053928083168247836) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 8634058113476532584506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162395) (lf 8781397866791225835556) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 116557293027412) (lf 88521223397517) (lf 88521223397517)) (node (lf 1423169371576303644) (lf 8412679162496524402732) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 53332690018337) (lf 15704457322) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375445) (lf 8560262124484747264048) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 963853892201398296) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 10201333784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 8412679166894570913844) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 125351842578528) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 94567060717612) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 810733703289798684) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 963870382258569270) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 8560181039900245147660) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 102262634921995) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 6863008545114027376684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 119860458373196) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162411) (lf 8781623046772594769956) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 1053962168632688730) (lf 10805829783) (lf 10805829783)) (node (lf 12819243169) (lf 94566456492076) (lf 12819243169) (lf 12819243169)) (node (lf 15504007363) (lf 8486466160781729382484) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 1071965575314260038) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 8781587032269226901566) (lf 548875)) (node (lf 10805813401) (lf 9060679792) (lf 10805813401) (lf 10805813401)) (node (lf 8338874188302428700867) (lf 819754094670823476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1035944470044786772) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 10470121500) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 8412697165899917639704) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 1026919678603984948) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 828744803935240200) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237139) (lf 1053941275965161483) (lf 1237139) (lf 1237139)) (node (lf 16040468655) (lf 10469769244) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 1053942376819408950) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 8191327228716233981974) (lf 3547567) (lf 3547567))) (node (node (lf 14563877001) (lf 15301640199) (lf 14563877001) (lf 14563877001)) (node (lf 12416639157) (lf 837764097147093036) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 126458199326806) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 8191327237512327004198) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3424627) (lf 8781695125257353756746) (lf 1597579)) (node (lf 15235113123) (lf 94568200896536) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 117659824472116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 117655798022230) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 810742500255236140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 1053925884144992280) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 837769592691966006) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138960) (lf 8781541966586139164680) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12147990681) (lf 963870384875814966) (lf 12147990681) (lf 12147990681)) (node (lf 11879686289) (lf 8634031075386093895708) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 8486421110491804434490) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 828753601639006240) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 1106046) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 918828890037256236) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 983136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 855785096081817648) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155205) (lf 3441023) (lf 1155205) (lf 1155205)) (node (lf 15369347237) (lf 810731503863889944) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 918833288083767348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068098148) (lf 1026940569861783642) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1302663) (lf 1026915279751708683) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 774704906270769180) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 12214845494) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8560054939110678544396) (lf 1728691) (lf 1728691))) (node (node (lf 47830433718291) (lf 963872583899070522) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 6862999537914772619308) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1026922976333529146) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293467) (lf 7969786163542802956324) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 116557293224020) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 963864886713696300) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315872) (lf 1032312) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490133) (lf 972881985465417790) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 1053925884748972056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 10201464856) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 963869284760207412) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139978) (lf 128650377511008) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436088337) (lf 837768490630152203) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470540) (lf 819740902544556060) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107586579) (lf 8412697182392592056374) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264484952) (lf 8191327223218675843084) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7896026205551422750854) (lf 102263910547514) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 7896026213243641315372) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374647448) (lf 128656551526476) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178801) (lf 882806693175001126) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 119855828156506) (lf 12819095707) (lf 12819095707)) (node (lf 1515681) (lf 1026915281094344748) (lf 1515681) (lf 1515681)) (node (lf 8634112179769926238370) (lf 8412697198885266473044) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 1044946176573243466) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 8560199085085080240196) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9060728952) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 819754096684089396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798886) (lf 1053958869493825620) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 1026906483658555399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637717129) (lf 981868289704280088) (lf 15637717129) (lf 15637717129)) (node (lf 114362968260804) (lf 1035926877858742324) (lf 114362968260804) (lf 114362968260804)) (node (lf 110621361578709332567638062) (lf 8781388844198808289288) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 98965375549492) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 10469900316) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708356) (lf 116560715481146) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227913) (lf 828755800259641370) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 119858310889516) (lf 12416639129) (lf 12416639129)) (node (lf 120410617757850) (lf 14362329174) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178821) (lf 7674638261661448142890) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 8781695128555888640080) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8412490000317058220056) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 126455917625396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 117655798153302) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 11543830572) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 6641602571436743295004) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 837769593765707830) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 8781623031379431981064) (lf 974947) (lf 974947))) (node (node (lf 14295670937) (lf 1053942375476805643) (lf 14295670937) (lf 14295670937)) (node (lf 3691421747) (lf 1026906483659112476) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 954865383100809274) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 855785095008075808) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539944263818) (lf 1035940071326973959) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 954857685445673004) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245099679) (lf 15301738596) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391821) (lf 1044936280431722544) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1613957) (lf 774702707851493400) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 954862083492184116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 1035947769519194202) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 1053936880133685292) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 7822230220953321111580) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771728) (lf 918834387058524214) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 981886982677020730) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187621) (lf 8043591158634331406380) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 1026922977138868282) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 999900283352629284) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 981902375571374166) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 8634058105779951190060) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 954875279242330188) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 909834889216999492) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496839159814) (lf 774704900767711239) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8486322024707295297670) (lf 954846690329395224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 8634058110177997701172) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 1035953267077333092) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 12080734260) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 7896044218846057807900) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 981884782378696758) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 828750302432985110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346057) (lf 13691347020) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 819749698234925100) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564360344) (lf 117661971955796) (lf 14564360344) (lf 14564360344)) (node (lf 3391797) (lf 972878685722574886) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 8053850123) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 1035922480751755308) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 1026937269984690260) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440993) (lf 1044949475108126800) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 8781695121958818873412) (lf 1335429)) (node (lf 11208532131) (lf 6862891440528599253016) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 7896044232040197341236) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 8412697199984778100822) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479126669) (lf 1053928081825431563) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 1053925882802733080) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713499443340) (lf 1053941276905127988) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407344877742) (lf 855785093397463048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161240211) (lf 98964502642695) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8043699236229295472668) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 125356808634426) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 972878684917268506) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 15704580202) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 128654404042796) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 128657491050586) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 936849888971980842) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 98966247473176) (lf 11611185315) (lf 11611185315)) (node (lf 118211393151171) (lf 12080627764) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 1035947767908532314) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 954857684640038923) (lf 1187979) (lf 1187979)) (node (lf 102816082649251) (lf 7527046286976412385308) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 117659958689846) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 14295670917) (lf 100064014286855) (lf 14295670917) (lf 14295670917)) (node (lf 3959873587) (lf 1026906485403975708) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 8634040099078023069754) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 1071957877122252832) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 112158239719435) (lf 18143888236557) (lf 18143888236557)) (node (lf 483357) (lf 954857686519414828) (lf 483357) (lf 483357)) (node (lf 122610177917086) (lf 15435956326) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244369) (lf 7969903263730184568880) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 837753102634795032) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 954862085102796852) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098538) (lf 119854821408858) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 94567329038380) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 8412526031313100505116) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440272) (lf 8634031089679745056822) (lf 14027440272) (lf 14027440272)) (node (lf 8523800663) (lf 999900281742016524) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834835) (lf 1053944576446644282) (lf 100615582834835) (lf 100615582834835)) (node (lf 101167217918116) (lf 8633886968994110799916) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426882073) (lf 102262635364410) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211559) (lf 7969885242734605287460) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 117656804851798) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1026915279752134700) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 1035940072937799756) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 1071964475802632260) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 810733703893778460) (lf 1138699) (lf 1138699)) (node (lf 15637733541) (lf 954846691403137048) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921925) (lf 1026919677798645812) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 125352782266468) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940553) (lf 954862082686615563) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 8633913981795782049820) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 100063075106870) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884026638398) (lf 999900282413105174) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10268893321) (lf 14362402902) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322663) (lf 7822257251347178405932) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 126458065109076) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424567) (lf 8560172046994641551398) (lf 3424567) (lf 3424567))) (node (node (lf 53328528744465) (lf 125351842578443) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624713411) (lf 94566053969964) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 116556286394452) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375461) (lf 1071975470918910040) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e4218746a1ef43dc1569114a34f020407182df008202528d2c033003a10ba8d1c1e701b5419e0269066a3430c54353519f898e18fa131c06104c501f6032807c817b03c425480bc8e631cc405e519d820a466e25d80daa33304148cbc4bd01b546568988098a3270cac06d51918d5613528c7c79f0e25463602e80870e12460a8c5c39907091cb605e87ad0e59388e72e8e410b42388a8c4c2ff21ed447e3d087ad908a1eb223bc08f08ed1e8e08082148e5f02f488f81568e5702f4395872f108620cc38987a300e2002421b447b811e11ea03bc077230f4504103513f83b6020c89f401186c6004289fc10b06c644fa8c2c03b0131460e252805d07f610e28c0c05d087145fe3dd84d48e6b1cd405e517d8dee0f4a2b7c5150add45ee05e872b10861c4c039517980ba05cc0ab50758b9241d28bbc7170f7d45d639580bca1f743ec1315167a2ce02f2416c847105a1b0a8b6c05d22d945ce38b8772a2e3039c8b7c05d00ed45b601e806ea2d705cc07382f9002145a602e90f2a207017401f80708ecb172426b401180ba44a43f7876504c200440039102a253017438d873f2251459e398878d90321e32883d107040d1db63f7876c8e9f076c041874e8f3720cc3cd516584420bba3d4c7930f511d3e1e8819b0f1e1fbc3a75131a26202f28b1c72d017944361d380bd221a066a83ac0bd09ae41d43955161a28208028afc05d01be0254038915d8e2e1c8a158c3a70561456e27491598b3a16028abc08505611e0e4238782a2ab1f143c987288e4f1db43f78726a26f022407b82e9226d1c1e38387c4a2a7139c2b290e08e1b1c343e744e189c2173a8a8c6d50de1453e42687e1908e1f8241cc83b10711cce39980bc8faf1f5c3fe88528f93211c3e4514d8dbe168437e514b83de0f8a8a4c64520b5446607a91189093212c42490d8a28f12fc06d5145899616fa88dc0f3223543c606180c921e1450e03381f306e605a23b3c8430ecd1d864198760a2831d5438bc8330e2d44fe02f80bd223e057289ec0d707c544ee3b4912506451c864228720a27341343ff513780a202aa89ac8450ed144ce0e881bf017a025c898c72b10861c7a88dc089008e02aa5a1c67d16851d7633e8bf28e131ea4383c0bd0e121cd2381c75d0eca1c0c38387130f4e446a897c72f0179446e88d8072a25b20cc3d1512b8eca1fbc3d350998092426288ec10b223944a6037800502a9449e04a83210e4244964228770a247023c890c4b901b5447688e80bc8e7720cc39d511f8e7620cc397511d8e621cf40aa47758e0e1dd288dc0090871446604481cb21e11cde4218736a1e701bc05e90f30e251d3640c874ca22f1e7c3a85115a1420c82889c1d902a9444618b8388a21f210c3ae4749908a1d223cfc8430f3d44363a488450e59442e3a88202a21303b410080bd220f43cc3a841b7811606da882c10f02d1440e0aa806f22031cdc4218712a1ff03b487a50f9811a43e2844c08f211143f64268813908e204a87dc765017a1c1c39950f986260b220ddc08b037543de10e82608377045c0dd50f5864202f43b790f390861caa878c04f0155209606180c507c51c2e3858824a1df03cc03e50ed8daa1bec827d04f0ddd43ae2678496a1d3094c85250e7811606ea829c54b0a9a131c2de47818daa414a387c70f0f0108ae114822b0da1439612f8364a1c70efc56250e18a121f3c379870d8e1a20fa388c7111091437e0fe85cea1bb058c1c450db813e128286cc6d50df9435e41b8777908e1dda388c711106a1bca86ac6d50de5434e8468036a1a31f2c28450cf8dc21bf23bec84b0ef943363e488470fe9432e221840ea193054c1b3482f905e1b0a3e5c83b0f95431e3e387df90961f7a3e8c84b0fa143161da83b7069e0b1a861c031006617ba860c22f062a0b1a85fc211013e073285ec6e50aba42ee0a98524a1730c4c16250b786220b1a85ac421092d1c0627384ef082a005c3cb88430e0142ce2348496a1631be435788491096207a857c5cd09c320e441d87f689b7136c06384e0a15b0074019842aa1570ed41dc808d04420c4c16350a986b6044c0a0506f880a41ba853c08f0982101423d50a587360d7a851c17d021e0502850c75d10861dba84fc4c703ea150c2dd509d818e035c10a509b80d611243738446a133019407d818900f91cf640c873ca12f112484ac61b0c461b42849c34306bd42460f585bea11f03340698036a11b088c11286d08a931b9c2a4806b09821122845c06b0982111a844c4c308f5421e26580daa10b045428150838d8a1b2c2a5508183d616ea83fc59f0ba1064e07d8065032601f283ec18d0aed1fa642187e8a0f705f40878142a0f312f426f507789a61e7c83ac8430f7541ce0918245006d41c618786a4a0df023c26084728a9f153c3638548a0db12f426f80c30b7d41ae2a585490dce12ec2dec06b07fa11222dcc5bd01ae16e2834c4bb09bd419e03280ff00f9419625d8446a0c713ec27e86cf06be418612d8249006d417e36d85670de5417611382c4a0b71bc42fc9059906e20064238800a0af1b3c36381ed03de0e1a82ac4530b09414e37890518df6413e41a904d90962122825c6d90abe1bca824c11f0369411e8238dfd0aae38b2823c55b0ac237aa822c6db0de5410e27a84f7006d4106113831104ed40fe2ce84e90afd) (ReplayFast.packedGroup 6 0x4534958c5090f96213a957c24b06bd4ab627c8592829704440d94145829600740a252ab8cfa1bea954c5170d961812953c4f30a2d4a962028448a54717dc218c7fd102910a6214802108614a8624884daa53f03e4057529d80a6124c1ff842aa5371b343055299906e435294bc34307714a563e488010bee1af428345878b52161a949c4e50f92141a948c163251f1bac2a8528d8dd60e1a3dac7b525054a2e210860aa5131bac0b18386a50f0af41dc52858b36164a941c67d0cc14a062ef866ea4ff11a42c847b5901e1ed293ec6eb02c615ac2a5527b8356164a93cc5e3006d49de2cf8582a4eb020c04392738b0a139c868d0d10fc549c63c387bca4df20dc379526d882217da935c5e30bc200da934c5610a11499e2798590a4cb021c0428660a4c70af433852618bbe181a92fc2bd0765497615e925b86860eca92cc221058d495e0438081249d49561cd9092a4a7021c0429246a4a320e440a524f89a21222926d15b24971f8c924c8390de5491e2ec8662a48b0cfc1e583a88b0b139c2c2514b86260ebc8a55243811203d406d5241a17e036c04481cca47f0ff4223523d80a602b21e9c3a707a53c160ec81dd03b63c1291dc7210f4148e621c9237a31e01ca8cbc1eb0206465a91ac0e900e548ce2f2866ea4631ccc3c783d0a45f00fc21c922da31e01c2915c047015948a62da922789f21642912c1ed022e06ca911c58b2091488606380c5239a179435151e5812a4794101521f823a0d0c0d9521d8a5a164290dc18102d1486608881e5038a06ca8ebc3fd0a86475a90bc0e50086121404c5215836606dc08f8590a42702a40e65211807606fc04b51678bda459a8f3c53723cd101e20484070da1443604283012219483e8c2842aa41b12ec224520b89e2145a8dbc78d236d48262ce8202a40f0d041af5205837e0802901c4a90f55480603381f301b547fe0fa8168a3fb177c30251fb865a446a8d1c067234547e606f803b00e147de1ec80daa3eb07dc84351f38286052c089835ea3e31a9435191ef8bca19d28f6c5cb09a547ae1fb8436a3d3043c0b7514783e6019c8a351e782d600cc22351e58e421d4a8f1d185085d478626591cca3bf0e041bc86d0a10f0c6c84351dd8bbe19d28edc5e50c7545062e5916f2282080a8ecc3fd0a5e475e2638446a3ab121404b51d3893a10aa8e8c5cb0405170e2cb85c2a39f00d4216510b8f56442a8bfc7ab22fd473618d86a4a397049c12080368fdf1fbc34b51c9a11a09728e3c71700e5471626485bca2eb03a48ba51c38c060a9a8e0c04b00f946fe1fb8438a37b07cc8ddc10f02d146e62eb905aa2770bdc89d82b2a33b1eec26951958c0610ba8c8c603231b0ff4217518588061004368518183ba1eaa8bcc0712202444a8bac6ab095613528b5c7fb0b99457e17c913f81c6010416f90faa26705ac1c5c6eb07090e0e1c186c90715449e8958438817b03c405e50f780c243da03bc05d00ed43ee0409126a12f02048ca507380c243ea425c0e122651c062768700908f01ac84b4845809201f2421c0f1232120ee256918c8e07018c38145498a92152a419c13320e50ac604282b0906303ac269476589521d92192c2fb064920be182913e905702048af482780d6467240ec1d322f1206e0e9916a9033129c8c0481781024612039c05d00e501d602e807480e30174038419b8106066a130c06104c10266040809885670214159419d810606720d0c083034110e60318438812b020404a4459810e116221bc063086d10f6031843c8877018c21d419f8106067a133c06104cd0996030826482bb017c0ae415780be055a0acc05f02b1056e02f815a82ab017c0aa4457810e115a22dc08708b5025e04080968137020404d448789a2121a22ec08708b9202e41d882e900720ec40547d590761f523bfc83b0efd1ff641d88028f6f211c3db47db90661f6a3adc8330eb51eae42191748f2b210c3d5477b8f2a1dea3a2c7950e891fee3fe87fa8fcf1ff43f347cf8ffa1f3a408c827102d2036413880c8f73209c3dc4805904e2012382c84b0e09203e42588109013212c40447938f2620723f8c7930fe11f163c987c48f3b1e4c3ce47ef8fde206a3f6c7ef101d1f7640c87ec8f3320643ee475790321d5a00bc845002d1e1e42287988d8720c4361470590561b0a1e3c787078d005e382801680df039c02e806ea36f0e9c0ed830107a146260309188a227042c02f9112a183023486050b7811a42da85cc08d217142a602a90a8a0cb01ac83251b581fe41a28d9c10320f111ce04784728167022405940af811202ba23ac08f08e911e6047847884ef01a413b42cd811a0b32162c08d05890b1e04682c685930234164505d811a4172165c08d05951126035844882d3019c0b4416f80ce05ba056c089015902ae04480aa81630224058416d80ce05b20b5c06702d541260459048836b022c0da41b3811606ca0dcc08b0371112e035844a889b01ac226444780d6111a845c405211541060349040a28f0c6c8a3516182f2080a037d16100dd44160f3806702fa441203bc5cb00ed459e2f58036a24b14dc28b4769a24a1da2883c17121df011c03290ee817b02f42e491068b4f16a42d3916707a546c60f58214889f01ac22751af8206137a8d6c5bf0b8246ae27c85968f1f1fbc3c751a98b422f123d9c7930f65)) (q (ReplayFast.packedGroup 6 0x87c13b469d8d3a036434f53f1857a0bb29f7c6830df6213c3bf880306ca1afc30b52b78bae4aec34192b6a7db014c0555271890a010c07284a707ee49c48f587a1225a1e1c3df84150ac6134a938c485008603942ac855d082a49c42695389809a01f29b0c6d70bae4d8437849d993b2271c2ad89c493b315842ab89d890d721ac2b088708eb7184c9c4423d8e461d6c11e53eb89ce141a9f4c7110df14f9e3af8260a3a700a400c91d2a63f16340da5157a2ae1db498f53e58dea139c9e353e383c214840ab53e18e361dd419053df8e4202529eed2e913bd4f6e97686aea7b31b9c2a853d785be02629eac5dd0c094f4e41e86f4a7a3086413053cf8d0618529e6c06b00ce1b2c3628550a7971b3c3648550a7931b6437953c78e1a141a9e2d2ed22a122561e18894a0e7087483950538dd6414a8bcc03b22f14f0e97c9150a78305d40e98206a77f06ac9c553bd8e1a1bba9ddc7a5225a1cf4897800d02ad4ee62ee8606a76f1b2c362854ca76b16342df484b8106212a008c305002118f61e188a08c7318f43628638a1e700ec8795195805200648ca53b38b2206d29d8c6d50df14ebe234866ea75b02a425053ab87f6115a98dc1d9263548e600a800724714ea601f8071274f105c3c38714a74b0eec4a253a38e261e7c21b522fa476025a8b9c3f7245d0c8e8b98322a73b034c067806b00ce17049ce85bea74301ac03384f10a994e7e3c384149d5b01ac03380651d6a3a4428e8eaca73b13e42a64e8f9d4605d4747516ba2d6214a9c8d39121794e6e1dd885ea733095c94dd29b06bd4e5e034806706820e229cac06b00d24e4e2ee863aa7231f443f9538f81a6030426f538d8e321e9421b800900e11c0e17c907284c71c0c131538b86920ed29c4c30704c54e1e28b8146a38f134c8e387bea70b423c2245383899211229c0c5e50ced4dfe06380c50d4d4df6249937b87fe11ca9bcc2fd01c644ba9bbc58b21cd45f60f1830922f905760ec810b02b91cce02f81e10e654dd627d9373881a1b429b8c0c1017e0ffc02b8036a6df05f40b5426785fe099a9b6c05708594dae0e4814aa6d3118491453678da24d962628667081a11d29b1c8110fc94d8641b88010bed4d7e36b86eea6bb13c49adc6eb0da14d6635f8358a6af17642fb46bb8c921aec40285f90d6e1afc86bc6f10ef3435c1ac46bb8ef220f41ac86bb0de14d560f492e0a6a7167c9a986bd0d72197487e86f8a6a7167c962933ea6a31b54377534f839a013c057534d88d2127a9a5c6eb0a8d4a8e33e85d92546197299fc59f0afd4cbe33d85db0cb947be05482ee9e27023c04691ee92b30c7c35849579ed23dcc32c8f7c8ffb1ff4411486190c20d7248ec91d06b92496044808d04ae0bc248ec089011a4cba42cc24b05d50d761ae885912ad23c63e8852490b3216499f48cd85be3b1a464c3bd11ad2306047808b0b2921661de8858916b413437d48b18f9e141a457c453207d21f63e890bc90b322c442c88c10db6233445a856121c121661ae88f126822324457887d033221f442c80c9017e022c466821503fa3c4a457c13d115d23c61df813110f90d769a5835d10c20e6c457c3bb115d22d6047808b09c6139c2cb88c890c30cb43bdc089011a0bba1aed34b116a2474492933b12b208cc1ae88f1066e0d643bd884120be0e84430534b877a0e6c1e088f0a6930f2c3c053478bb217e29a2c5632687139c2845341811e022c99e50c98dca43224b4c4e50ab2142248ec91d12d14cfe1de88e4923b0e6c48e533d89e6165a99dc089011a0bc299cc6190da14cde38586aea65f092c1784889a65e22241df888e8e1f1b6c1b386f30e1e210299ac4df09394cce2cf8580a663023c04591aa92cb00ec038915d102d24761dd891c91132594444932fa20a4cb60449329811607324b2d32912af033406580c9011e0234045896512de46b48f889590b2a19cc4ab89630b3e19f4801532b9016213a994d329078623c2994c02b01920e7c0b447098e1210da993c053015d414e0b184f120a6145a992c22d045e1b42991c6d1045e0ee2990c7e10fea173a98fc08505ee1cca98ec40109e210aa21ec4b107f6184c21e531b82161cba98cd2ad08f54c5e04384af0f554c5618281e3225d4c4e02780f705ca02ba988c1ef261f0ebc0d9530d8dba1bea985c101261307ac06d530789921132982c30b05c64c0e11082c4a60300cc96c904302854bfe3248dbea5fb191c3228db6a5f71a0c6e552f9909220d297bc4e70b0117f632485fd25eb416437852e980ce4ba2979c4f924f517ee2ec85faa5e3494432f52ef8d624bb6385883ca5d720dc3e48508a45b48b421b514fa29e1602974c06b0a9d4b9e2be8456a5cb1d343928096a5c745dc26a52e1811a0c4c06d52df823a439a397c05f0e5d4b7616a821d22ad4b6e02c8036a5b3179c96bc6e90da14b5606380c50d454b4e19880a105dd1da617b83210ed2455a968c2f704360b4415952cf8a6e4b360f6811702dd4a9626092a4a5970ebc85c52c98cbe4b1e1e482ab07654b163f388530fca204433e865d25871adc37c468f87aa0d241d945ab8b561a3c37c52c1899641c2614d2b90b421f1c82686f8971f30a41e08b8ea57f134485852bd83f2173a95dc5d70bf14ae627285550a114ade30b88090ffd4ace27292b2a56b20042fc52b38aaa) (q (ReplayFast.packedGroup 6 0x52362f1948c97c30f045f0555d97ae0f0463b555b99422ff61e08bfcaab30f045fd555787822b9aaaac8532aa71a2c36e86f8aaa30f045ed526f866e20b4937552d88264a525e9c3c117a55286139952ca58f139c2ec86d52942167c3f187e50fce202c4088853066a491c96390d8aa9f17649a888371002204c2fc954d85ae491aaa5c3c1180555261e08bdcaa8f0aac178554581b200d41635543832e0edaaa0cb55078a2b5aa9fc2ab248d1e9e3f687a6aa4f549c403553d8b421be256fc3c515bd20264048834a293175c36b9148a4f31834303842524f14d562b08b0e841b547c23081ab2862164c36586cf21560ed430583130926109416381cd041a009c9aa553b8dd20e22106c09f041a0732a9cd0b7284154d685b9534aa6f1bac0b1854aaa6b0e54a10551d8dae5472059c051016554ce1e08acca6e7102c9b94e298aae158471454378bb61a2c32e5435a86a50dca1681ab039a083c0a3553187822b02562c3c1158954be1a483d5076954b63749420aa57138c2845435806200cca1a552980a202b2a93c7cf0a19549620685eeaa470aa491582f2aa43065c956551f8a0206c42c9551d8c8a1bc2a8dc6e70c69546620284c108e9545e36783b4aa2b093c176551387fe51aaa88c0a705dd227e44f890eaa1f12e426f550d8dce18faa85c32d05420a8c1d0807caa130f0c1dd8af0aa0f0efc5695505811e410c28b83ff2a0704a401b5501a94643b264acc9d193e3284a638c94a9ff192461d54fd8c922c5aa7dca5120be305aa7cc47b09721282a7bcda729eb159c53454f38cfa16a48274e1f8b42387aa78c6491b8d53be36a9248a9db0e541c154eb85ce0b9414f54e981ae05a2a73c0330042051aa72c3bb1a994d7e9af8c9aa9c700c487354e1866e0d62a6fc0a928b5535e01494d6a9bb09cc1c254db89f600da870c4e721c1536665194bb190d08361068146a9af034c23d5269906e1f2493454d589be040c0e654d3899e1abaa68c22f0442181aa56cc55295a316aa67c647295e51d6a3a884ea99b15846d554cb8c8e4d7aa64c5611b59531e341864721d953161c394c383da045c0da54c18d821422863d03f218e4ae2a5fc6490d6152f626286a2a1a35284273856121a152b6a568c60a97731ec9a98ca6a97320dc37a54b78ac24112a5ac3c9032e0ed2a59c81329632084357545b865a516aa57c6dd0d061be2a56cc5d26a6315aa55c3c3163552a633e868b1b7d529e33e868b1c1d52962cf85a11bc1528e33e868b192d35de2ad8d76a943139c99f549f89fa1b42283c4e70b0a431c2834e2b8b5238aaa4ed295106d526e078917ea1f70bec87d54998fbe1fcaa4bc5610a1952568f48194a927192482d5491a5f21bcaa47c67d0c92413aa46c2210c15522e9a886ef0db231baa44c32d05e5521ea048dc4a90b1f1c8269472a907194430354818cfa43b2a3fc711229951f6650914d18d151ee941867d1022214437d5479884a51de12c860aa8eb20e48a854738d064c32a38c1e501b551be21284a0a8db1844827546b849e182aa34c39707054946928935e886310c42fc54678ac22c62a32c5611b714f762a985610aaa4f72a31c6d520b551861278606a8bf20dc377545d865a0fcaa2dc24f05e5516692892828623089c18882cca8af1f3c95c5455984a0efc571545382220522a28c5610aaa3652a27c3bb143d2be619782f295bb2b741e183bb15f12b7661083bf15b9513656b83bf1839512e18a86a2a8930f0c44554478daa1b6c60b4c6d8ac215546365445a6a2411460b54438ac230f29e7cad3077e30628e3c0eb238d479607091e4a39709448e5510d83b644328a0c0eb228101de0758076a1f7038c87d52b78c864ada9b0c64526c14e3636e93cea6f303ac9c6531581024de2030c06126294586073916098531b7c61450538ad6414a1e9c30107a5510607f8844908712ac421483b81d620ea843c089210d4f5e02093d6a6a719f49a952ff8c8a4bfa8eac0e523a950fe0f585c08b0f13a42c342b186020ac23b2c0ef0ec90c960768324a7f312949fc53b583e24ed2a1ec1f1263d4dbe0f3936ea877190c95d481781be205a08fc1f1023d488e0f89222a18319a4860505d86224172a16d42d286e02baa1cc05104b950de00f8021286b0b1c06c847484c7184c131543383561652a18c1ab285f164c36783b8a85b031406382c7006a11d2a15c4cb28530c5406d542789a217324eec08713ba40fc4f4489f8786227aa12c9690e1a412a45cc3c11171508e0d5940291bb0f0446e542186920e12395c72b0006003c916541f8d9a18eaa0ec6b525da1bd2a0dc6cf071150661a183b4a473131418a866b0d41098e91c8262a82f132ca0ac1f70b7d099e10e8266a82701540a44b35966a0efc6a04d558c92191c6aa54119fde401432c8fa4a81f104c2fd540d87860f145b146e38dc61b6436f8e86a81750246e1867b1b915026341867d1b79501e538864714d54dde32186491b814bf66dc92fd1b6520ae01d882a823f047c9bb508780ca03cc843522b81e648aaa02c049021e05fc0a1540389e6164aa00c1f102954ffe368918527fb17a401b504f8daa413c37c53fb87fa41929fcc3f908fe115a9fbc3b907c54fd630f9382a16f089c85b53b589864ed29f9c5eb08ce19ba90dc02107fe4dd41a093868d3f043c1b7921a843f) (ReplayFast.packedGroup 6 0x31a2457c779115e13cc9a094230356145c2cd85971f3e154c09e84c30b8214bc29895b32af21b3462386411876415461e93cd8c8e30da82ac63b0c6a09c43514c47987630f461f95d9187129165228c7d0b3a31ba522c5a10b3e318a457c779027a22bc520cc39186630ec61f8c2b2b6230c2457c13d0ef230f445784f10a2e311c52086050c824a2c3bc813d0aa619441488295148a3bae1e483f2988f4464108849f094253e4621c45f09bd291664a9501187d290609d95c3004604ec09485e30bc2568c84780cf121716fc9e648af8262310c09895590ef204c409e95db2bba29044858a45032e19041da83c9115d310e367955896bf03441634a458d96242c3048197215529065208a450abe3192457d5dd29e6522c41b88350fc24134a3e8b5f290231f462888af18dd2d7e635914d1949242e28886cf0d961b1c2718779027a04c4aed8c47297629045af948b0c821824855808b121631ac8258a4c96bf311c41b883d2bc61f8438583c916be578462183b509a207243028c472976290432086b509b60b847754a418ace156c520490ba996577c9ca890a988f31c46328c4719063224642905508a616a4962505598e2311c82a8c829887312c6218c44abbf090caef55e3906a413441b87e128fa310c631914d18f9310e8ad905518855786635915b18f152ee6518c9f18f6313c22994baabbf095482155dd993e31ec627845329b1576e09895590d961b3c27a928b21560724a7c559d872e5672a79cc7118ca320c6448c8729e63212aecc67d209d4d7e9a8935e96bf2d7c5a9905516ad575e1da83b7011a571aaeac08b011a0edaae9c5670ab6298aae8d5c7006e573e0d39578ab9b299c2af8d8aab97031c2dd55c997b6456c5e655c7869e0d4401b55c58bc608c2ae1c5e12b460224a7c54e9a14e11dca748550ab0f561c28b54f9a9f2127aae0c49f01f2137aadfc30b058d56f636c86db19cd56e62078036ab6b07241da55a78766430436855598aea145a67dc6bf066e197467f867b19f51de6ad7877909e606ac2cb9423098656ec09d93411f3e170428b85312b6655e41a481290aa6166cadc95bd135600dc2329559078256d45ff8b7709a219f437095a6ab7b1b5442495bd07822e445d095a98cfa1344ad455bd8de620fc1e087fb17564f6c2e64849aaf21b342328605006e19040689351218a20d41e48848ab731de4a1184f30356165c26195b92b7710841ff8474ab73166c28b85532b421b545f086f3106a0f048268be32b6f19f49d855b587822ebaad9c34f0bc61b42ad8c45326a51de63bc95af87822e9288ec05f223956b62688da0ab4f45ac37c53db89a237123bcc7790842569cacb530da7b64d424f2c5db0d164b2498647f98ace04c4536477993ca55444f295970ef2167c1e095590ff22e849a98453175d1fe685a95ad099e1fd43fc87f310261c2c8268bff0cfa1be437f86af0d6e0f24320865f0c0a0aacab955438d720f2432f85810556550aad6d0b5093e133c2e685530a2e1b2c36781c921564a2a4f2d59713ca569ead395ab87822e5aad4d16b2761569e1e08fa32b3e4d4c2298b90ab3f0f045d052a98dd209cc5ebc5dd0ca218da4f2c7792b2e42d424f84cf014a4aa45eb89e507822f624f2c0890daa19f4acf95450d5e190430285dd13ca568a954c6d50b3e3e8c1e092a9106a41349d8867d174156961ea8349071a50841cb816aab47178c2f09502ab430f045f2559f904620e495453d58c824f52aced52f0d1e0f540e3948d06160fcaacdc5a9276156669779150aa8b1a0c32386aea5531bcc37885530c824aa29ecc63b0c6e435e26484468ef3023c3bc84c3276a16fc7cfc0d503ee43125fbcfa308a21de4a1a83c1177e2ed45db935317851de61e095972846535c8538fa308a21de46018c0117ba55145bc83370db63e7c23b847901ae00d40198021081654142a981310de605a441b87e1102640fc9978bcf27b22fda7cfc4211f3e182c30282330c82435a3bcc3c12b2e508c7d18b972846535c85384510b3e4d4c5ff86d52a8a2dd4ab08bf30bba1de423b847901ae00d40198021081654142a981310de605a441b88390fc2559c81f86c90aa22f2a3bcc3370842182c30282330c821de48a85575855655d2acbc3c1173155ee962857eaa8b1a3cabd84772a8a11e2abdc42129ae54bc34781a7291a031406c82bf09be55eaa9ac3d50d1e1baca9a5435a8620834a1a5595806e0d3c9ff55398d1e0f54a9c55938b42437aac8c3ff08f12f5e1e08bd68fab1f543f1558f9b8a19246da558d832e54ba687c6d50db6343aac5c2fd21e93e8e1e08b9e9f3f535c36685e3081a55e423d811101ae12e4abd81b49e673e7c79985c91f4556261e08bc49c3f167c70f5587826215d2a1bce55286e398aac2c6e90bd21b42ac1c04f01ee02aa717c5a90b3e38ba573c3c515cd56063738574aaff42dc1d9557d814a108c250557b811e04ec01b83ff03921282abcc3b9076a0c4c163557786924d72abac3c9076d55ce36683b289c313843795571a81a2b92ab7d0590ddd55b62f182430c0d55ae20885faaad31b9c36855678b3e1f8c4279277296b52d486c54378d1650dc87e930caacb0f045e1548da91a0b1aab1c3c117814bd697a9356a4a350dc3229250aac350dc87e9552916322c44034ac587862b12aafc4131add)))) (q (q (ReplayFast.packedGroup 6 0xf045cb83c119da2e941e090d108a62e7a676c4e70ac20f045b58bb117560cdc36d90d10b3e4924379884f106e1be432b882c98ab42bc3794a078ef2008c1ca868f216e54bc0d381a307aa50841c186eb02d6083c1f9830b140d310e2688bf78cfa1aba503d48d058e281600f80350855242e2ee92d69093114c868470389ce4cca106cced14e1009e97886f08047242c85f820d0ef23d9462192f309f24da42db859b0b2e137c228846517ee008c38183d707ca0fac32880db2402073401280650926051c0ca8553004e281450b9561140d009e0128027109226ba621cf65121654bc106877918861c0c320865118aa33c4208841d00460f2467d8e01115e32646518ca7290a1432700d55109ce142c3e3904d1b82372ca398dce99f7342467d94c90ac2502c3c08db099f71bbc41b87c9292e4fac7208e432902391a678cf6518861c0c85f92410ef2182cad190ab052a0a4436786c92b8e33c486283f301aa036410795bb0b7e15dc853854699e30f5c1ec80db08be436a381d2410c0a181c20e90ab0046571c1f283e90e05315632095e9115e31525fbc0a528dd242e106808b0356069c621890b17ee181c302841d0486423cae8847b0182137c0e4849c98870084052842529f12fde32081ab041a1de44858bf718861044328953519e222bc62a8c3d288a20dc3e493eb186133c68cd95e919e21584acb4cf1abd2342437788370f924facad54c5598ba315462d8c5f18ae318433e859f209d33b62b18dae992b38042b38a80988706ac045860b052a0a4412195a307e657440e395dd18852fde106890b0c82022c3bc83c9075e0eb41ea83e507d22fdc208841d0c061944939825f19da22bc64a8c3d1a124d7ca80883d194a326c406867b0bb6185a676c3d5075a0ebc1e481ab21c233b466683c91b9637046e786e127dd33b6676856119f6139c6cc4ced9a121bbc41a877d19f633b42738cf0a4e708c414f80652ba14386ab1808b1a1225e437895d1106a08c465e877d04be33b267dd0e12992158467d94cca1c34f1c37a4cfb9b6219f43c04ced866e1b6c1b24bf7875a0f5c106890b0c82068c0d5808b0c16194412195a32ba213ec36886d319f6133c83690db254a11441ea83c90356065c106877921c2154c457854f1f462fdc0a68ced23370f045d14ced8ac233b2870c45103561de48cd8c95295a5364a8090e118f9466e22881ab032e3e8c5fb919b24e650da8cdc6f5107a0f0438590e117b22f54aa28bdca1b733ec24f840f013e466a67dd0db092e117c06d490b834e068c0d5808b0bc61784847890b2ba133b668486f1106e20d43f088130efa161467d836719d933c667a8cf1298e33e2920c6cd0bc655e2011c3b5076e008c1a78b5ea3a71b5c64d48af9866510c616470380ca01a4153420d915e06ac3bc820d1f3e170406680d301b2128c25e8461098e132c8e990c50b2e107421286cf0a0200dc2b68d770772085c85b952f07ca0fac1f4816f1e3e3fcc7ff8fb31dfa3f847bb8f390106076407786130e053e7e0648f9ea3a712f42308496841b0834a195085898617027b2c089011e02fc0669334915f1de4a79856d115e42141f28f64a10b109420e8779004653441d983b7069e0d44ae381c9211e0304a6b84df23a53d9620e84252bca3d94012806500ce579a7b2c41d084a57947b2808b0192032c06692409ecb109420e95d100625782457c5b90ef253cc6bb856d084a10740de8603115e30cc5228f651ff60f941f680232bc63f14af58f8f22be1b24ada8eee915f1de4a79856d084a1074a2890852bca56cc45795eba10a17fc36883510742051a011c08b0046575aaf2c20f07d607140a380252bad37ce6f9915b1bd556ce212841d2b665794aef95792ba2069c96680652bcf06540a355e586a2051c84795e507e60a6c0ca8067259a575aaf2c3d707b20eb48f4924100ca0652ad9c8af2b655346a688b5eabc701a485b95dbab8e0eca15fc02704620afc06d55c9abb65792a28c77929e6109420e8411069254bc1ea868f2bbe065c0d181a7055642dcad286d31aee2d7ca688641072a07240e295e307e6127418f84cf2b912d7e5af95d09aef5794a288d771b095796af28d7aab9354bc0d181a70d1e42dcad286d3032e579caf4850d0f8e1f3c3ef883f0dde0f04ae455e987822e4aaf3d52f0346069c34790b72b4a1b4caf386ef1b5d579e41b883d0f921c2c28686b51bf9578e2dc845117ee3e8caf194512bcb36bc2ab8d8aabc7143428387cd0f9e204441f86ef1b9e4a0c72f55e1848649e2aefc08b005a55e2aeec10321b5568e06095a2988756ec62184a0abb75144ae98d84ab77127c24b81c709be03648624d098daa1b6c36b8d08a9e753cc3bc94e72b75570ea9783d5034605ac1c155bba9f20224052809f2b465674ae855a381a6535c26f8496ab3b178c121860aa9e71de42b6820f29e61784302860b052a0a4414b83f3032a0f541ec91e8a9e71de4a7c8089014a027c84294f3092e137c06980d92b8e52340e483b8a9e753e4ace80a50112535cae885e32b661814457c6510dd91de609e88af0ef213cca1181ab0b2e130cadd47798ef222bc2108a40a977159c51f549989a230aaa45cc3d28fb156c6174c6398f6156c6314c4798d2292c6088c4709d242f2605c6db0db2302a82ac5cd2932160a623cc770b3a) (ReplayFast.packedGroup 6 0x1b9c92047cb85a61f2c40a88e511c254bc0d181970d1e42dc1ea856126a61f545ee84e72a6a53b4ad28bcf029a1b4ca3747d591c254bc0d181970d1e42dc1ea856126a60f0463e84e72a6a53b4ad28a4518de053436987d491c3556c2b085d911c22a065ee84e710f9239640a87cb2bbe06ac1dc90ab2af242dc15f955b295a138c0d5952f05a615842ec887d11c30f0461f487d96ca49bc5bc48158f960b4ca1a89eb025e205472e8d0f22a62aba40ac9eb0bb220549e98cf90db61f7c82d481593d604bc2b08649102a139c28487cf1a224cd455948158c9239823e5c2d30f96559463047cb9c2e04bc4f58a8119ca159c36d87cb0fc741643efc23321491f2e3248e1a85a7008c1698e0917de39a473f87cb1c9e324409789eb15521f7c68247cb85a6008c5f7943519210b4e1698be510fa55aa169c87d05a62a5c6018b6317f617643e586cf06922ddc4708bdb09ce202c3f18815109e535c5ff48e197f6176460181ab295a49ec2cb859b1f3e16d422888e1076e0aac2448bfe91c3239447083c907ae433c06d884d217e08443db8baf039a104c048848a8f972fec6018aad17b6139c2cf8bcd032e1c0c3f187e50fce1f2c4088853268a279451e8bf510162ddc1ea83970dd25402405c3370dc2202a5e6d52f076a2ddc1e483370dc24cac8674aad91ca06ac1da83b9215655e41e490b7179a0afe0d583b9045e00d41da83d925e613e42da8597057e42fc23a4a9790fa0f0461e4a558dd633ea43ecdaf05a604bca1a89eb10fa300c5bb8a3d0fbe2f6a4f5c343025e4d4c6eb487d85a650d40978dcf10fa396c6868aad0fbf1f7c3e393448fbf167c82687df193e433a43ec2d31b9e0d0c097887d0b3e495485581970e061f8c3f387cb10a64d1452a92f1156121f616994351b9e0d0caef8cf7068604bc54b92551cbe27ac6f98e270f8e1684272887c93d727ac33e84310c86472c72a8dff89f6179cab44df58826549ca074c5f89f64b62169cbc118be37fc70e834326a604bca1a8df505a6338c6ebc68f07aa0e3c85b95010dd6570a169c59f1c2a17645e093ef05a60f2492d82ab1c32122633e92f121fa197a169c1970b3e0d0c867884d0fc249dc2298dd71c3219f4a6c82d705a6072424455b58b36138c93d55b38782319aad4c3c118b132461e08c90ab47455426955a18c9210c2abfc7950e3d4f4e273957ea5ef20149e9524ba4964bdaabfc56125d61bd2218c43110422004409934705ae532a8abc2f722ad317e1e08c5eaad70f04643526f8db649ba82cc6ef20b24d1aab1c5650aae2a12ab0d05f2aab42f48acc7d1106937ce95c93451c4d37a640087e11be6192482d93470d7a37c48ac8de8aaa3104c6b847d58faa16022ddc4bd0b7522d61e08c7e903f22d440f55438e621f742d7553f87823212a80c3492afe50829a9c0312b9d31ce232812d2b8d2f4e5e98c7297e32fc41e08c928dff4b340b6803106a255e2359d139268d12262cf93530cfa114437f84890d66213426788012ad61262a79cc692566316aa6cd4cb21fa1bfa961d2c30cbd4c862ae9321207d535e2cf85d90cfa1bfcaa186f88863176435882d305ba10c4a654e258b3e168471254d19cc2456c71c51a98b3e46a2541c59f0b422a0aa65c5d90cbd1d76345875ca6474c8cabc54ad835649ec2cb8f9f210952361e08beca90b179cae8546f8b3a456c3eac7d50a49514626185baa6c713149b9847aa67b4d8c32e4503806a140a3e6c1ab2679141e229841327d6141c3e68197102254fc1dc54438a96153426385bea86f07340278146a78f06ac9e39418940f031c2e040238046281ca1ac1ab27df50641a193c7a1560f948494bcd98064acc5e65051a0a21bca926c6d924994e4627d9060a6bf454c5505335907e417a999c4cb0b7520a641485cca5af4e442e652c987920aac92d50eb88a243aa939c4c308ed49261298608940f281c1a190e8a48313ec36850e18cfa566264fcc9f0e0542be2cf86d50ac249243f1884f0e06436464fc19707925062627c837106a204c82689e48ba317443814c4b89a22e8260ac5a1295d20a63fd882896d713446c147798dba363a2e8c7e72aa91226410881f1026413437c86ff0d6e4b22011ca0703561de401184890ba2328c6438c4f09a2327c65390e10b3654bc60a92f110a61fec45785cc8ba317443bc8a070356008c24490e10b3654bc616856116d6312c8578c51182e134436d8c54a15f1b5438895b6989754bc6258d0f24e52dae0d59241194a1b543888c9d21b2554c9d883c925ae325a2e8c779091222bc50381ab0ba2213c41c84892a5e411460745d18ef2281c2448c85190643848578c888913008c3bc8a07035654bc870859b16d656841e08bc117f62ebc6018bff16ee1344978884d10a61edc3fd85cd0ba215540fc8bcd039a13e4048859708a21222978c67d0dc21be296bc3b7076a19e485b86cf0d9218fca8c859696d71de450381ab21c2166ca9780232b2e0f045c9856117562e845b586db0de620d441f904d0ff656dc2e684d117612dae5b595a916f12eae6878bf9175649ce2688c54a403130c23a50e1835650d42ca50db89f24f62857c59b2b6d391eaa292ed29953806267859b0b9933ee1cc90dc99e30884adf4ced872e4a22520c59b2761281e50380231481281e50380230ef257a4acb83c11746)) (q (ReplayFast.packedGroup 6 0x2f3c274887c8d872f145ee855b14fd141e5408bc2893311541a186cf295a291424c83490d2a1b0ca458703291e304c09885068e07305c09887028d8729146318c7d291e31e224cc4550d9e52b434a834906860cd45568a45093217644e68a350e22302c62e8c6b09ce515c3614a35981631bc63084e5105a20dc3778a318c9232924e6cc7d0e2231e234ac4550686273222ac4552b2e1a524e3c6e70da2215e2f393fc8d2b115434a8c328fc70afc3f1480fab0a00da34ac13d0d2a215c36a8455101e320c6fd812f153e4f1c8a98e40901f1a5442b8455101e2d643888c8490d706ac1da480f8d2a215c22a93532bbe28c40978a3b146a0e6c1af823310d64d1c3ff904d101e27944e385650e222a8251acbb70aca28d2435ca3b0c8a271c2b2886b14962a724e3c9c71bf2292e6ff88e09477558c6f1855f14ed28c634a88570daa11540978a3107360d7c11990590c924d7c6fe4a318d2a215c51886d508aa429411990590c92390a51cc5a90b0128c636a81ab076a0ee41e482ab1525215e22a8db08d2b115464382d3827a0b4a276c7d70a491156529845509da159c2b08695078228ec0988bbc8d2b294c27685610ace154c22a8a750d2a167c1e087b310ae04c45df88d38c9251d4adb4857a6a6577c42b8a3109e2145c09d841126c228e437393fe8f67156c5ca44ed88aa29d45298a4b16be167c5e483c109da04c45de84e70b024d443248bf889db0f0446988d50b3e1b5451d86f3106a20fc41c8581209a1fecab384ed21b21be42e685cf09560c2407781fb0e6a54d43d9845908fa2eaa5e4c59f0daa0f045e484e90fa92d7e5258bfd08a9292e22a8a7514a61a542cf948f1496243e1e0859f0daa243c27184e7177e1bcc2cf95df106e20d4409904d11b6279486c8bf307921b9c1d9813b264a52143684a518f8a1d62525c59f291e0f044878a2b89d22f2a487c6d50fab16043794695ab5e115652987d508aa159c2b086951806292a34ac69514a61f5422a85670ac228ac51f81310f973174388c67d2b411a5652984550ace1f543e5813114a1115653a8a530faa11543888b5f0b3e1a54525813117b6316c9a8890d89ce160234ac59f0daa24344878c0d106a20fc41c8581209a1fecab384ed21b21be42e785cd094a0c240ff81fb0e6a1ecc3c98694981b417ca9a8c108b0320dc41a87e1209a52d42c04b5f8faa1154650471198d232843888bdb16be300e0988c5a97b7192464e4b5f89d24bac9a8471198d21b643798c690af220dc41a87e10fa2456cac68c46893312645b2445588aa29d452987d50e2229f62cf84988e231f545b24499a91e2d8222ac4550262115453a8a530faa12642cf948f0e2254d42cf948f1826167ca47871109e2167caef8a4d20be20dc41a8813209a279486c8c9707921b9c1d9813b0da24c942f38b5e8e234d4c388868f216e2f6a388cc130b3e141e6358a4d09d2558224cca7514a61f5424c95352a5e065c4728c6e8933115453a8a530faa141c60b94fb0db620dc41e88130e16329427885d90c92568433d8a7d25ea326c16b82dd08221b9c92386b52646114422984cf0392126462845078faa305c3ea8a5314ea141c381cc6f14a253ec27495548a0f15e4522445594ea294c3ea87cb0b3e523c38895351826167ca478c5d122a2444963850708aa300c41b8835107e1f8482687fb0e0643642e785cd03a20f34077917e980753fca224bdb872a570a388ca750f96294c3ea859f291e1b543888c6a94572d540988a2a97ab2f341e483b5032e492a5e6c6d529211c46388914d07920ed40cb88e494fb4bdc2fc4a758faa29d453e82bf2b552ece17d8b7781e243d2559c6f3106e1f24209850c94fb0afc6184a7594a61f5453a87e3186229f453f855b2b112a5e1ca953894ff55741e091a9291e2f6253ec7d514ea1f8caa48c3094eb294c3ea93530f9629d453f8ab30d1e54bc85b81a32b4a1ba4aae8a7d078246a454b8bd49567557453e85d907822ed45b88bc509ca49ba53fca7d26a6291463b8a7f0d1e54bc85b81a32b4a1ba463a8a978d1619148274a7f98ee29f436a8c0d0e224bc463c4a7594a61f2c3ea81ab076a0ee454b8a7f078229d253fd4ad0792138c1e08a7f17922abe8a694ef109d29fe15583c9035654bc2ec8a7f24de4d443248b74952f06ac1558a97155b156c6368c52952f0f2436a94f315271bcc53fc837106a204c826924721b211442cd859494fb156c2b08de094eb156c2b08bb291e323c441a4a538faa27368cd8c3c9393552c65342bfabbe06ac8559579077242dc15f47e389e652b23eac13d05a61f2c3ea86d50ac242bc40a89eb025e1f8c5498cf320be20dc3e490a50466142472c86bd292523962ad924c91c3090412880368fc7158440a90af0daa1f8c3248da0902b1b540d583b507921bcc41b88350f92413428495b521b11f563e582d3286a04bc4f587d51be227244e58a7d19be167c2b3905f106e20d441f88390fc241343fd956721b24ec42e785cd07920f341e784ab01de50648b18735032e1eb43c9858109da1a5622c84d108fe4d8434a47d5a86a0b4c3e587d511c2159c40a48e193d604bc53a8a530b3e429411993470ffe41349788a7e902b1b543f147d593d604bc36a95df0c8a19248528233215609041288197139a383c6708a7f2ba2417c2f388371bd2) (q (ReplayFast.packedGroup 6 0x8e473c8e7b1c0a2fac1698023046a08e473c8e7b1c0a2fac15f82d786862052169ce4b215e0afe1e08c8c84730b4c11a8023047204c4a7a82d700460afc1a182d3046a2f4c5f8859f08a90b5e16b823900460afc1a1834f0d921b3c169823503564bcc2cb859b02761fcc22acbf10daa1bcc41a904d2b6e5234647423980460afc1a1833505a608d45f882390a0e2f4c277859f09ce15ea11cc023057e0d0c16982350a0e008c11a82d3057e0d0c5f882d725e6166c99886d50de61b3c0d5859706860d4441a883f209a1fec37e85cf079207e41db90c5286e0734068823885af008c15f8343066a1b3c1698235295a126416b855b0ace04c454342d797a62fc422a86d51c3e1bcc2748837106a1f84409882d209a0b5c81f4499846a008c15f86cf295a0b4c1a18bf11c3e12645e9833509de1154272857b8daa1bcc8688837106a204c416904d05af196c32b92c2857f0b5c01182bf05a608d4098857b004608d416982bf0fc60b5c5e9858317e2167c36a86f3106a4134adb890f191d160e16b8023057e1f8c16982350b06156c22a458397a6115436c859d09d21f545f84455ab662f1a16bc13d057f160ca9a8583057e0b4c11a802305ae2fc42838bd30b3e1b545ea84ee85af160c15f82d3046a008c22a85ab0ba237bc2b082d68ba304bc857859f14f2417c41a904d2b6e381a16bc023046a0b4c2c182bf08aa16ac0978def05ae20dc41a87c9102641344f28e490dce17440d186910b3616fc26584c7219e03641e4925b216e0b1c117950c8d234d4c09780230b060afc11a8def05a60b5c41b87c908aa16ac4098835209a279472486e70ba2068c0b4869109c615dc2a54691825e008c2c182bf046a37bc16992eb05ad1746a9593228b570b4c36d8023046a160c15f812f1c1639448a98aaa8b074d4c16982350046160c2d589eb0d1e42dc5f88e1f2a5e068cad286e9032e2f4c2e888e507822f1a2e8cc590ba2322a2d5c2350046160c16984990b562fc470f8bd30d221b5462c8c6709ca1f52348c6d507821bcc5dc8bc709ca16022d5c5830b72008c11a82d3093204bc22a85710dfe16ac70f8f0f0d22433c427883905ae417c8578a788d230f241b1925b216e3e3a2d5ce331c1650945554583804608d4169849903560ed41e493c717e21b542c183c128fe2f1a2c1cc592566319a2bdc567146e0f0452345078ac213bead48bb8893338a42ad8de488ab337467790af1a0d0b5e677905f151d0b4e011823517de0b4c648423588aa0d0c11a82d717c2320a16bc2352b2e1a5411a845506862d6464487112a7d08d611a8fa308aa0d0c11a8c38847331cca16423588aa0d241a8834f0d9a1b3c34a849905ae08d428381310472159c1e08a2e84730f045d287b30bb21b540de83a324de1bcc11c8837106a20fc3f08813209a1fec9298bd90b3e13bc2d593b121b2173c2e686910eba075407788df11b623648b187490336160c22884530e022eb2283c23505ae1a5422a83490a0e15841e08bc3176a2db42cf8bbf0c9251d49784507846a0b5c34a85d908aa0d241a183c10a0e15ec3d9cb710b3e21f22bdc5d924de08e45ec84e7177d08e636a86f3106e204c9298835209a20f438587e10c9219f4a4794d72902566435785a30b4a230c1e68b76846b1a5422a83430f661b0c22a834306921a5424c82d70f660d441a786cd066a1b3c11a8b5716ca2d342cf948f047108d624c87b305ae1a5422a834906860d441a786cd066a1b3c2bd8235194a304c11cc6d5026217640de83a318f208e441b8835107e1f84416904d0ff6244c48b8a4d122a244427790d92aa616ac2e783cd03aa325c0ff87310e9a066c2c1845108a63134380c13b006e106c865423982621fda11ac5d90c921c44a22892318fa247c60b8837107e1b6c41687fb20b24bd42e6823504721344380457b8af61f2c2cf8c788f9732942bdc5d90c921c44a228c7d182e20dc36d8813105a41642bd954c8f671a5422a83430f6615845aa87cb18c11ece16b869508aa0d241a183350f662d5c53e8b648f6717643d986d50e2231e462e84e7105a4a623d9c5d918fa305c63084e70db620b441b8a3128890b7693994e885af126434a8455069e1b2436781ab0b2e0b5c09d82dd0f661fce2a993a12a091ece0d5859708a24bcc2cd83c10f662e9216ec6cf25e606ac2cb813108a2166c1a186c3187e0b74a4787f30fef417c51f47f386920d0c60942d788aa126497985b50b6e166c998869505ae1fcc2b095e88fe706ac367859708a20d241a183510fe60f043fb887d96f2523c5ba47f783561b3c2cb84510db61bcc16e8bc311ce2acc6398bb08fe750dc0fc82110782173c3fa87f31026413492382ab076e0f241eb90d911ce036a3d9c6d505ba1bca16bc1ab08aa1b3c2cb845109324bcc2cd869506920d0c16b8b6516aa2d3416e94b685af115434a834305ae158461642d788aa0d441a183490d2a06ac24c92f30b361b3c2cb84510fee4cc416b94ff2a9d0b7641b8835102641343d9924685af06ac107812d039a1b3c2cb8343124231846398c51015e4a7ca168ca51bea0ccc26882d705ba3e5a3fbd437257a1fd43fb87f3102620e4826924729f61eceaba90d88e07167c5e646c3826252ea24cc69508aa0d241a186cf295a12641e086c30f661764381859f291e2dd4515926e8e07) (ReplayFast.packedGroup 6 0x21e24a4d2f30b222524234895e918b279c4a992631189251637380d301a21a9436286c9135e222c4a288b7295e4bcc4f292630b3e279a86ec6eb21b943f62cd8e7aa1ef4bb437850dd87224e5a86dc6cd0d8a0e2286cc4e521974bac37750c5a99608cc15582eca17f4a4c41b50bba4c60af4ab950878d061b5c99785db0cbe5514acc84af0c2e0874078915693eb14644ec89cf0aaa27d282ec6dd256d4146253937887a7076c1e94faf8152127a7d1c1f7210d3e7e07193d69f33043c9b74f97806a4c027cac40b243502f60eb80bc855f0abc87b4f4f80be4eea21ec613087a44ac132475b8c26449c3ad4f4b82e64de439e881d002600149164f4981064c6a784c04b21a50cc6198832901b53b5602b90ad0285304665a83bb18213b2e33c86ae9d83015c2154e91a99a360273dd2f926a139a617982f106520b3272fc59f219d396e04e8af89cb3035406b86a29cab19c482e863e9ca33ecc7aa8edd22be3dda727c089011e127a725c08b011e165a722d2a5241a125a720c1650a9a2fc42a54e3d82ca0e22719c08b011e03248d688c09c5f057c1c44bbd96be2ef2714c6c92885389e2ee8e1f8dd209cc9ec40af81e602ba70bc5e1083e181270acc5b0b2d383e30686070bc210aa704c98d0ace2192140c281071938161c182790c0e37ee36686c5070d37de13582308c5f18bc3684df58b22165c91481f101b537ce374863a9be3178c12386069bdf015c0a34a9f9c5e2a7c7224deda6622f7401b4de9806e069caeb4de589f6103a6f1c3491515378687380cf006d28c637592408dc71b8c5184dd798ae4fac6384d6786824b62686c6e7293d341e045808d077123367ca88cd1e913416a7182c499f73e847d982d51db9316e0478c5a99bb07dc1da4ca7994e3e6476882d91e9d329e65382d105be3b2a653cec105aa3d2a650cb5f1921327e8d58595193b12f42e04c9b8d8e436a46cc63911b2422a64cc1a914690b2618582c8992313e49ad4c8d86160c3c3384c8786160b12641c3c90f0131de7aa8edd05be3eca63ac1ed02d531ce7d78ed505be3d4a636c04323a931ae11082ca98d307b408b816898c707bc8734c5b87fe00da5c1cd1d0ac2345a3c9c3c107762e0a3c8c3bd07762d9234bc6970f261e42006c3090dee173c2e681d501de08043aa87510eae1cec62d805f02ae00343d54c5b9e124de47484c5386260b32623c40b08e530361c48385181707cc0b54c0397ce2ef49c847b38d9e1b343d94bfd8186572a5fcd39d25d12fd684285968d4f0c6c3534bf1898e11225f5c5530a9e35da5f3c34126b52f86232849697bf44cc1c14bdd8a0206a45ea8bdba402165a5eac5910b2611d40d4908e97a706942c9481b9dfa3a8c7d98f7710363ce25e8ccbd198615846664bcf824e41825e5c6e916be1b425e4c3fd16ed2f16ae995cc97870e2408dc11b0da12efe7d98f5505a23e825dec6eb293d2ed630386cd06bd2eae5cc856117252de69f58bd096ef0d141a3803696bf0d2c5af4b718a7214b43684b6d97ce2f742ce8bce96bf0d3401b4b57897a1372559cab314c2159c6bd4ab38aca15845334aad8daa4142555c6d527d12a9e0bc9140953f16847134a79a94a29e2106c20d1b0927e64fc89ef0b3a278a54dc9d30aaa278a549c6eb09fa0d343684a8d8b3626f253ecdcf14fa361a545c6eb21b92a1e054849c9507058c1c14a818d9e0e1253fc577252215b253ec5611b6129e66f185a91bd929de5418a8d0b522a1253aca990b3a2a2a395c0630e55294e0b3928e8eff1dfc4274a4b822604543684a47869a0e1251dc09d039928d6280859294631b5c71a4a2b8de245448e94a0fab5a359a4f5c24f05e126f6a3a93b0922f027417740298bbe0af43388675098a023c33c868f122200a43648a3113d606aca178917076e166c8fa91e1272a19044de8553145526f650b89bd141e24e44fa86e1257d27ae4f58a31857a177c33a8671098a244401486c9011e02a4a3c91ef08ce0bc4ae39071272a180c26f84a09457244433c81ab285e0edc2cd91f523c24e54320904f135d27ae15e85df0cea19c4262951308e527361eb91f6922f24440d5942f076e4e748fa491383460eda014c08f07720ecc0d181ab07ae036c014847307d247ba488c09d06620bba2acc5591b01243e1e08c3a91cf2e4c2b28a2e91bf1b3c28b45598ab229b246dc3c111e5236637386368ab315646c848c3a4b2496a45ac54d23fe151a43ec6d50db238e240ac5a92b6d1fde3248ba08fe70f0445b47d585561f523f1c1ab0b2d1f5622886628f972fd411b8c988f67103cae3475d88fe471a380c3fd08951bfe2ec865c8d2b0a9c8e082a089df16a427746919a121bba2e8c3c1182516ae0a98efc8b0723841af457b81ce01ca283c67d25de4d42277c4e9217512662098d7288ab2ffc11b8ca288632004a5842d78dbe13b437c42d3878230ba15fc6df0b5213a48a786f88473104c6b342358c8619ec2184023846a008c11c8bdf057e04f445a42bf857e08d4011823917be39a46fb8565153604bc45a42bf846a008c11c8bdf116a04f411a823900462f7c45a82350472008c6fb82bf1c7a39a473586d5025e454c54d42bf804608d411c8e691cd637dc5ef82d7116908e611a8023047239e415f85610ace38140988aa6857f008c11a823917d60afc09e8023046a))))) (q (q (q (ReplayFast.packedGroup 6 0x11a42cb45a38d0e168c37c49f5821e05b24f7c5930b2e130c1ff89cd2bad279e0b1819493c71b5c8dc49df87862d4a191c0e9064601ca4edc95316be2a2a4ebc4a509a9274e02c825c939f156c55749c5824600da4b5c3430da1254e2f384430c75253e36585930b2e10349004949898611ca4a2c6cf0d92152a4a0cbc117ca158c51e47fd8d5e1ff42fb49398cfa4bd437f847f0d5d24be8048fbd1dce42e416a8fa69243078c25492309233410c28b45ad8b5a1cc2482c4a903c62eca480c20b11e30f741f948ed901a2142475c32d27e123162ef9482914f094c43c48a188e2164244ac1e3079a21d2443c4fd0a99220ea399139287521fe1cb820f07e521e61c7920690eb03c425490f4900b17644028811218a17e2438d4b30cb921be02c8c5a90db155c85f90d490d3019caeb8117006d219e25784a9096e40b242ec57d1e29216e3e4850a90ab465c25d85468feb0794045810322411f1e0f281b28eb707240da474f80ba45ea31ec6250b79173e253851d23d5149625683fb086d147e2e381d722c113be08b943c89c319aca2543cf8bbe19c210cc24f053d066e7bb83631f9d034e1678094801b23cc02d800d135625fc06983a10aea0032069c55313124f2441a904d01a6033c2e08219033626ba10cc5531312033c034802504322504ad2894484334f2441a904d00d2019c8a683c9070624a20cdc0690b4208648a6418b8bca498a006c0250032003449089e30316066c45388750282285c4f180d3019e17044c4806707764f244b5883f28461fec42a8ead0b9e3c3a0cdc9890ab6285a0c5c00d13c6262454d89d325721f3c41f89e32792285a008c1ab2a2d003606980cf0b8226240348067004a00640cd814702e200342d08ead13ea3e3c7878ffb03163d0407381d3002216845e692b3139d034606f9178801b009400c819b028e05c40a481bd1312034c06785c11202271400683cf01a2158436a86f3106e13bc3e4952a879f262406980cf0b824f74497400d9312034c06785c100d6019c032885513ae139c9ee89df204a142436a90d10f8e1f24256904d0fea1bf400693b08337066c4bf421990f23de20cdc3cf10aa034c06785c10a4a066c06980cf0b822624033821909c221c42ae8f0f02a60e5449c44e1826218f210cc06b00ce3bfc7fd851d1fc5066e29283c30dbe26242ad80691f1e019c787806b204a147c4438525019e009400c8219028206d40b88f2b03b2042c88987390e920eec0cd42198dbe26242ad80691f1e019c787806b204a147c4438ead026213840b980e703a621a42ad86df179a0c1410c44e19312156c36f84e08a4b3ab436f898900d2019c48c89050ab613a47c78f0f110e23ac292887f0262216c0b984e08a4b24140678025037a06d479581992a5e23b21e7c98901a6033c2e0806b00d2019c012801909e6164c3a785250dbe3ab41e789190ab640947c78f0f0a3e221c475875b129e05023adc0671e1e04c40e2885d10b50f3e75684f30b26016c4c480670eb60f0c45083cf02620714787887110bb05cc7a0475b9d5a1b7c035806900ce156c8128f8f1e1e147c44383c300d213cc2c980cf00ce00943ad81310366220c1a4895307191d6e0338f0f004a00640a0927b038a3d040b9939a8a4b13cc292474f89e6034c06785c113121684292c90109df0eec47843cf931227d42ae813110e10866379883f0ff620d43e888370fc213a4472903f0b9a149404184a52239053e25a82190eb5016e4c4805b135623cc1e789f9118a053c4f189ef10ea13a482588e5106a065c3e890bd128254bc4a2414f918a219c4fc80d300b6033c2e083cf11e626244d5814f0aea22520a7c6d310ba412c5e68aab106a0c243e8898309de412c41f87fb21be20d43e884e911ca14940a783bb0e9d2176364886910ba1ba443686d30d8a1bcc55588370cf21a2c3f0886f207e217e228866e90bb21745e688e507920f2c0cb83b510bd231643389f900b60f3c46289aa925f0e847fd48c592fe034c06785c113121b4c034806700ca26bc3798aab179a260c41b8835107e0c241e484e911ca1f843e887fb12923c1481f85250a46173437689290c1e0d8c41d8e9a912b01ac0348f8f204a23144ed86e9125e279c5e6486791e6016c4d589890ab627642b3886702622252453c131114d27e6069805b019e170447993a50d8e49eca2449e780d2019c7c783631e1d257e335847492a70f245e6494f819e00944a483d5026206ca478c8f1129d2526034806728d1229e1e188a6928b0eec4b543cf80b60f3a478d27b11290f3e1e789888b9f05cc2e748c58c2651b2443cbcd06c623c49e4487980ce0d8c77f4855931227e42d0859f13ad0f3e4bf85a1135d034650b85a113bd016e4d586e7132e221c47986c7131226bc02d83c10a2e0eec1e188791349016e375892913121b9c06980c1118a13743f98973135e215406980d100ca016c16786a5134a191c34184d10f0256644de8eb3079e0f3407485a321e92316208842126c22642443c88700ce019401280190292051c107889d87420652443c9ab11e61b9c4cb89a50da6154c4c486f3106a413441b88130a620eec1e083c3128921e632386e701a6034435286d30aa61bcc41a904d107a1c2c4068837102614c436286c700b6531ca578e4703c6167c2689087118a252444e888724c6) (ReplayFast.packedGroup 6 0x89c1a4834d1dca439a7b0d09d0b813d7e36386cf070d3b960f2828507e5089e11394c307060a141f98ed183ca14fe08881b4844f089c1c18285038a0fca113d4dd0ca606f4045806703da31d408b81bb0a321bac5ef868f044e09fc14283f3038e5224a8085df26ba28c4368860b041a15dc01b853d0a7e109401c84db2b2248e47728ed105f63d7c76e4ed19da23eec7e0932b1f7d3b96772900d200e4cac8054f5fa27e3d8c7b0932b1ebd564676e8ff31eaa3f847e78ffb1ffe3ecc04082df00c60c240f18874a9bb1ba4a6e558d8bca177c32955898bd628c2868c1e504291ff632185d70ff941ce94090d10cdd0bfe17f907292833a3c4a0557589e24a7a51cc4e9147155be238866eaad70eec6325565882211447d74959a5ee0bb433c895898430ef46105085a4f61f8c66e90849aa70eec6a9556383ee1702ab0c2bd0ce955762348674815702ac06280f921660b1aaadc497093e03e405555558d9a1b141c25549849e2a6a5fcc05b17f14bfe25481e30f553e6e24995908eb704443ad4f5181da55227a6cf4d1f360b647a84f4d85be0b547a6520381de480a97ed2fd25fe4ddc6e5555380a6316aaa7c69d0d4a131433a554d811202946f445b38b9216caaa5c03f0c95061e0c3816aaa930bf4897553f894e074c0ba851d2a7e003c397553f82ea074c28e8f4ea37f129c8df552b81ba01caa8bc5df0c1516f630f85bd27ea194c204860aaa2712fc26f54fb87fa4fd298bc1d7262d53d633591d4a9e7132c2e05101a202055aa77c3b5059918be31586330da118a6314862ea0eb075c83a516f81ce05e40384f4f9e9e10da880d10122dd53a606b80c309bd538e99282cca9b303a48b754d78e821ea421d54cd8a4210eaa5dc0eb0e9d52de0f9816ea34704048d154b5894a0fe422c54b385060fcaa4dc6ab2935046e08c811aa963183c21d5075895241d22e1c1f70cd6170aa56c1d505f61eaaa52c085060244baa4fc4bf0b81524e2039064a5b7461496d549183ea05aaa46c03d0c9703ac03944398c9610e23d3c0f10d5a135a325c7a70c954ba626192e8a0e7021483950a1a1420992a45c30704c53a4e3558e92a673187499c54858262052a106cab3041944ee1af805502853bde29a852b0da13a4e078913a843f087c15449419e723a4c0bb8ef691cf239c4a0548396be4a32a3fc6eb0a9551e63189306a67b13a499e415b82e6056aa3bc1e702d551d60e5946e92cb037c4b2546f809e0522a36c0570291275e23f89d6a413076439e874d0eae055c904819ca2ef03ac26b917700e11cbe3978f4f28d3004c21b5465877207bc1d9545784664fc2719c5bf1c66036aa24c11d03651de636f87789d7713c4ab449eb93d63aea764c273054d27ae4f588bb077a251c94b83c111ed3aee4d689a70c9226524b1c4d10ba5232627285570a110666464896281270ab40478089011a022c0498ec91d76114c0cc8962a88b1084727543581e21da24aec3bd12b94cf6229933d0afd38ce0668e32a31f00ec8c791da923b4a5c48e5381811e02349c049eb811202344f5541f8d92507aa17c18f00f950b60c78142a81f0d2468353ff811e023433a53fd837e080a9f7c515085d4a5e046808b252d4fa6952920d09394f8687782f2a01300cc27f8597201216429eed56f26ad4a8e250849d0822114495153d7a7a60ae4aed53d3806e06c4aeb53c7811a023c8ee53bb884e51da9d2c2bd27e24e7617880f701594e6e12582eca72f104c9ab539581f647029c8c4630cdd4de631f8652a6df06f499547d98f3e1f629afc1ab2a5d4d6e8c78524a6a70af434753358f3e1e5a997c49524794cae0728525090248ba881c0eb22054c8e24091c6a637369ca328d7ca6030eec5c14aa98aca29bc3248a6894ef35f43248d82949f293c11b8aa894eb29dc53a8aa2a5f31ba41c646b38d664aaa97bc5e50ce1009e2ed867b0c8e009a911c3b12446569a402c31f10094bae297908aa5d3102c2c4847aa58f292c01b52c38b2e50042c852bfa52a517a95ec2b90771473e00f91cea56f03a48b652b381f6085294fc4210a2d2ef65de8036a53311a4a194cdd83e23372949c4f9188d4a462e482049e6b03ac0738f34a4fb017407482f70e6149ce9f0916ca4ab13c4926c6eb02c61532925c59f276113b636f84ed0df902be02380aea48313c493e523180ae145a916c67d0cbd41fe9a290cd20fd486e26591a8946b044451a46dd8c861a0c36e90b0a3ef0c141324a818d8e2a02131c4b504c5476e06f8072a3ab0c5416651d3897611328e8c273054146e635191db0d4946ae141837ca1ef43dc35a423d80820b7c11e8f9ea3530c6c3514e8f9d1e05e40b98efca2f700c40a05179805e10b28afc03b0129456e0858156a29f292c0a0514182160672899d325058944ae261858d26f5449e0f783af24294486261937aa23b074c0b9806ea2270b5417b8320a1a3100c21650c58eae081a85fc3fb095a10e285ec6db0db232fa843c51d14c53b9e00e8ee6a0972d841dd8b8aa01307c40d9437d86fa0dd41f94f05810a020c75d476984360b443b44ee7806610b2756c03500660d4c8c24e9b8f3a1ca2586cb1b161e167c5864e4781de474263ac11718e92f060248146889f1304202844e97670ffc9004aaf896e12ac2e64a9b8bba520a50bc32d05d927e6877829e8d0f)) (q (ReplayFast.packedGroup 6 0x31ee61c83bb1a7d1b9636c84e90b3a1bbc8ac85228caf15ac8458447098e1b3486b865b045a19dc1a7834b068a154c19a84331b5e31ec6e38d95199a1b9432b4c7ba4ce352c1dd8c7a99d71b6c36a8cea8fa72e641e08c328cb701ac2b58447019a57d232bc4e90b3a148c3e987e1105a40fc32b865b1f55398e54f8e62abeb049409a8036a7fb07449fe48ed8c8623b21c3c34d070d4b7617c92dca93f07dca4f54cd89665332a9fc0ef2a7d056e0e9815aaa7b1b7ca9e500988ca4022889c0e3222549f6042927c97bb00c45ee4c9b8d96326a9d5c4ad275552d623f94b4aa270414a8955f3894e47aa31ac6e70c6957c60c78844830f079c0c34f3581d23cd28edc03b23b549562b5925492a71b9c4a944e1898a1382480c39712014b960e592e49da307147684f0581023c120ddc1ed03754cbe07c932e9f2f00bc7cb4f958dd63e52784c0651e1137d627c8df497870d345e1443d860e10f25eec01d17b9326e27f8c9a80ef05e403b46e38daa1b8aac2c34b2b0936266c48da50b423662a14c66f0cea1324a14421f843e0a9aaf7c0f524794ece278813127653d8e2c68f62a1a7015486953fd81c24ff2af6c141028a015c953515b83b2456aaf5c20b07e5457e16a915eab13019c0468221021e015401b8313217207cc92c83ab237656240b54c63875e044463155e9862a19ac92c541b8d8e506a82ac6c50d9a415295fc13b0252215a875c4130ac24afa2bfc5cd21d615faa4ed49d0de9579e33c92a8abcb1c2c7694f0b82a63c2aaf1c3cb298d54461d895112b8d578636c85610de620dc3e488c89ec307ac7b052efa5de1bc2aefc4cb0d455776208850caba709cca7645ab8abe16aaae8c2431f75545619695149d070c5c82083b29c2b1b3c1a4834b03663852740ce811d061a2c7444e818cfa1a0c7404e8b9d0e3a3433d8e8a9e073cfc78181731d5143ce040805d01be43ca88ac2df01c64452ae7cbdf02d1573609989c4ab97075c0ea8e7aab8737d423780db17a716dc5e955bf8bca17a416648ed8bae52bc476938c886319f42189356ab7719d4adcc66f062a1a9240fc81f0d5d565e28a9596a7df015c9f755b587762d42ad9c54d021e22d2118c2c3046156b60d59578aaa33cbc77d81731d310c5e18b8276a7930efc55e469f8b3e437a0c0c4f10a2e015c216803308060ff42a3854d03ea06040b4869f26b9300e1a08c02a66f0f541a49288971b0eec5c65329867e20b2910c4d117213a6e02184151d36025a6afc56721a9328e2ad93c8953314cc63a411f863607dc0e6811f07c606aca0b450b8a16104c6ba47858c92373a1b5d5511b05047e2659563039a04441ea8c632b5a4ca404586eb023e47849108c9106ee0dac4a98ca100920154152411f8c821bac0fb81cd02220f54631858d023e56b4994819701160f2426586790b36478490d92210c3e4ce45f3833506f20d2c2a685532b5e56cc096818f006e103cada82ab25960cc408384cf1532328c8278d290f0a0ea2651c7850752349a3c2d3370f092a6654c8ca30776357a54cd04f153156d6aae91dd085156ce5e08def269a136c1998106ab5f04ec28a95b8ab5b0734ad78641079219e4ad655af80d601a40fb831b099645142e081ab07c61bac8dc55ad93561e044d74f4b894e3d2aad5c1d304054ca699491f4a1872ffc2f790c3003e0502ad4c4f308d24b0a055c5df2aba545c9a6822100a20b9c05555a7878a0efc5c64bc980d62f22ad0c1b3037207c42c8559780ae539c2175591880e111aab5c01f0062050aa80c031006a281493c842ea9cb30d461584131859537609c812710ad536e07a80b0a99719f4a6554b3873a0d7a3ecc4b30b8e146c21b87d90ad1514625c8472a5cf12bc97353a38c96129c9d1537d809e07329acd2370a494c861358a8aa6130454a6d51a1873209bc1ed8a828d4f468435383b2901f0d046b3880ea5cb03d489fc04f01594156203844aa01b19d417884c526f9402e54f8e74859700d416282cb062a4fca803c6490f013f0602180e1037e4b940ce4fbf831e51027ddd26b0c113d3615e82f09da713443574ecf90021ddc9ac85f8870f0f54a978117072a0e1a761c4f109ea387a730c4130bed391602a887887270d041c992888c6b179c22186349c7f0d041c98a8a9c73092c43c4e21a16e4be25ffc033004205025d7cbff17ca13445d74e05811e130c9844de18b3a4c826a9cf4d1da63b0c1688ece9a770c2489f4aa19aa6322254ed56b1a752a666b083bb19492a3e2ce8e38950b539463e4227844e023c7af838302222a3c54281c512824ed454c86eb251a4a3c1158349080a378409d857695332a140e28227151e2a562ba8940952338842d08e3e950b2a3c0888227036a06e40f283491f762502519ce431c4a3982113c111044e065c228838304be3d7c54881b50372035c0f2834907e64a341c38a750dd209e41968e0510f243c45198141028a008402b851708e6154c25084cf20aa2a8c5428aa1153a1a0c15f4a91952204ec02b8021276a0e0c1398a951c8a41ba54acf5f251e29d42b88beb1ff52a460e293b507060fcc088808f00d23d7c1358279006e316c43c8405270e4a3c2ba4a8f87062a3c0e294b2951f0e0ca5981e5256528ce5478a951532290c5488a33046e41727ddd28d0ae93d8e0f894509dcb07c487342278706) (q (ReplayFast.packedGroup 6 0x218a067c30704c503061fb841480d7095c5da405b80b604bc034c00d11160cb4060405b801a23cc19687f2801b4e3c006402584ae0bca00cc8750d5d003600c806b00ce262401289ab07420e541cd88631252016c00688f30ace41142788337078620dc41f855111161ddc3fd859b06b208cc03494f10fe501a64b99427134900964d58019004a2a844c4806900ca218c153829f0ace190411990fd1252411441b877729c223cc09e9471111603061e288b6804b006400680cf0182019c032813d026e085454a8862803326ac5fc801913122764034806512f225fc15386d9277a4ae200cc9ab17f201a40328989003225e4153829f04a643742b08641046646544c889290db61bbc8759059106e25cc4cf87c92166419c4c1401997f2019c0328025003205240a3820f07e606541e4855300d201944bc89af134a0a9c14f86d5298e190411986ef132e432c41b89910d7a4ad25fcc97907420e6c431942512fe15dc5fc50fd80d2019ca76928f079243f44d74aa18ad62a82387c10b29ad05460a881e30e1d51c60348065065a51c2b03c59b21bd57ee8878713246954de0859536ab1f129c21b55378af206724cbc651132d53c605482f2954304dc550547184960a7a0cdc19b1df9506e1a1886aa51f01ac034806728364a3aa08c253053d4ef632093bca7ef192436d92eea7934ebc365927ea767175c32185f6a703157c86a4a3b842228ea9bcc1ab16b64a1cafd87e296b71b3cb008adf85860ee2562cac515be2d6a7a7cacb07862d825b7c6d1076244ca576c6d90db62dbc1e28aec9d1309fc9bc4e79877a4f226a9c66f0cea0c548994c7186262a12632cd1509a234925c2cb85078a2bea623c65d0d5d2dfe525851321a529160198025239621e246bc481102d18ceac78e7929e23a22318c08b28e10bae5228c6518e10a1e2b682759aee3ff2115c3bb16fd08a6143804d07fa0a2c13e806504ea0a0c7a7822b20821c045f88449254a033406c80d704ee00c4114950127664fdc136c18907e508ae7a78283009a0ff4145827d00ca311c11580cd04da57d2115c3fd188e18cc318844709e20494115803718b6023404489eb27020bac6a9941111ad3d3e02683fd00fa02fc063909b089218ac13692c6988f4ee42174275809a09d403e804d04d60ff413993850e0213f45f8818f2a6d09d61fe804d00ca02fc0638b5f0892111c13a862b0f111cbe397800f1e9d16262c484c3188d415e04590572c0614faa6bd4d702ad569e2e495a692df0efc4b753b7896a10ea8aac6eb0a9a4edc3678788977b129424084d322aa02623c4ca3117790f4e0ed83d3074e1e243a4819eac0b06f4a1e55cd811e5474ae656038da2580628084ff006d57fe7ff86ab1f6554762058d66a8270e741f953dfa7be1e8226bc4ab0d56135a6a5c59b284d278e2ef8d4b2b75197ea09946d0c150b46378883710264bbc168865e8ed31b5c33d951d004e278c977883d0ed21c2c07886ae804f1b5c01355fdaac213149315457863e515aafdc4712b8d57e62ef946a95cb0efc1dd8ae49d270f0c647421d843a3a4aafbc5ed057619c2880c177220156f615e82ee92bf13144af523babe648ec90b542b811a50aa8c0c0832301569e25280ef262e4672ac8c1ef075a5122131c0df04c5319664485a918c9549e2cf859d1b2d197623f865c9c0342cc700927e9a9b353484154ff97562e8a963c06500924b1a0d6c1ad0b6e4ab2a4dd2fd0ca63ff2a47c3c315793f0e845863e9f530efc1e28b7e9ddb569c58183bd15993a1e255949a9cff3ea477682d51f8539d67438e8d0c8639fa70ece1d0ac639d2a41c5e51ded515604282f7225d3a2e08284de8abb14645e28daf0aba29c2740ce811d15447e9d5911f0a494fb620995271cc14e865e28d94a3ab1b243668636a32312749f684969bef0aec2f68df6a2f311a49195159ab2218fa8a6d29f0d964a2a888c4d10d6942d6278856b24aa57d41fe8516a0cf15849a14fab803645e27c4c5dd0c1511ce26284729cbb02241754e23806600840a44d4d97e24eda6a5c69b246532fe0658b5f197d351602c91909a834bf47fe4cef847e093401b4ceba15a51b265fc6eb2222520a63ec3bb1a4d31eea7f8c3c98df43bc833849c98cf0a1418882ea86030c141808f689543016c9d043cfa08209dc18c83ce953b14cc91292ac950b1b2436794e28dfb51541dd83c316011b963248d1f077e2c4232dc119296d195e36686c90d9e4c9418891d50c6d0d8e2b5908b0cb60d141a5834f0d9a435c11686770452195c1b18aa10aa615ac8458447098e499c32d834506960d3c36690d7045a19dc364844b04524f64320865706c62a74ade843326a220d43e886e518e20eec6a146e589d216a429143638d9a1b2422593d90c82422c22384c724ce41942a9843318ce42d41b18ceb0dde20d48268cbf24ce1b9437e83cb1a311bf637e8e5f0df628cc33e8e228dcb31bc1dd8d4086c71b6437286ef141e20d482687d119822a142d0914d0a4e0d8c7c44c678c82422c22384c724ce10cc63386d90dca1bbc41a904d18f631f46778cf90b42523c67a4c7d98fa35346a285a1291e352263ed04d1a7e0eec63e4d3f8796453263dce231cba33cc6a383cb219d319e6758c7b0d9e34fc63383bb1a7934fe9ee84112b0e34fc60f83bf15b134fe1e183bb15ed) (ReplayFast.packedGroup 6 0x4bc125832d02720aa472d807c8e2308e43888d79077a330487e8d6512f632f46c18b93079652048768e7b1c0236026b2d351106e200436a83bd20ce4a5420891d5079639ec2cd8d65174235c47308dac9acb0f2c73d859b21da19e49a88837252a1b548338835209a1e0c1de95e3290234fcaaf8b9f1cc236aa69fd3c907960cfc6b68d6925ee34fc1558d652a420ea28ead60d16d202a49a68991199143f64ca8db7198a2e6c1e5948121da39ec6da8e018cf2166cafb8c9902722282660cdbb199e37346c38ba511621b6c6ba86ef106e20fc40092950ff636c44c8841115523722388cd1f1a2e2e0c65486db1a5234949a89067106e20fc68a8801252a1fec2088d1d1552348c388899116f52aa68598e0121fa1b2c25f93ae847308e4b00823915522c2e4d286e516152aa611c8aa917060efc5849467161d2aa611c8aa10afe2aa41e583bf161a39ea554c2390afe1b6c37788370f92345c9a18d1a954334a41df8b1a8aff2a84654423984724bf44d28785132e0f2c6bc857f1b0a368c27392b1198115fe1e5833f077a1b841cd86410de62ab441a8679209a1df455483650c92097c5d091d5255d08e611c8dcf199a349c6d183cb198221346bc857e9983397c6d7457fac26361211cd60f106e20d441f904d0ff62aa411c857f17a229f41e58b828aff1f84660857f07960ef41d28d871b4a2e942c292952a5a11442088faf1ae915fe3f08d171a52346c94a952d09ce104468a8d1d0b3e15fa11cc2391af304bc1064239ac1e20d48268aa9106e3304b0883bd2c2a35e45cb9295065a092ca788238ac2b584c6c38e5f1af5584e3e49342ac2334a468d8e5f1a3933063e48cbd26863302554cdbb1a3e33146cd83cb1cbe369a53bcaa914ed265e4cb8cc48f0b36ec3c28dccac1f1bc48a886db199d583665e8ccb116232eab05c6990d36036a7e1cfc324655826a61838cac07101c42356019caa349a55ecad3157957d661b95db87822e72550c3bf15d52a565508a94abaf0f045ca55d1877e3492872d0e5053d573627889c6ab8f2c645108567161d4d8e51a95ec9d97133c7654fe9818a0c6403e82a29fb31b449b1850f092d3f5e0d183309daf3f647eb848108fe3b5a7ebcfd7090a3b627eccedb1fd2120c7ec55c388d21f32ae0c1ff21e956d63248a6f0ace36b254aca9516f551f6a3e8c32a7bb4d849ee8dbcab5f4e2414f49a5934a349aacacc3d229230da761c6cb1d85456636586cf22b155ce5fc8d26a3270f0c5884b518666464a386c70d19452b4e1e183c516a12af656983c11579554e1a1897b073e424c11982510482048c8a49309138e35fa5adc0f7016100360068b5aa6f300349bc4b7f801a2dfaa15c00d285518c60068630a2ab00348aa5057801a415aaa6c00d2c05544600696008f1300343c45507801a573285ac00d2169434e00690d299df00346775505801a57d265fc00d197d50a60069428a57f003495f4e15801a3852a81c00d2b8554060069510a9bb0034ad74fbb801a3eea702c00d1c09535e0069500a61300349844857801a215a4e3c00d138d52e600694dc93b700344ed480f801a203aa38c00d2a99448e0069122a8bf0034aa952db801a4b6a437c00d10dd4f5e00693d6979700345e553d3801a4f4a935c00d24d538ce0068e32a32700348c94919801a2462a12c00d2bb50cc6006833093df00344f747f5801a1fd242ac00d10a9271600689c49bdb00346f64de9801a37a23d9c00d0f6537d60068df498b7003462d4ca1801a32825e7c00d179d300e0068c02939b00344e653bd801a540a5bbc00d16ed2d7e0068b5e91c3003447053a1801a571a9c7c00d2bad4c2e0069594a4f3003493c52e1801a54127cbc00d1f2d4ad6006930aa51f00349705243801a490a8cbc00d232d472e00691caa3eb00348fa5199801a4662419c00d106541860069060a0c7003483140db801a036a01bc00d006d410e0069042a4d32c641e18c3c93234d5c9a384110466264290ac343073e4aba8cac86324c5459e26d842921bb372c6b9849921ba36ba893c413160d43f623495c1216543ae90a85949cc302a441b926910024a5427186bd082216442fc93ad08c208cc4c1ce8b05e522c632489828d6f1af473045f7882643ac35b86b9116217da86ec4d12031419ea96945e935f26bc5784e55877e2c625fcc3bb18792dae2f28e5496170efc58b4aa1877a56d254ac3c1183127661dd9506935f0f0c60c49ab877630ea4d2cd1f0c9234924cfc0a905e1201638588050d61265e6658649199926469d68faf29e20414a87498996d635ea281c0310a05260ea9694b892ff0eec61a4979857a55ccab0401180221f8a494c929075e1a1a4b9c4cb235924a6234955d0ce617948f048dba4fe4a6436588da91e700340d5927b02722d6a46dc4692aba449c2ca44999b0a12646dc48a1801a58044508036916f218c368488b86a20d0c0a04863801a459a3f9c3c31615160e00685828e4f0274ade46d98aba4e82205c00d2ba10ac615c80a905621004205849e8563003408a803684c70034a18927b0572580210dc00d011251bc01b90430237106c28b4069875e06da033c04105b2086c04a872705610196087816a80b7046c0b5400d801a0cb445b805b00d204f446d405b9356003402d806700ca2fe42bb8263060f0fc44a0426380b6)))) (q (q (ReplayFast.packedGroup 6 0x20dc1d482390fbe360ca648d831026200494a841106d63ebc0548451106636fc35f8dc5268e491c11995469067452492882331e9a37123efc3672c1e20d4826883d075208e43ef820d041e20cc35f87f71d2120ce1068653065a0e841f98f3d07924f0ca3985c71b511f7e11c83670752583c41e870b0cc21f7c35f8837107a1c2c41a904d0daa0cb42a488330742083c1f983c927864aac2cd8d811b564a542cf955f1cc2367a419c777100220cc4c894f1187208cca704833906636046bd8c431ac520ce40992951162557ca728a5f12ea25c446994cb0a0e0cdc0a882f713b11afe78986be8fbf194c19687df28121a7481d9005074215da3efc2bd27e247bc11991491afe22c46b646618746332c493892b135e52fc3c089bd0d5e0bec07889208753198466283670472265436a83a917360f041e28c3516220d0c09790a514d20944120813d1afa29dc8a990d51b3622540d5951125090ea61d48b11078630d42a4c34307364aba1d4cdb70752435498d8da71abe152235fc2bd0316244435f43a9906a0ea482687de8cc333146db83670472583c3308c35106a41341e183c116222e6c1d487df9b6a19f4978859b1b4e492ca9e8d9b25e636321d4c995057a24441d48db30ed3062c35fc6990d36273448980da875320d482694af0b3650c41d48d9a8cc308e41b3960f198a36dc3ef8d7d0cc22e6c1e2813d162119861a18835209a20dc40986d50ed236cc35f8db50cfa4aac97883c90b36496c155922d0cc217542288ebb24ce36342d48d9a8fbf0d9cb078cc504721f7c5cd83c5162222542cd8833004522561a18835209a433c1e4941b121a366a419c99511e6366c8578da68fbf08e41b3960f106a413441e870b198a36dc4c9898f0daa0b3c3b48db30d7e36d433e92ab25e21ac444a86ae8d7f0af435f818a8ed30d0c41a904d106e204ca3989e5079249746da46bf8cf2320c92d4367847236ec3c28367187e3734667960f106e20043b48dc3107e1fec41a83c1174a0cdc36d89b107862c6c35f8d870fbe08cc19693f129e237246ba85d925ea1c1420884e30a2e154c098812902764afcac38ebb0dce4e846d88443284e1ecc2cd942305b91f7e35d8dcc8ed30f045d283a3287608cc3b4832d27e2372235fc3c1174a1aec119832d27e253c46e48d7508264bd21b3c7852c1e20dc4008af1163608e41a18dbb078a2e9441982391b76333c6e687852c1e0d9c5858dc3026e29cc1a188350efa1b6c3ef905b0baa1afc75d90c91b2d1f7e11c83430fbd2c2e1a1883710022c2a1b3caf116360f145d287852c1e20dc4008239068636ec1b388338792496c15e8dc90d831f7c9a343679b0e2bc458d83c5174a37343c2960f107e1fec41a877d106e1f2440082390686333c36d8dbb13622dec1b38a73296608cc41985fd268e179c2098dc92ac2119c6ba43679b0e1b6c0b88565119214246cb84e30d821b9c3688367029a36c42bb960721052dee11c83431b9a36ec6e18b0b8fbe50ea578c785047204f46e68ccf025e29ccb07883f0ff620dc6dd86db1b0e159494a88b1082235d46d88af11b4a330455482cf00452bc6097915314e527661e09151107a1c2c33e88d300324fda4d7c6790d0619f4663818b199120169aa8b088be736242cf85a91b1515260988a68867f153c2a48443254908e619f8d271caa08e419f8d27077604f461e43a98b3e369a19fc3a9067e15fe4ec89ae867f0ea4550857f0db608e409b85f31cf20efc19f83cb162253f48a888350efa0d9412f839b04961c4619689f9291117ce11c813714ae2c2c2f983a91542269411c813714ae454441f87fb106e204c5788d251a3e347486f85a103fa167c2cd86f71a32258c68d926709e23454228927f0dfe348a2f9c3a9154226942bf8239026e454441a877d15e20f145bd86db0736092c19690a529120cd487790e4875315fc11c85f30e220eec61f8c35187631ec1d486c38d8630ca1d4c3cb067e578c8768e7b29024d4461b86790b3630e441b883525ee1e0c82682ab075230cc0cb8e5f280630c2388c5f3152a15fc11c8d1f1a4a306469489a50e2220140988a571617159c68e4805a2a220fc3fd883d0e16349435d8233065a53c468a8d1d284e1bdc7694711a2a220d482686db200e4f0ca3992ab0cf2166c6908d230bca57dc68e85a11cbe346468d8ebb19320d4a2f9c13d047115fe11c8ca90afe0eec09e8c06847308e4ab982390be60eec61f8c2d186a30ec60386d518f60f2c45790672bc643b4a408711185630dc33c8c3922f230c2388ce7b0b3e30ca2f9c239152a347c68b8d251952306469489a50dc20f0c19b915115e220dc41a85f31a362e0c4099067252a345420880a91f5e4d342288d230cfa1bfa2f9c4e70e0a216c2f98ece84731c44b00871116161c44550857f047220141df8b09162e2c449aa83cb0dc24d44af19067290243b473d8837106a2c5433c859b0f06413469f48059542347c68b8d2515e22e0c45883c526a234545bd8837107a20fc94a87fb082234745548d230fef19f4402471184721c4469383bd174635e43fb864119791fde1de8ba31b9e33341e5839b025e373c66686e11b9636e4538857722ce049c3fb8dc70cfa4aac40288508fef02a4234934d150e31bca748169193e07144a047118e2219044d283bd197a1fdc5cd4cbd8736) (ReplayFast.packedGroup 6 0x323c35f831c8dff054437f812f0682191c4f58a451c7221e409c91cb027a1f445f48e030e1a38c437584fb077a355445b80228e1b191c552870d12d11f461c883410c821ba413987cd870a254c1c4877d87ba05aa37fc6ff12fe269237fc15107aa4efc32383950d7e39dc72486d50b3e1bfc552856715561aa462a46ff86924efc1da92891c92065c4728e308d7f0f541ca94a082a31afc59d81511c720f145f641518d7e0542372c2fb25fd1afe58886bf0c8e1bfc1c88e390dca0f145f446ff8d7e191c1ea839529420f0c64546e5a12609441a489eb0c821ba41398389021e160c42b84071be51afe58886e5077e355a31ac34106ce17ee08783888a4f37cc2038e1e89d72f0c60643a996be1e221b4c5a10ab62aaa1b3c8e110f10c761dd8d5682a33a4c59d414f82a20ea411c92fd0fa631ec324959f02a2265c1d4823906ce4bf43e98c7b0c9220cc324831d1b060cb497e86bf026218cc2ec86491b5a0cdc97e89eb0c821b5453795b520be49bc41b883509c620043bb904d0efa1f440a7813b02524afca7089c704664e84a7884430c6a3fa41b494bd1bc90da68e78ee7085a316c31a87cd0cf2492c6d0414f89c636b46c9958702a61684a9e84eb0822149c1b4814f0bf50c76196864925fa27aca6483c321aa2c5c41b86bf102618cc2ec926f09c613942738d931b4206ac3f192f3147611442db85b50dfe491c71989cd0cf20aac138831c90670f0c58b47d38c9227ac3ef8d930a922e843e98dac8fbf0d0c852824104a215249848699138e52e42f2812b02461a6a3e9cca3106e1f241e292b9162e04f46c14699a61255a21a8c4fb138d05460a8823906a21af434c870580462af235ec90f17411a661a883672c1e20fc3fd8835209a20f438588370f6e20e40a883a904721af455e86992b861f4c7b287050782301c618924b1cbe19e434183c927e657d42f28671058604ec6f44705ab862e5c382924b295e19e4afa93f324661144ab3813b27411a6636a8699078230ac3e98ed309a219e434190f72bea0b84927845124651a663e986990e0a17342b38131145d1c162cd859f28462e5a35ec83f0ff620dc3e487d30d821af438283c1185a4a549a18411155230c2382c83f0ff620dc3e48b93252a4d0c2088aa9172d1b065d583c1115d1af635e83c1185622c461646bd972622c45c84351ac1e20dc40083a904720d0c1a886bd0d82371235ec35106ce583c0a883a90daa08e401186bd106a413441b881329964b2495546bd973e0f1458a469b8686429412890ab0bfb04440a1435186ce583c41f87fb106e05441d4823906a22e842fe8d83027a19722fec5fd0aca29bc097865d878a2c5a2fec6d520ce35c46d690af252a36842088aa886a308e41b3815107521b541a886bd0cba4a5c1a190a50736094411985fd025610442c184672ab5197635e823906a20d9cb07883d0e1605441d486d506864294119905b0baa45241cd824104a24a5c32e869b099e1abc33c93f3275e160c4e2906d149615dc5598ffb0dce17ca35ec23906a20d9cb07883d0e160ea436a92970686429411985fd239610449f984670cf2534c24b435184720d9c0a883a909b60d4432e4699a4422e6232ed29706861b54852839b04a20904119914920b6175434c813720861a6c75d85750db2197234dcb13078a2e7234cc6d506864294119905b0d7a0e6c12886990d361c1433c88330fbe3ff2419c2910f661f7ea7f83c510091eceaff8ff28e0b0e6c0918343214a090412892970daa4bbc3c089bd063e0f242cd95eb0fbe506234dc5530ada432caa9469982862acc2bb8115293619767fe8ff305224ce4aff435184720d9c36a83a9025e136c1a190a5073608cc82d813d0d7a2acc2bb90cb1fe626246b14151847205441a88b170786152461d435184720d9c1d4960f107a05441a887f7162a0f0c2a48c3886a30ea40a883672c1e20f438582390cba0d4438282bd25a6062c78986790d321a6c8f894bf139a119c18f83b32a020eda1a8c239057a0ea40a883672c1e20f438587b303163c4c4ac8679297e1e044de831f0792166cade83b3076e54a4028834f06a2030c3efc8a103691ece11c83670752583c0a8865d0e0b1524330cb13078630da32ec83d0e1620dc40086832876515ca5f415186ce583c41e870b106e204c400883507521b5411c86610fbe05444d388331b8a176497a8991082235c426d813d18760cdc38284e32b0e04c409d81290cba1b9c4e393a108861ecc22882dd248e06ac23582ab112b0edc51d89cc8cbb194c34e94a90cba40da419c6bf1b7e452411988ea82a31f7c1d483670daa08e40a8855302622f1441984f10a2e104497a87f91b5520ce15e85531c122f142788517027604a42089379232a218c2fe8233201905463ef823906ce0ea4b07883d0e16198441986bf107e1fec41a904d107a1c2c16783a3065a152444a8c3911a604c40a848d3a9e208cc35d4895907a1c2c41b8813100219f49a394cb0a0e50d435741518daa26844ce8dab1ade30e453685a31da61344a138963066e1a2487b815121fd20ce3ef823906ce0ea4b07883d0e16198441b8777059e194c41981bd2c1e20f438586d528124f7434e94bf0f021abc1e680f102620c843b987710e2e1c84aa58c6d1d7243bc7794833865a15249f8823329c256523efc3672c1e)) (q (ReplayFast.packedGroup 6 0x15ac27888ea954b2c2caa487051616094c5524abb84a64ee2382c70515291af635e8be916c12ab69f58c7891a73d3c4698aac918703541ec88c2956f2aec1de83bf07762ada55dcad1169e0f0c55d4ad1878a0f045684b41980a0f045b34b0b82a2053a34ac0c504e21a5257dc39f0686424c12082510246215c34c4aa98782523a4cec10f2921248620f93bc90fb028c70746f39496050a330c5dd27260ff49ec44ed806e49ac518437185520dc4151430f89fa29e20d6c41f1241054627681ad02a21904453830f0abf4f3461d44ed90fa157c276864706aa06b40a886410de6107c7138d8f0dc6370c9c08835209a19844ce85df28c2576a4cecdc31b7a502c955959b079236749df899c90fb157c2768647035a054432086f3083e389c535835507820eec64546f38abe13b43238355035a05444f58aa910fa1bccac34aa9a7aa19822afc4ed0c8e06b40a88b9b02a227ac1e18b13025204ec1dd926b0abd13b60a8864116ba13b2469c35507823d3a276c4ed035a05444f583c3162e04a409d926b077655dc69246f389ea155e27b8b7a89db13b46e68dc50d16364c1b48dac89db155c0d6815113d619042768427083e0f041dd83c317e635645a08df10de513b62ab81ad02a227ac43e82550486410cac3887d049e13b45f9487d8c8218322abc1ad02a21904187c5dd1736385c70f41ad861e155c637815110fa05444538557061e31bc0a881ad18f521f61ca864123fa177c374827327262f0c1fe8b0a8de70f546f4455782a2308c187c1ad02a21904187864710fa155c2ef926128c208cc37986e315f60f045dd46f382a21904554855790fa0c3c32381ad11a6155c7068e111bce19f41b48df88aaf05c42ab86e30de620dc3e488c91b1d234e469887d861e191c0d681510c820f0464785df28c22e7432085df10fa47f2647c3bb0782191c1aa815118f6501c645c3990cc22e74690820f065a320e1ea83f298f7190437485dd04e64aa4aa493d91cb22a5401995a495f7159457d430f82a219041878b5d8bbe5184acf4aa9a3fa177c0d6887d8dd209cc9c983fd1c3d0c3e0d6887d02a219041878aa918f615941dd83c322a62d746ac8b4126be394a63dcaa9035a386c70994a71bd60da46fe4aa9861e234e0b881ad02a2190437485dd04e64aa49c98e590992016c8d495d2861f0c3c34e81ad208e3734537856d1b8a52a41cc8ffe861f06b40a889eb0c821ba42ee827325524e4c96a8e590992036c1878c7b15520d244694c7b8c821ba413993930bba27ac1cc831d054229de53b8b7a98df191c0a888a7186d308e4538c3a98070d244f24b5d8dae1bcc41b87c90a1a2bec20882330c192b865ae83bd078a308c0118ae097db0f041dd83c3170e008c5634be980462f4e1de8c24955b0f1457146bd87820eec7a78023171506b60a88703035a2e6c4f585770d7a1b2c2f08a7924d62dec5e946bd82a22e6c3209461155a094c35e4aad82a21904a308b9b10f21af2381c6eb13d619042ef926123fa29d4a30956d16f621bc96d84010692354a0d6c151035a093c1298b9b0d7b1af432395f4835b0e640b181510c82181c6fd83c9173626942a985e10d9a1834ab686eb13d62f4c9078037035a2ab46d68dcd0e0636820d6c1510c82181c3668a5504de0e640b18dfb13d64da40d680db00f60fa41544bd38c82015c3064aad8c8e502c5568dc2973719042ee827312a62a4c5854b7b84aa090c01b4b0b93d6190454d956d04aa00da57dc6f3106e1f243bb94c106b12bc608a8dee955717842f187d095531ba472c91a900b64be21d4c41d07512a962ee86410c0d24862ee842712412a2652286411c2e27ac30286cb0d8a434a53ac5df152503464a08a751dde3ad478780d11e550f867778f2b037e3d020b0c16107c20e0a53dc39707ba05841c14a798dd6390253bc3fd0c09296ea9482ee948b27ac320860d0c0e109c9354a07883a18124ecd0610bc2300a4d7c60d083a49e24d2c5e11a992686906849a933b0eec690455faaee34822abc5571bce157c53d45578aca155c544499787862bea4c9c4f10aa1069610481a5269d264627c8bd2931f13cc961498980ca0e224bac0c3018e16fa4acc34907aa008c4ac49718186281a4acd52f0d1e530c710492b89e61b42493d231006d24868218bca86270c4cadf491394f24ec2487c04f05e524361ef83e101b523ce0108f968fa304fc3e847d78fae23ae28b841b2a091f5e27a95048f0b1b542cf8c548dff11449334523871213a6087913a82a34bf427486eb02a227ac3208273072a1afc4a98635134a0eec63d44e989d24bf2276c3c5168113a60a886491b261f5c13986e902a219244f5864109da0e543c28a6f18f6157c31a84e90dfe3682276c7d702a20e6413986e9063a27ac3208c7b068204cc42b8526837304440dc44e989d21ba427685a90d9a148a3ebc6bf0776269231bc34907aa5314a9745238daa1ba46f98637086619e429187d72761234e1dd8a5a8fa744ecab5816522a91f4609580368f9b0e5419983f28dff326c6b344ed8b5213a41c2838907920534276431d869a38ba0a8c31d02a2399c3238e650e1a31fc35f83bb1a9d0c760a886ff063a04f47038e7d0f9a355c1ea90af283639323e6ce39077a2fb2386c6e9025e0d044f58641148a0e4443c82730f9a472a18ed2fd0dfe) (q (ReplayFast.packedGroup 6 0x49aa638c92504ae4e641af813318e1216e2b68f768d6f1adc42d4cb789a23b4c4b194270d6a2abc17e81d7221132c62b5920a96cf176497a8b67268d31c620e8b7698bf2dec54d4bdb89e62f6ca014c0b883a2f8212dd56b0686424cabc825b0bf92f7609d812924d52f3e9d68c5b150d27e62ed9328920b552412789f88a0f19f428394812b6e24143574bc785f621d25dcc3f727452e1634e8ffe970319ec7694b73a0820a7a5b3c23308220e42186c30d04ed2cd61278b338c1656742f08b3182764ef24fcc2ed05e641044fc4aaba5165114555485581b22152435d5d510d526962ee89a48fbf4a5c3ef42639182098a2fbc5610bed135e07884d6965f037c8af496f805a25ba2d9c4a90b65201e07788068fab03bc3ea4b0181ce3d2a578c51315e101a60f7806895ff00cc5ee4a078bc2281a57dc3ab18e1196e1bc865a8a231444a6e4af7875e488a497c2cf125d2bd617c911495df403433849db8dd6276a4f7ce4b13dd2bb60198f9495d30d3470a45bd899216f2561c34122752ace08592088b87132c2e14a3785fa3a1a42ac0cd10a9287627c950293ab00fc9ac496f803e535a4aec0ed295923460eb92028b67075c2d948c9abaa4f4a434c0e924e5201e25391ec8fab075c948477dabaa21a235cd5d527ad1aceaea94248c6b2f3c5f94391933e1f547d7426d8abe0e6c0cc813704da1ba41a082731c72229c43c812f15161afc1c2823311562b245c283c9268e2b2c40387cf11922cd436a86b284db066409b83910c6a2bec1368b83077a2eaa31ac391033204dc6bb4391833204bc1c8452387c6504a1c8c19907222bec136896f15762e121c8c199025e0664099891d1716179c09b855f072209b457688ab0dde25bc41b8b850f921944aee924884db09b40cc450b853e48aca4443918736157c1a18549212643a457682330dde20dc3e4839120b22cbc1e28b9e87232c0459888c9078a2f1a0ccc199156604f41c883410dd20e6c1398389021e0e141ee816b0d7e229c0cc8b33159618d462f439183322acc0cc8553072224743ef82390bba142c32892488a1704ac48e84f7084e28721c8cbc5033328dc2918879046639141c88c0b1666229c3be855f183a00bc044808f017e03340cc842f09be126c285895d11a1142e9a39059100e1ae436a87cf0a16275251bc39b0a46247463780330efa28dc37384fb1583110c55cc577116928de6058b3307361df42af89f50ae625bc7fe8651146e2ae41de8d3d0b5632c255ccbc70b562dca3bec13d0a470e6c3be8ab90dd20d04139852295732ccc605877d145a25bc5c24a2d873619442ee82532492287e02b91f292df17c411c48ab9f522bd41de8ac08efb2ccc6058ac90abe1df44b788a710f22e1411988ab20b125be5998c0b1592157c4b7823304a62e1482c86d50db62bbc1df8cb892df302c3be891d09e21b9c1cd835f068a1f4422195b30a2a3e2411c48ab8daa30744b788aa943b1b9cad9844317711df66058b3307361df42ba89f5143a0f141de8a1f15d216ac57b4a1d943a0efc5168b810b562d9a50ecab9158616ac50e477d87361ba41a08273070a0e24095877c95932b241e283bd15fd2b265c483bf1591302e35f834321d2053a599c5491c72552411c46578a920cb41cd824b0cae319c8f988598a922162597cb2f11922cca1c8c6e9068209cc1c883850712049c6054abb8ca22aea1cfc6c722b109b61cf92af242a092c19682ed062231c4136829e8143028457c4ca38042029c02b94f88c77103c363863a98cf013c0248c67053d2166196839b027e216264dc6e70d9a326c5bb485984960bb418892af04960a7c877807d10b203145424c9fab923ff2164c2c90541326e221863e8c6b21e411983410dd20e441398385071207cc03286d50792157c2a98c9b10f2090472293090c69326e4d186b3132918d672283410dd20e4413983850c6a215c221934b24365432647d33109f2271a62fc879136230761a086e9072209cc1c4816518be23825dcc39b123a2f242c14afba52e2bea5c5c39f16ee323a27bc39b0d9e13dc27a858296ab0cb4154422b84562d541de8c1c84570f041154b85970a0ef48714b0197720f145964acb97162c041de8aca97170efc1e28b8a834b030c0d24c8f938a00c42c14c8b9cfa191474246578736092c1968549255e195c1764195832a2e1ca5b44618942125c05380a108c227349eb4c7b99fe15846704b8f88a24a0a598cb2d11922cc25c3c10f03292bf663f856118b12a460d78a910b2a1b3c66e4a91835e165a52cca910b3e38aa51bca59077a28da563cafd158e0efc5c34afd878a0ef457e4b4d9c16158473547918f222e3a5a0cb41077a0eec5a64c6fa3962fca611c3c1187121ae9d0886a98271b3c1a388b4980b340c2b08ce497e70d7c09c8b7697d307dc0f9854e97a70d0c849925907652c4e02a8036954b03541638a4587b2496a43ec3c32a61157e552855f25fa1904129839b1769157e0a8887d029e1c141278a4502522a9458983c30abd21f655281510c821c140a7855f049e0f0c589832d10f9296e52d82ec90fb53c443e82f296272c4c3238b16977703d41774b9b82621b625bac0231529197632e8ba08dff56dc941859b0dfd2d8658d83c5174917462e88b7496bb107c5a7c3450fa12c2e60983bb196d2b465e98b6091d7) (ReplayFast.packedGroup 6 0x3d943e84025832a0e6c03d835f0d9a00943648879212624741a292c704160ffc6a0420b84160e6c03d835f0d9a009436490930d9e354a105c39b00f606541af86cd00921b243798879212652249158c71047101ee0ca839b004a012c147827d052e094c125911b00f647049ca8d6d018a030c06380ff07e615ccae484a10416422c1b592fd0d4a3e447789033203a409c2aa903a86d7179453588d9283e0f8caf485fd0771082e0ca807b238203fc125911b004a094c0258d6d09420a5cae48573018e031413e820b1ac64bf43528f9120664074813903b198e148a105c19500f647041cd828f272a25c4ae4857307e6009412582530482446c2f28a6b0cea4b2c2ca814f07c101ee0ca824b22360904129829704fa0a3c02580250ada35dc22084db085201ec047908b17160fd423885f30b723f14818901b1f1e40e481286ad0c22129c1b5843880f7136c03d92fd1f8e3bc4819901d198e0b845c8407b80f60e6c6bc891d04162e2a220c07b009611044c2c49d0c77023c2338b8a8883137c06684bf27e62e2a105c5e50c76110410595eb2851082e4e68984832b082c0ca839b004a28b45b58a1f0552545c3294b6b832a28b4129839b16d635c2447c5b9111d35c6ae4949a82ef3ddc0bb8efa9adb10bc01981429ac7422c98390550cdd2dae0ca8572945b082c0ca839b004a28b41af909305520a7c36491f30c4a1884027948916d528b60ca80250bca29ac516824b12d1082e1cd8195004a082c43c8a1f21263506a8b8238873b52ec3a780df1db5082e0ca820b04a60ccc1ce83e7042a07946b1439d832a082c1cd8d7b04a615cc4a08271829e29c2105c29104f2094c1cd8195131215ccae48d40832b04cc1ce8879123a52cc5bb8345073600946b682a9053e0654109820b04e20f3c3294d6d804a04cc1ce94b3068e0d141cd9093065a321c64188790471320ea8b8c5b23b92ed662d8674873b04cc1cd8025073a320c153856d1aee2ed40ca891d0426082c5c5803304e2087c82083190ce509c6b058271246611b406d4bb58736094c7648bb499070e74129839b04f215b46b683e71aee0d6c7cc8c830336053c6664d6d8ada09e41ce8253113a0d6c1f48d7719064b346b1d4190471320e1298d71176b4bf46c44677a60e19da4d1c4db2a264fca1cec24b0482094c1cd802504fe0a44ac68653073a0d6c7cc953b12d10e761f98195073a541c4c2d0b90ce918b63169306873b0e74641819492d3053c6b248bbaa9e19c2447c5f31ff51a6e33990712a9e17ac84746738ce219cc04788628caf015c379463380ae10ba316d0d70c5a101a049c9a312ee251c45d888f012626122accf451d8a0b647b44555890a148e3098d6c84b74c1c2074025804a096c2aa85590ae636dc2914555873a25a43198bb5073a00944b485550ada3682319c02512d2092c6c3869a84b7096c1cd80250c6621e4852909305520a941a2832b04ee09b432b4633804a15542b6825b04a618cc6c4425b804a25a41cd825a959342f486c496992d20e6c84980251bce2b2485286c90d9e0e6c1968d629bcf35fc32b4969804a094c4b44db78abe371a535c38f14d536863198ffc92d335fc6e345238a46429436486cd00921bca291c39b052e3ff2012c969004a57242b9855f0a4636261cd8ffc9157157c7fe452392d200946bf839b04a647cc02b929a861b031406a8214804b25a46c38025073a25a42af8d7f061a481c84981330312148c136891d171636940568d7728b64a6c34884111b150c3614b8025873a25a46c4835f240e0d14012826d05520c341524195873a504c2b68194804b0e746c481332126481c4b4855f1afe36846bb826d123a2e2c3488837107a1f243858da51b6e4b94012929b082222aa6dbc31f065a2b1c565867b0d61369620e929a9b4325a46bf8d89073a0d7c36486cf2126481c2af8d770ada525406a94e3217a4a6c3778411142e362e41b87c9115714344554d8984a625a46bf8d87873a157c1434d7f84da194a6bdc9f5068213a26bcc3410dd205fc1c44d718dd2462a6a7cdcb1b0a37046dc8d4f1ae533c61718cf09acf12ec745498986821ba41c283dd06821ba44c44d6596320f145d14523818a030c07e85229ac704cc8498c71004a0bb405680c529c5297652e83bd14790f8658c85f307c1092643783ff049210ba2f9c5f31b12549c6d84d5faba22c5a6aed40b1ab9355e07382068cb340a481086591f4d30a609f807c903f19f440f4b4989ee145c20d812b169e160a547c4f717f6145a519ca8f14652ac62f385e90fa125a66ab896894d72b0c3748a4a846b29ac517823514d125a64b48dcf1b2a36146d7867d185125a6ae48e7115622d2471b8e191d1a25a486695929abb52a46e64d57873a35dc2b68dcb1b9e36546d7867d0b423ffc7fd8e5929e52d0e33d8b42946738b473985a914652a3e7128a8f14652d1606c913c905320a435a46578cae2d125c2ce81170915566c88d810aaa36aa5fdc60316ba0d7a34dcb45078a2fea32bc3bf1ab9096e12d86530cae1a6a12dcd5704b62b226abd39904ae287a6aad4871b911a6e34d8ac89a9f190c2eb93ec9a9b53246c14d3fa4d62d7c9ae480990121bc269ec4f317b60ffc2cb4ccfa5b2215c5e54cc9a9e2267c185c30b29c5331e23f84851dd133061dd8c38997b51149458125026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9de1af82a5068a09da09fc02509e204dc199832b123a0a44329909306be2a3c5fd813f0d921b34a8b8b771bca0b742358a9d01b616dc4c9462d84a608e2314cab1169e3aea2f3c0250fbe2aec11c452384164012091c52302460e6c2aa835b04a6090432982a71d0608e22aac91d073600941af82a9053e1b3c36483450ca60c5c2f383f302662e2c94d83fd0c51048e291891d004a155402a835b04a6090498489c7024615dc10682d68aab00943ef839b0aa918a683e91050a9916ae0c185468a4704dc1cd8523068a0d6c14f85ab0bcf0c5c21c82768b57148c1a1839b06b6155615486510471148e095813f123a04dc1cd802506be43a4ae682410ca6184227bc3410aee1f4a272d10520fa153a22fc0571791110601d93a2885f373c6e381531b950b7616e803308f10f8628a8ed4860f179434c42d78852117a165c47f1ad109d69529383250109269bd95ba832b179475d41538dc2207a04fc9a50c1500961cd809f004a04bc093813d02724264a20815321de01f406280c306660fcc250849d049209c20a9c1950736027c012812f024e04f409c9099288243bc03e80bf018a030c1998c6f07e600d40e6897104e20a5c12982d702a60f5446f90e711420f820a9c39b004a027c03e80c5018609c41298297032a054a138c87921260f8a0cdc20b1e05027e04f8195888215b204fc025013e066c1cd8195083a3d9431a4195804a027c1cd813d025e1b640ca8059085e00bc019840104e2203ca4d427184ea0094097827084eb00941cd812f13ea25040e2823907d650620cac0250336065409382751eca26ba13ac39b0c59066e04f802505ae094c04f802505ae04f4856812f2b92065443c926102da0e6c45584db04e9065604f8025073606540cd8603083a3d945f9419b832a0094097839b013e015c32988df123a31bc2ca824b03360c1c2018401006600d49f98bb526720d0c16543079afe008c52e419b804a027c1cd812f0db2065432988df13ea24745a48c6f08020ffc2ca827f1d1e25040e281cb06b6165c99c93f31afe0fac24e819b099e344c67b8ce320fe34020cac025025e0e6c36c809f0c820b5c09e860310f219440ca8a7114c22b245314195813e009409e812f10f242b40b684db0db2250497283f128b60a7c8208ca7032a2e542d58b6885af04f42144275832a29c204fc09f114e027c012839b2732216431a85e104a6182a0cacd95199a097c785409f804a04bc04f8025027a35dc13a8153071e148c7fe41539aee08e40a7827109ee0c1c6e58d951b9e36bc6668d85275a13942d0815300460b5c85986a9032909d6012812f004a04f404f84cf09ee0e3c13a85238e1a4bf227bcd77029e09c46ca8dcf1b5e33346c284e50b424b5a04fc025025e0e6c329802511be2474637809f0a46125c9d6846709ed148e329839b004a237c09e8d7708bf053c183409f8ca60e6c01288df123a31bc2f384db29d2117c125809f09ef008c11c409f88ce4fcc24f809f2c15117e26d839b214a424c367845f093e103c04f906888bf53a426d803308ca4a8422f90e729a90f8697e83e0860f136c86e425f9b9635cc2688dae804b0e6c0124199868655e4552853e80f729bc52f84d114cd0096012813700f630a405f812b033200d41a285828333009409b807b1852030c19980fb017e13dc2ba851707e603143e8841f03320f8c2a489688333009409b807b185202fc27b85750a2e107c36c834111e6526a03dc1990a4601ec43c909324c208e203dc25f004a094c120830700f63eaa183c523004a097c1208677060e0a9c2aa8199026e13dc3e885eb0d36184434a88d9068618a491948d9a60619d234dc5eb00660d0447992db06fe0fcc84e95ba8cef023c1ff87d0860f094c12f8025026e19dc4fa81370a2a0c1c1384677865609e4120825f00ae06644c4802484bf148c0cc91fd04be18b643c8595a12608e212fc5230332009409b823304a209042ca862d04be023c27b95588c230a9c10f83170871097e153825f23fa184409584f70fa2218c20794790cdd18b62918595033247f42aa8ec912d117f61e28b188b2b0904291819923fa009409b827906560ccc2ca808f09ee1f442f5846d01b618b42fe81990b2a00941208251011e1f44236852323fa0ccc09b82790bd60cac06d862d00661a6a316c8df11b208e42708a448b2b0cac13c824104a2148c2aa8199004a262448e84f70fa217ac207862d0cee1654643462d8bd6103c91986750c5a0d0c6434989826e2624095869b93364c1434d499baa5e0f54310cc75070515561258b548a470664012852300ae56342aa812b10f20d7c849891d0d9e1b241a28b5d18b6194c6a9832d2466188414f45558a4600940cc813704a6155448e82410fa20ffc27b865306b64ce49194523804a148c1af86cf0882145a291c025026e094c2aa891d09ee148c28b4677a11619da4b5c46b01b5237e139898890b34a5c1ae4611932a269c4d8905d13351556329827f13110666012819906be155443c909306ba18445ae82388c230664291802511be0d7a2fec2390b2b1bb44b54199804a04dc0cc852304a64bf432983e0846b29b411a8a6e833315540128137033235922aac025026e2162291c025088304dc2ba4439861a0fca1f0c6d90d3a0dae81d820b9aba35520cac6d90be616e481c407b8836) (ReplayFast.packedGroup 6 0xd8443c8e4506821bac119828f04fa42641f98e3f07120f241ea90ef00fa0a5ca208165114e38e412080bf018e03742c192db21721e2460e91cd080e4dd42f592fd0096024c32c8fa71f0640a47de892f0439024e04995f30f42082c09591351f5a3e4c7e58ef3055e4b72049cf7f202e10f480f404ba06e3e2c815843d20450086025812f123a31bc010803300360094877909900fa0314061833307e609c41f181cd0496008c3ef81ab18c6218c45d404b8096006c012891d21d2094c83186c90d9a0d149638093031e05fc09c854c81270124379841f0c15012e025801b004a247412592af065a152436486cd068a426496383f301260a84a9182f327362d1418b80a121de4a3c221818f17d1012e012801b0b2a0a3c119909907e60f2402586e7029e372c6e08dcf110636e2025c01b0b2a012c42c802504824c241ad80cd031e27140bf84070a99033600d859500962164012824126120d6c368828f21320fcc1e4944100fa46f406280c3018e0f8c3ef92fd019a1f4422485770a9903368c293750bd6125c0a7825f085e3332049c35f003601245bb909921260094145829b0ca6326c1f9844306360f8c061942f17d1006e04988a70126009400d813d025e0d0472281230112023c37591e3017e033426f849b041a26b44d38977132a22c44bd4123812639141a0802500360e6c09e812710f204bc6378c1d146217ac091412b9b6a36f46e288831b91048e34e820d0aee04ac97e836a8127006c1cd80250246024c09e8257024e4e644929063025e0d7c5f983fd0d922ae2049c91d0125048e42c801b0736048c31a8035004a418c09e81990412083c88285770266066c12990e9053e36943648945182607141e784c72a3246b20cdc0250036048c09e8859041e15dc104910504220cac87480db0d9225142638c128333216400d839b024618d4012906303320fcc01a813d025e04cc18b94108333216400d839b024618d40129063033204bc00d839b027a0094099832b04a609da0ccc85900360e6c09186350bc2009409e812f0aee0a4487486c9182604e622f860a826700cc3738ac08257194c1a88c6e82472164049c09308d6006c1cd8139024e04bc0128c6f06a208342bb949a812704f400dc01b1c72024a059cf13060d024e059801b004a1bac1a08e4510f2024c1cd88a70482048c8f1812b1c9e1bac8f187892a4a556a095c0250dd60d044538e4523c6556c7b292a50c7613da091c0b30036229c43c8241004a0d04722809326ba04ac09195250bde106caad41239eca218a059c01b073621e41a08025183a1f7c139802b1c7e2b0c0ca826d1dd9006e09980b30126006c09192a50aaa094c1258251231a556a091c0931eca0094099801b0736048c02a835b04821a6430d862b054d048e1548625053d006e04980b30266359c00d85e70245006e00d8089011e4a5c1ae849b124a4632091d2a506560cb4ac1812304a609448c6849b29d2209a091d2a507360d7c091845f134104ce059891d0bce024c1cd802502660d7c874805504824bf4329819b17160664153821f1d060c5c06c900907e642442724199804a0e6c099835f00aa43a497e865303362e2c12092af06560ccc89b82390332268c4c2419997a606649b489cc833715dc1068ffc82670d0c01283470d921b3c55c8133171618b4091c39b0aaa3694195865304ed02ce0598093004a13c41cd891d169214d409581230336434c1ad8406833704dc1cd835f15560d143298611065609da091c4430c5102ce04981370736009448e8b490a2a04ac2f380b304a6092c12088e10ca618441958333226e048ca74907902d2448c4c986c51bc9048e24d846708ca066411c40b38736424c55582388127048c1cd80b30682009437584071c8a21e41208093270a2fc4015812b09fa043c204947e827f1a7429140b382460094722887909b60e6c4538e39048202cc049865325fa04fc09b83931c7e058c1e483d5217209e40cd855329fe455473f89a712ee13444c6419b9a9e2b1c55094c70cb904fe09188a70736024c97e86531c8a009409f8143005613da09fc4db024621e471c80b3068200949ae812b027e427418686a5033602fc064821483373914012851906ce218c1fa820b1de640a481b84411d7104fe091812b1c7221e412088a7004a1bac722839b027e09e41be83f313260f5485c91e10ce6066c11a413f82460d0401286eb07360e141f482a6812738e443c8341004a09cc35f8c1d1c7e54ec04784e9131e06540494123804a048c48e832b065a179c09f85ab0b7a094c120825108d6102416b814f0bfa53fa204c5771dee10244e245bd923a0e6c1af827708be4a6c32945ab8bce04fc9528123065a0ccc195891d004a16ac12087d1087e102406d85bd118641c433745bd8c5a16ae01284f10bce04fc091832b123a0c7c26d839b21260d7c13b845f0c82194c2de85172a2e154c6af820b0d62208c41c869104be3fe209fc5e702460cb4195839b027e09dc1298968827f04fc2f38123065a0cac48e831f0736009432082910ca6424c1af90630d920d1c1a29133157204cc64185ab0b364a6c208820b0cee2f4453e86e10df2214438586b11abd19de33b825f1b9620a46d746779b161a422d5c5ab0aa104fe2f381230656136c1cd813f04ee094c97e814f04be3fda235c3430471)) (q (ReplayFast.packedGroup 6 0x24459984110cc61964013848b18920eec6974659987219641dd8d308cc71b6c3788835209a198c34a83bb194a528c9a446959ab235246a88d610d16492a331cc390776356a24dc42f0b2e09a405982cf0db6006c2b295492a2a522415580910de220dc40986c10936182c2ea869b004e48b4331869508a6395a34dcc391d220eec9378d3509ce351a24dd549059e159420888370f921edc34d849a8d83159436d86f1106e552400d8d2507761c3461c4691859a2814ace442f8c5a02cc217863ba6762ccc20f8427277a0ae417683e90d6510be217862d016609a42cb95152912023415c80a30d22182c2f0926b1bd20cb431d4691a9120244a8a82ab2a92159436d86f1106e1f243db82cf08221a4434dc02709161a564cc8835209a20f438589b71bbe37746e885610a0d122e24584531b391a4620894890122126e74886590936374a32cc48d27b636aa217c5650db618b405982690b2e1bc441b87c90f6e54541969489011a0ae404880a3085e182c2f0926b1bd218ee1f28121120910be2088d4d085e122c246863b08a6283c721463ba7b639ba2cbc0b30c5a09a457f933b0b7a1f4c30585971a7a0724a444597816609a43168aff267616f43e9860b140a39a4a2f80a32a2207242cb45bd9cb606ac4a7860b00ae34f4215840113dd09a6059862d2a2e09a49e385df0b7a18ae2aa88328b7b09a4059862d2a2e107c2ef93bb278e04bcaa495150dda0aec4958113006d09a6a8b84110c5a02cc01486db003615942de86f1106e1f2413483bb1706203c3ef45bd8c5a02cca8b8029278e006c09794892a9228148568826879f0f3c1dd83c10f262fb45c48b8116f90f3e61c86910d2a2e0457040b3803602cc5ba862c84d322bc1a240b38c5a545c2ef80b30c562a6c13482490b7a117c06c80c701ae57145028d05264e04c40e6812727120f3a315c0b30aca1b6c00d862d0de2545c20885df278e2a6c12480d911760b0c41486c106d720dc3e483450c560f041b587d08c570f0440f4345906e1f246eb86590b2a1a6a059c5650db6006c31686f1106a4134a8b84110bbe4f1c0598a9b06ba20e409d862b0aa620a40988031068a2f1431d854f187630ac61b859b0b2a52bc644462b8db61bc4208862b0c770f041dd88230f2616545be462b8db61bc441e870b15a218ac2ca863b1902551464448399536177ca8b8a0504da03644f183ff1d810f3e1f7829e8167545c9e381ab060e015c9d0886b001a421411880b307ca0fac1f483cf039a02bc14f4833a7762482414c13b1241209e05186ed1d5a00da411c3c1209508c62ef8231153609a240fcbe3175a2f646258785180110be2178dda901f20dc3e4880f0b2a34b49f58d2a901f350c9f58d328fbf35249f58d368fa7178c93580a31cd104be4c88e5b025e287419882b705d90dae2ca836b174d1f465bc8bb68e1b317463c8c25192e139c4fc469b955a317234acb53077a306a348cc2116b1165641e870b106e1edc2ca4677a88e305c37792ed1885197641b87c9292d196662093eb188918eea4c8c328c5b006c3168833187518b6310948924560cb4aa4951520820a7c1d082ab00361594316863b0cb20f0cae34659855618ec1678d0907862c3c32c8b27004e2c9232cc6f5107e1fec41e870b106e1edc26892571da6258ca1390f7155e0bf45a181d701da226c87a463b9872009c61b462d8c425224aa495150122006c2b285df2a2e0af4208923d018e18b468495bb0de2114441b87b707860eec2458af28c5b104461595bb1456114441b87b7091518ae6288c091836578c624462990fa5502312c61b15a9188600d8abc8c370f144ef4487890e2b4c58742698bbe41041e78269117518461e18b6484a3050401882c5217209422fecb1f163a40fc59045e788d24ebcab095bb0996035c87545bd8492117c06c822d117516ae23493af2b76032c25f91908b2b121c76984510b29087e2b0821e8b2b19e4940458385ba44fc06282cc876b58241da45719b9a35d4a138db08acb1904930855e8aab0aec5774549a4d65532291d0492986152a27ec5e51f8513de23180da89d3136c7f944e5996a32bc6558b811965126e9f58dd888d7014c734445f84da0364124444184d609bc136443d806e4c24087854a88734e940278f4c885f4fac6ea44098baa49b21f1c62107690e6e2b88c9e81a316e406843938ce60234431956f006d0e262eb861686fb132cadd436ba7d62ea21b3cdc71ae6114c6d1435da54a471433743519612449c58843478aa6482c36c434598d222248dd91ff2806218c06b8248809717b4025431baa1e127a025c863009602343394317918254442c94307835613fc23885968483534473940cb818a031c352404b8d3a218c33480cb04810096025802485bb4e7417642d7a4562dca138c2711ce90abe16e840e854303f417942779d02400a138cc8b0c8e192473b426d858a22ea12bc1791e79094e0f08f2084a30cac21c41398b7204e2125d3ff0f1109062f58673211e1a9211ac27f1ff9087e2b28aa2843b072c24f419ba82a153a0cccbf50b2504e60108ffa8267387455a412f88de48a2095c99112d637d2093c3f10399048e07389d4819b3a9c79e81731e01024e5f783c51679012e52c8e570b3a38d2012ca591cd9008654f900b1cc6167471d401b8736006c01285190042) (q (ReplayFast.packedGroup 6 0xedc85d84c51fad143615e926328ca582c45d4445900230e49ab85d91026111461d44e5a72e121c6218c56890f32142fb8c5c888b19f462343bf95aa0efc60d442f85561bfa213cb371676310c59c441388261ada128cc9109f2094218ec6c5063a49aa1f1c0e517790f3e33c885e86ff013c2c14347a78e545c53a82ac84db0eec692425186f21542107c3991ff906460c181911bf502ce37583e2813f094404f8347016609b41068d77041e0e5c14183e915050d1e1bf809e855b109c20f8d3e813f027c2178251016609b60988e09178a0d1c213841f025234fa0c2c39703090926279826c815f36c42ad8d96813f094412480b3015e0bb404f820d090e21fa04fc2510166006c10685531aee33ac0b1809e815f094412480b30c423a4410694ff00462e0c107839710fe0ab405790f911990946128832d04a2092405983cf0dd219441398f89088a19821e7c4e504920f3a222c6e90ca209cc954832b2726111435144e586fe09421a2c34907aa1a3c85b83e284a302cc1288345093719448e844518d3200dc36784430aa1094612480b304a210bc22882ed0c760bcc1888395053e04c4877445184920f3c217c24901661144179922b05da126c188842e89370bcc1ea839509174b941f9445f89e248c45ff8a790281094612480b304a2117c17682f3072a121c43f83f321de071c14f952f0621121e1ed83d50d21117e1248251079f006c2b280230dea20f438583cf0d79094612480b304a215b422882cf05da0bcc9158395053e1a7418883d52a5e0fcc07a81e5042a05c41058fc920223adc7b382fb10d1114e1ea8c5288a3094412480b300360d1454a834907aa1a3c85b83e3030b061414f4345872a02ca128c249016609441a282ed05e60c44915842f872a0a7a1a2c0b30492006c54a825186920f54a97953505e60e5494483f301ea4342124d517068a02cc2ef841f278e109c5af935d04a22f14098824906ff006c1968abc84932a6c05985df068a545c20f8427278e2d7c128935d178a04c405985df068a545c20f8427278e2d7c128935d178a24041bf801b0492031c91e9489157906161cb83f3030a53b21bfd35d09e610bc136d4850331094646282510166177c1a29517083e4f1c2138b5f26ba49842b2824906fe036406380d7065a0a1445d932708a209b4682812684db2d84565826d0d062b1a228c3d505861df4a76437f81660e5412885df068a545c9e3837f0c56177ca8b824901b222ec0638451088204c4ad74451a78e0b0c414437f8166177c1a29517083e4f1c2138b5f26ba15941288249018e104400d923d29121b8c377883f0ff60dfc22892810cf209b42f9857086ff1b8c37788370fc21edc46984870c3617f2136c5f3209d094605985df068a545c20f93c7084e2d7c9ae9261003613cc217890b072a09441bf81a5088209b40cc83e9035204c45ef437f8bbe4f1ca8a82bb106509b600d80b324c24f1ca8b85df068a109c20f8b5f085e13cc4858251037a0e549ae8441053e02bc09885751ca109461ca892b09e64d741bf8c8d065a0a1445d826d14f609421bfc39508a6522491595ef053e0dfc1f94453872a110414f826d018624049c4426d833248940d9838300620f6c136439383ea500a1b5cc3f077634a21a2c5df2a2e02cc54d839506ba0d142a9820d1aee058c9268beb09f23d7c2c4941725010d16a8b90ad140a02cc1ca8a9b0822177c930856508a60e4c12480d7068a0c7c196828508be0d241ea8bdf2316295436986ef00ae20dc41e883518b61f24385904d2502143433c89130d62386a1a2c5df0166114c54d95170726092406b835d0822006c2b2836b29124fc4051929d08564a042008679228a29fc9a586e30dde0d1424583c910fe539a245d0ed0776203c6b0436baa2e02cc22983930822006c2b2836b0de90e4e9e39517215a281454d85df09165224051929d07260df4450448ba6be20e2229d517003633aa107c553041a35dc107839713cd10be1ea868f05862322134c20911e108c61968131120902ce316801b0aca02cc1348231085e18ec6088b0b180e0eec6558caf19724f14621442f816610bc118c62d04d2159400d80b32a2e08c42088ccb08a60eec6544453a88e1bc46048595181d08c6a8b8427083e4f1c9d08231105109a60598bd1003602cc134856508a6304458586f50916126c41e83bb08221c2c7c484e489371bd441b87c909160eec2868cac8917302433b8c0e88a702cc5e880b304d218b424585bd09360e8c0de85650dea20dc41e8835107e1f24409870b209a1fec2cb85d121c256dca40867d063e0bec0f192650d5e0bb41e880f109520aac3c692830e6224b422989308ba3340c6728cd9128624fc67c9345196d165e49a8cdf126e33546878cf319fa454c65b449b99c2342c66b8cff1a22212467a448b84d202cc217c62d0036008c5a04269816618b400d85652a2e1044134842f0052122c5e886f5068a0eec407448b99c231ec9f28cf4885f006c0599517082209a42e88565085e45445e8836a84d318b405982692a2e10449e3801b0aca2d0409790bd0de2122c217849b0b2a336c4368ce6893733444368cd289173384688886d19d110be6028d0319b2165437a4269aa2e0c1c76040b38c5a006c2b286db016609a42cb842f09361bc441b87b72a925454a4488610556) (ReplayFast.packedGroup 6 0x13446b54387aa2a0e1c16644ff849e027caa4832d2a2a516c388883904d2028c135826f26be54440cc82cd0352177c4358036889f113c8e98701092d126e23284fe872713cc2ba86d90aae4a9c918809f09b6107c1218603277a40cc1c9807a84b7177c2108cbd2b3a0954821825b2a090cae37486510bba4aa41398df30992126c1958b510d461c9c33091fc893709cc2ee86e90ca22f0c6f98a770935155e08d914d0aae4a7a43bc5df275d21d61fe8b7a90e3181430380590f1121b620e842516bd13fe27f8be1193a164237fc6e90dfd21ae238837d0ba12086a069532886310c4ab288708fff13c4ac290b486370c6c26d472787ba059c1c1450d8a5a477a1efc34924be4a1c1ef87ff0a1a0cbc39347ff8bd6069c4318cef01463d32182c64325761a0c441905d0ffe2004182904d104252bc35786b10b4a21d21a2d5390dd60d1242fc20d0aee459a42cc34d1c7911e69b9847890932f9451e81fd15991e4e1a58792907316e401084db04be1b642ba9030905331d40cc439389e60e4c2ba9363246225c47b0807d1281119e2f2844308ce106c207477d8d961b3c275439398ea0e4c3be482782362cc2411cec30dd2188413988230a2e1dc4606803707fa507a3b8c34d021e1dc2411c01d24621b3c606481f95ca309c1e18b02901f203c5b183bd184d203e1e08b8c8fbf136c214856d0fbd201689c93b28fbf12646bb825f20311f4e26d825f25fa194c81a42dda64a0b723e8c125026a54146778b5f1bed1e4e11f8df68f1b49fc9d7955d0d0e25c40f8942a8efb13cc0cc477184e654ea398c05504b91c36a618ed111391bfea9d810f18191bf61a593208ddf0d2466746eda94630e2360d33501811af6375830f288613ec01b46b7943a04ac6f6438598a60c441c246b3abbe3a2234dc2730dd20fccae98a4728ed1976850832084b7106c9f9846704b518ae1ea94208c4b023472e462180620d2c1358c0c8bfb55f427a841b08ce125a2aac5ed0aa90df61be866e8bef119c01b4583a2ba476a283c5830d96141a2e8cc990cb1087e10f8c948b53118c25f84968b473ebc9d684b9235d165e25d91ae84a7165c1298ef48b2f07640ee8efe8ae315c4ade45958d9a341c2f685eb1bd2015c2f685eb0d9a0ecca38866d093d160e23487e28a1716fc8a293908a0f11a49d7929903562a444b944f59bd20b0c35944e58f2a4672168cc3915c617649a3867d05a10f3e92583cf267d102e234956112f21b2c205448d857a497cafe92d31399121e2798445a75e49fc33c8a8c887317c40a7437f86fe39a21dfc5a926790e8613984fc86a317945e54091813e02448c9801b186902460488151013e053a048c0912956024400d8c3e81230efc310832d013e02441d0814f04e6142a048c091088a159c1a883c314410efe31083bf0742027c3298486877f0244222856706a20efc1e18a22877f188404884450ace0d441e185951452289421c83bf144d11161a8842787862c3a1a8c01b013e0d440a786bf279d0d4600d8c2b01220d442138567013e006c36a8553088a51f4829814e888b293452484d10d0642c42cd859f26c6290a213c01b18650efe33e85d922a24d8441b883d10261c2c623409189ca02441df83c3078217445878b4b165622944548acf087217f45a343bf803630fc048d351107a20d4385904d01220eec1e183c1161e0efc2138b2911262244579850708722c9a213c3c307820efc1dd8445162e4d4441f87fb106a413441e870b106e1edc36a8c4324ae168c4b191111da6226c2134445865a4d4441f87fb106a413441e870b106e1edc36a869b27e2495c2d1896322223b4c4428427ab960bf487f43bfa6a220fc3fd8835209a20f438586d50036234c43b887b157e168c65b896322223b4c0ff95cb2b1502469a88835209a20f4385801b0122189447c88fb189a0efc1678507087230e2048d351107e1fec41a904d107a1c2c41b87b70daa006c31082cf065a111432a869b27e2522456e862b0122258ca13911109a2168c344924f091a03b42cf832107f211743d6877086a3006c04f862907420d442138641158a121e1969522884f0d4431481710036027c2138afd0b2e2d32213c3510036027c24383c3158a160c5918b3f065a4fc49a892ed084d121e1a8801b013e31fc6498c5926a2539432e435189ca121c35e8351090f121c272c55f0c921a6a243c01b0bee22bc36a801b090e4d4435b8837107a20d427a880110261c2c82682cf065a4fc461c84e524a623e428345f7991231842fb8c508d7b0f0c4024629803605121a8c09f07862c241a8949c89eb13d431446b7a89a419c1df469b8036234c19693f10df913d64588624825700bc095430f80660c3a016c01f0059046e27a811a8d3324ac7ec46958d9e415a348c05518cd144609485108d032e6c6bb46778036472210dc04f0435198e077907485630234158465991822282205c92911b500b6016840a8c5b07447e046118c220f0457346118c222b3a315c83d2bca0efa243c487189917f626886f5283a20f441f870b0ff632dc769942712c61a0433f81d72b8117461e183bb160916f69f88f4d1cb602240518571139a57f43668863034e4a1a2cbd151107e1fec41e870b07862cdc44b889916462cec5968561196d104e40084128b2b0f0ca2745838776265a2b8c2bd12f2)))) (q (q (ReplayFast.packedGroup 6 0x1a5c1f9839b29da4a3411a82130c6211bc768439b8d1e19b41a482c12a5e530c648858f08de0e6c10986308d2f0e541a48d072a5e0f5413c816181660e0c0b094c308de2d42332c309096e45f437b869681670f541a480b30c5502960528af1093d19162af87808c2b2084ab8455d8782006c60342d7aa925454a2d832d049e08c416b43df8d8622ba136c26d1b9605440a7855f0e022c5c00d8c3b07822e842ae864484db37343808b171b96006c13683df029d09b600d8c3b077634943808b170c2a006c61d826d077634943808b17049e008a30ac0292b3d09b600d8c3b04da372c04f8701162e11f48a88835209a20f4406883710261f2436a8dad0ef217542ee85df1b7e082c6e280230c2a492c1b4899f223e0aac33247799b96027c6d6928b0c16360c20894968e030f0c00d8c3a86cb1b841b2877f219d19160148d248abb006c4d543df9b9a30ec36a83c102a21bc45d08837106a204c826855d1b7e0f7c6e283bb180634921efc9a707760f7c692455d98760eec35f8d2487434bec6e04237803215742ba903a803308dc3f980191b1a36541e08b9505a70cb4127870080331fdc1698d91003210e46ca40198032365c3bc8d8f069236543228c4f0de10b4e6ca843907824d4c5ca4237803630ba00cc3a11b2e364c6c682d3059e08dc33c898112fa365436a86492b321e044de86f105f6078c41e870b00311fde1dd8d18835b1ba40d68349241d0e86aa482d3972a006c1694237803630bcaeb95491b2a08dc0a786e9074108de00d8c2f1b2a08dc3fb8d8d2a92575a3fbcd910bb220146cb42379b2a157c6c8801b185e08cc54d8d8d046e365c5ca9151107a1fdc6c948058abe518a3d1c6f716d90a0604784712a09087e36286cd050237ea099c21f02651e360b58ca102d11df6368908d023a21ba3b9c0ef040d1d8e0b991028e230be49e846fd81da1bbe16f83208db3043c8c290d28d7b481c6f746b7839a04445e0469b8a6e05b2235c05908d51976a0786ee881f106c20784432b0d0d4609d83508c7717cc80046218a76211a2fdc02318d50976110801b04b9179e40294ae8b33179c2d54557aa92177caae93af08d2179c15b832b150d13fe2a0853b211913f62429077237d0f3e41b88350fc241341e744fb8c3e4c1a071c0e328a913ae252847f106113a62638bf121362f5a25fc3ad25bd113e39b879f0a4212cca3493e2888300fc038910301ce3cc21cdc1e710510e4e5ff814116be17ea195c4bf0d490b2663582c8827304e40a88395046a266c06885750db23ff419590ef05360a5ca2d8e51037a2ada195c39501a208d409c81510656266c1c9809f049e2a521c9c47d0db20e542ba8ea302a23ff432885f107260a7c7d986031fb600fc2278fe107ee4e9c91a439387d213aa195c6d90aea0e4c4474139872a034411a82ff0aea1b641ca832b027109f6328813989d204e45c285df0f1908d60688235051609f49308283072a43bca2d8345216e0e6c2b995c91ffa2efc0a88b8d16c50e6e1ca926128b60d1427f880e846b03441ca82350ae657240a28ea3037a13ec220815107360a1413f82691f663d54032803d1dfa447479c83eb03963f3c76e8c7721f511061ca827302722e149af85df088108d6068839509fa054411a44ff813e108430642358aea1b642ab823489fb03441ca85750db2155c274c25f09d113eea6f84fe846b08d404f44eb828a0e0c63a8f99021e50da245cea51e763de48018fe301ce522a1eeca4f14790bfe363877c85b3024440f42778d3a16e4010827684cf132c8cf42659ee212cc7bc40d1872a15d436c80d1037a099c1ee83d52936183c37482730c42099416c90ef00ca54ec1a68bc1027601f44118333052e394216cc3951e72122c7bb8ea305b2039c1968c8716a23e8425182fe8917074c0e88efd18ea3c7a16cc36100ca206a132c3951eee0f541ed836107ce3ecc17c82650ec21dcc16c90ef272a394216ccf771f660be4751829f01d20c841679303287233ea133c3950915034636c8575072a0d8406890ef1dba13ac1ed83dd07aa4acc79c80e109f6183c37482730c423ddc13382cf065a3ecc17c865c84cf0e541b082c51f42099c3b0877322263ecc147829b1eaa3ff416c8151109113ee2ba86d9293513ae1ca86d90aea122e245949a81a31b642ba839501a2526a189c1510f0103461ca86e904e61afc310848b07b603447d08313059a13ac27e86cf2b2219ac2e18599111d034624583dd072a09cc7bb86bf06c246243b0877309f61dc4032814b028257b402780d089f71e8c10a80f51f66444c76e448b872a09cc7bb86e90c421afc30783611f9e574c34d91f718ea0cb464387631e3e46dc7d043bf8776347a1d4c5db077d0e1e27d8de50aa2130c2df437b8bc6091c30543479776296a135d5490dd65454a2d838704d6058c37e91a1266e414c16685df14ea57e41ae80530856316c27d837d0aa109ae1c3832d049e5454a2d95490e2209ac13783a904d2396c05186b7068e15dc18786bd24d60dec3c44347868e18ec16643a9849e1c44135814528b65454196824f068e114c2454387a8b6545405383870dfa468499b83a905990e1ea2d80a7049e0cb4a78871104d609bc1c391f28753177c1d495f8870f516c053824f065a53c43758347070e0502393c6eb10b11c06a78809e8cc3) (ReplayFast.packedGroup 6 0xbf407f8e9901f23b1401d808102063cbc7bb817904d6475c77d827109623dcc24784da84e3074c06e916884d703fc74c81031e5e3ddc0bc8519020a3dac17e805d01f23b1404080dd01863de42e384b703ae442caa181bd037e15e42918f1484b746ecaa842578bb202a495184cf086106a60d485010d0d094e2838022849706ac1a4802907722bfc4a782b90a92096402b860a8157547c05585df2aba0b0c212865884832d7c1c54235849e39a2113c2ab171d06de1e18b1882c316848b5953c82bf16344a4415587f2120c973957f012d04e60c781338a2a37ba096c01f22f5033e7d1811e819b47d4044811e81671a3422c40b18042008a052cd770ada526a049c01b278e024c05281388127024c9e38395003609aa052c0932bf2177caa4835d28b6014ca30824f0f264f1c1ca80a528be00dc1be8401083a107c53f809f1aee09f2052c093065a24040b895f90bbe55241ae9515056e516c12793c7072a00841b0810902be029423e94df0aae096c050850b092606dc6bb856d01b63fac1298fe11e3e3bf47fd84a30afa0fec22b81550e7a1ec2052c033012657e49e387d12159024e00d8021152900968f5843b1fbe184c7b740218692341c35f801b0d1e0b0c1ea8093004200943208161027204b46f48a0725f9009604980212a5e069c0de8025072a0d2468386bf00361a3c16082c307aa029443f83f30272071c375849d093e0cac96d92810ca602c2052c093004254bc0d180250692341c00d868f05860f545a880b319da1bac2ca824b014a1b42059c021012600941ca83491a0e1afc00d868f05820b0c1ea8139025a16546f4866f065616a42fe841d0ca60a1a010d52f0126069c9af83491a0e00941ca86bf0036065c34782c326a60f5406783f3063e033401080b30dc61bc441b883d0fc21c2c09982852aaa19bc33c86b1146626f412041338b723f4c8008a3305d64bbc1e087a281674d4c1a48d070d1e0b0c16086bf072a0094049935f2a5e069c0d183d5019e1f341f983a301b6033401081bd0caa33b494680b323560a1413c8ea71fa63cf47ac803d03aa01bc12b86f51ffa20f45b885370a661c2c8608133099e1332010c34907aa1a3ca978d0705860b0435f8395004a024c9af81a7019e0fcc06682270bbe4a041be832b04be3fdc7fa8285004233b4059422786921a3ca978d0705861afc1ca802501264d7c0d380cf019a089c01085b90fa5089e1ea839507e6009400d83491a0e4d4c28c8ced251a02cc8d5828504f23a9c7f78f3d1eb2039c1ee82571ffa2dc429b88631fca015c4ea8fdc819b136c32080cd23fa4bf2066c15100ae218c1be824b0199058638192fc82670d8418f82850d6a40047e986652009033e04981c52a5d02c67e990051dc23edc69d8f5881270d2401283950d7e006c34782c105864d4ca9783d501620fcc04981330122033c9408730819f02440a8839507e6536c0f2801b0cf20cac06586a528560854251817119da1b8c3788835209a033c0b08fcd1f623b6c7fb81e305f60a5c8798ea082c3089c0b08610844f3b5c4e986031fde120477041618c362c842d08b1c819f3fd47f68edf0df212045d883c516550336010825f1fe9024e01283950692341c35f868f05824d4c066866f0126465c24e80f52321033619580cb232102c600d93530c2a02c41998025072a0d2468386bf0d1e0b049a98151019a3374960919916a2131c8c88b5b012209e414782911ef63a9c8028fe5019e3b82066c151072a54bc1ea900105220a140488383019a530a058c025072a54bc1ea859b016209e41c18a810b22530a066c025072a1afc066413380364d4c30a40cd81261662058c59b066600941ca86bf0d1e0b049a980930cde0cac8c880911ac9024e36586c50b2218da012c3950d7e1a3c9a9952f07aa0e8c33684e1276a163c01280b107e204cc0668285012649847ad8f591ea61bdc13840cd816200941ca83491a0e54bc1ea81608127006c1b08285050649840498151012240147e98f3d1d4e16ac0f1917d01ce530c3c780cd22523c02049c9c9044e3cfc7549005007a039c039871b0fda024c22a864e8127024c32187ca844f12dc37b8f371fa63a7c0eb803d01ce01cc38d87ed044e1d3c5008a110c862662113c6890d261932099c3611fa2400c7ab8f3b03aa0c241e8878b0e2e1d849e88f7905063a9401e857a816300942c7952f0692341c9da839500361a3c160935307aa0fcc3fa839b29da4a3411a82130c62118c23780b1012200847ab8ff51f6a3b7c16f8bae804b163ca9783491a0e4ed434784e10cda0e5400d82c126a60f541d1865526be009443f83f30272089c3fa81c726ba2dc4245813311ce31cc31d86f71eae3ed416f8ede8c773d6c7dc82df1dc5122e1b08fff0f663fec3328fce804b54bc0d1935f0692341c9da868f09c20e5435f801b26a60f5418f83f116a2130431d8641050a0a6c059862b19da1b4c2458a3300420bac01292ef07821a0c5b6463baa5e1a3c1a48d070cda4d7c2c786bf07aa49849da8395003618ec09c935d0d2e2dc4113463b872a33b497e863a8b1f1a3c16193532a5e163c0d3886f0d860a4402a91fd04b91b0e34782c32a5e163c9af866d072a0d2468386bf00360f5443f8139044e4d741258b7104aa1a5e106949a8b1f54bc1a48d07072a006c34782c107aa)) (q (ReplayFast.packedGroup 6 0x5c4aa88f770a6e0192034c0f91eea0bec17e82f71eda3df47b483d11d8a12047cf8f45044201a47b7805907b901a69fc8c6d0af215f40de80691e290f7606380bf07fa00dc224909b0c4e292a1e8cf6901f23dd407980f51d325364a4681712aa23d1417395888773552c7b7433381f23dd406e84d3090211fc7628f6f01ee3dac17e8332873703e47ba8f790952002c76280f301ee03d47b582c11d32017479780f91eea12a406e87bb000646040b881792aa23c547bb853718e9000e02e87bf0f761c5c468800300e10b0607c8f7509ae1e9c7be82c11ef5002e07c8f751ef212a406e80c70102002c77d805f03c21eac39a87bb0fe2134c23e848509023dbc7b9906f071715e42d78519247d002e07c8f751ef212a406e80c7018a02fc0058f2f01f6468c74c8f6b007601cc8e3871d090a1f147b784d706671e9c7be94fb1ef5040e74c803b01f23dd425493228017020407c8f751ef212a406281030a320ccc3ca88d100ba00040058e9901fa3dac8458f7309020f8c22c82cf05be0b5432a8f4524b23da2199c0f91eea03743dd84d309020cae8458f7282073de40eb808101f23dd425480dd130e1eacaa187bb0af2134c23e848102050b0e0828f72820741bc7b940ff81fa3dac03180f91eea129c07d8f2f01e63b1404082c30e3e25747b687950ece013419580ff1ef2040c7b993ab0af2505a081c0fd1ed603ec79780f31d8a02044ae8f6d07fe0df47b48333020503fe07d8f2f03ae03fa1bec66b15f64ba499c937e866701043b3808101f23dd406382f725a2212c46886551e2a3de42c6847a865703e47ba80c708fa12047b982eb87fe257c23a842d1ed2195430192d11e890b0e0268225050f11f42408f7305070ffc28a842a844b3e7c081c2971e8903fe07c8f75094e018c07f8f73031e01340798ec5010203ec79780fd1ed6037414b8f4500820b7c081871f0132469c23e81bd07c1040e1ff80f901ba25743d58f6d05ee3da44af866b24722bec30e86190ca21a648f140ff81e63b1407e8f6b01f23dd4253806301ba031c24083fb052e3d140208f9f05be1c7c84b879505ee11647b48655289503e607c80ff1d8a3a64141810323f104160de81bf1e2a044498f4103820a3dac07c8ec501fe3a641128f7d05061c543908103050e11f426d428792ca3e7c16782d51e8a57a47b441039ee6040c1618f7082070a1c7bb87130f3e08947be80ff1d32017407c8ec50102040c79781051ed612b429290bf12ba146c3078f6d23c23de2161c2251efa03fc08282a70583187c0654287844a3df407f81031e5e0414160828705d63dcc1618f790a5e13ec15342eb820a040c79780ff044a3df41608287080a4fd415342c382063cbc1128f7d058203740828f6b01f23b1407f8e9905061c643ab871300ba030c98b82fb05ee3db47b48201037a06fc78a8111261d0b060eb81d503a63de47b68efb0a66527a143cf710e321d5c3898737050608947be80ff1d3201740818f2f01f23b140828f6b01ba030c14384ad04ca3dcc16085190a663bec8ad93b51e290b067b192051e290a1e389879f0e2e02044ae80e31eda3da41438519293e3de42278efb03060192143c43723d614941fa8f6f1ee6123c4af428381fe3a6402e80f91d8a00ec04081031e5e04147b580c3017e05c40bc955104b63ddc032810f0a3214dc2998f7104ca3de40eb952b0e261c5c3cf895d01c647ac21b8f6d1ed23dbc1fa850d045e015c01b422581fe3a6407c8ec50076040c06e82831eee0b047bc822500e209ae0b895510a662672112c2251ee212d41608f79020a3dac17e80ff1d32017407c8ec50102040c79780dd0e2609ac3d581d11e2908961418f7705823de41128f6f020a3dac17e80ff1d32017407c8ec50076040c797852f050e422c7b984b10906212c78a826b23f10b061418f77044a04147b5867901fe3a6402e80f91d8a040c79780c3096e075c98a912d0e2e0092143c0ff0206031c061817123ce5542012ce9923f205c4aa880650a3214dc0128f70850704147b582fd01fe3a6402e80f91d8a00ec04081031e5e03748b7871305063de425b81d70f550a0e06e80ff01f23b140818f2f1d3200ec8b787190eae05e4135827d9e2a06fc0e8820084d71c543908713044a3dbc0828f6b05fa03fc74c805d01f23b1401d808102063cbc06e826b12ba1eac7b681d31df6045c13884831ee6163427781bb037a2cbc1d78f6884e3026404b82d5037a4c447b4426b89623dcc2c68974844b04147b582fd01fe3a6402e80f91d8a00ec04081031e5e03741358f71096a09c47bb916f0e261c6c3cf895d0f561dd47b681d703a2074c7bc8f151df608943778f44844b045c05f82250a32151429e843707ea434a112c117018602fc8f4865b07024b6c8c28225211a2dfc2c5850284e309ac7b884b5020a3dac17e80ff1d3203e4762803b0102040c06e80c304e209f48b4817100ca554213ec1031e5e075c4b88f7884e3040c797827103ae074c7bc85331df509c61358f71096a04147b582fd01fe3a6402e80f91d8a00ec04081031e5e037406180bf0f561dbc8b481712aa2096c37e852d0a7205947a28515211a4b6c1ad8dee84d704147b582fd01fe3a6407c8ec5007602040818f2f01ba4fec13591d90a6e3de4aa884b703ae45a2135d3fb018e0ff484d81051ed6) (q (ReplayFast.packedGroup 6 0x9c419295631ed90a0e28c853316023bea138c79f0006045c07980f504d608847b780f71ed63a6407c8f751ee21aac3568f7d1ef63bac7b691e10c1e4ce48c1850f253a3dca110c0f51e5e03dc7b580f31d3203e47ba8f71094e018c06e80c7018a00fc110917300e2183c389871d0e2e1e543e282710d563df48f086a11eda19540ea94a5296a3da43358f7284e303e47ba879f2be6146407a8f2f01ee3dac253806301ba275c7b98f631e2a020c0e8895d1ea251547b68f7d06fa3da2110c0f301ee0a9a08bc0030a5e038e4b8800281671ab4136400381f23dd406380c3018a3de425480030b9217147978f7701f6490c0808e991d8a3dac0348f710166032c07184fb089a0e7c84a40e38a6a14acb0140cb81f23dd406e8f7b23b61ab497140b3800601a47b880c3018a031c07c8f751ef2172479792431d8a17147bb847d090212147b98f6f2a3248fca4192a480d3030c06280c701f23dd47bc85c91e5e490c76280fb1d3200ec0808f6b00d23dcc06584d101663df417e83231eea12147b78f6b059e0b7c16a8f451ed201641cd40cb80d23dcc06180c5018e03e47ba85c91e5e490c762808101f63a6402e81011ed612a406582cf05be0b547a28f692bd249647be865505fa1aac51b88430b4a1fbc3e140cb8186031406380f91eea172479792431d8a03ec74c809b8b06205a034c0f91eea172479781011ed6030c06280c724863b1407d8e9909520fec240806911ae1c8c38f912d0f2a14942ce845680d303e47ba8481018a0b3c16f82d51e8a3da492c865508b20f743d740039ef201a47b880031d8a026c79780fb001e040c7b9400f81f63a6401d800f01f23dd425491c7016704047b580fb1d32020403180f91eea12a406e80c7018602fc23e848503864d947b78f6907fe4dec17b84750caa02cc3b591350eda1c5c8b1873323f20ccc0ee8efb02e2016478a81170f1902ce16a82f700c60acc96882171e8a21bc1ee80e303ba078478a81171df5026e007808100c603e47ba84a901ba031c0eb809b0cc6234489791630f76009489a84d31d3211f4240848501fa3dcc7b78f6b009a1ab41758f7a8137003c07c8f75095202cc74c80fd1ed60bec17b8f6d1ed2032c3df87bd225a1eb4390809b1ee60fec240852525ce115c2908f150af23bec1d781ba813703e47ba80dd018a19ac0e18f9f1e8a088492c94f5059e0ebc1e8809a838711f4242895f07fe3dba065c0f91eea037426987a708fa12047bd838b1ee502ce00780f91eea12a406e803b004a1c8c3df84d308fa12042428f731ede0ffc4af8f6905b6070c04a4025807601b40fc80f91eea030c05f912d0e2e47e48b781712aa2096c7bb810f00ca1464375852d2be6563c7b783f50a2a434c35e400f80c603e47ba84a901ba3df40078f6b020203f47978e99004a3dcc1fd848109a6569c3df87bd01961eb405940259efa003c7b580fd1d320404797806301f23dd4061802504e21d943df87bb0e2e032c3f491f90d2616cc0b895510a320192138c00f1ed6040479781d701fa3a6407c8f750952037406386850d1213f47b780cb0f7e1fac26985b108fa15e49bd40cb818644b438b93b7299a47e428c8efb02e20192012ce9900763cbc0eb808101f23dd425480dd0186234489787130f7644b48b784d31eee11f401280570505003e040806301f23dd425480dd018e030c17e86ab09ae198c3df87bd0f763cbc38b87210f564bfc8c080fb066607847b68f151d32040c77d803b23f23dcc08b827102e211f4242816918ea3dbc1c09293211a21ba001c0691ee2018c7bc80f91eea03dc07a8f6b1e5e000c7b98087001e3df417e86ab0cc5003e7b980f31d3203e47ba8f790196003c7b740cb895200fc3ae400f9ee603d479781d701ee3dac0798e9901f23dd40078f6905ee032c41d400f80a63dcc07b80f31d3203e47ba800f06660b9c1cdd1c304b90cce74c948d1e89003e07c8f750e261e7c0659182800703d479781d701ee3dac03180f91eea12a406e80030e261c7438b879f0f8a515419984d309ae3da41fa847d12be3df2001c0f51e5e075c07b8f6b00c603e47ba84a901ba000c26987a709ae11f47bd8f7d07163da417b9455001e44b4199438b92be48e430e9372801f03dc7b5806301ba031c00783f722c63dbc89a805305d50cce07c8f7501ee3dac26b8f7d01e63a6440c80cb8c1e032a001c0f51e5e03cc74c806301f23dd425480dd0f7e1eec896833311a2000c8c0800f02e2554478a84370a3231d2199c0f71ed603cc74c80f91eea031c17e82f71efa3da4335833308ea00d41fa94f51032183c353433381e63a6407c838b1ee901a607c8f751ef212a41cd80691ee610141998ec501e603dc74c8f6b05fa0bdc1608f7d1ed21efc4af87170717124c1dc43339ef203e47ba84a907161c8c39487170f8a0b047b5810101fa0ccc74c438b9ef20e6c0348f73080a02fc1c58e9901fa3dac17e82f71efa3da44af866b08fa429c7cf8f45146a0884589438b81f23dd425483e11ed604041c543e185821efc1eec71723b50e2e0348f73016e03e47ba84a901ba031c19987130e3a1fa43e284d308fa1214837838b1edd0f460df8f1486673cbc01d806d01860f42034c0f91eea12a406183330f7e1ef438b87ad0e4201a47b580f7020203f47628f2f1d3200ec1e8d1f922de) (ReplayFast.packedGroup 6 0x4f0203bc519000603e47ba8077033a3ddc29785331ee23bec0e080ff1d3201948288f2f0e7a04e207fc1c11ee2000c36480dd018e031407e80fb1ed63cbc0e9872f05fa3df407f91b88383000c0718171000609ac08980570a2a08440a1419d80ee000c2a9804d1d3206740bc81771e5e0de4882404d8aa6000c36486cf017e01340e0854d07fa4e845af88248383000c36486cf06f204642a1817f1169067603b8519000603e47ba8e9901963cbc2e5819d1df60de408c85431ee2015c82887570f3215a428281c103a23c541d688248383391c0de801b029106760658f2f000a057e39e80538e3245c2002c0cb1e5e074c28c80f91eea037440e800500a5032e28c8003018e030c06292431d8a47e4389873701963bec09cd15b1e2a0844ac840cb80060de408c821323fd01de28c80030d9a1b2436780f91eea031c06280bf1eda01dc76280cb1e5e03ec95a8e991ed60bec08b81db03be3c5477d85431ee204e48fc87130f3e563c29283f51ee6057c3be847d05d504e60b88c690692486208bce990076020406e874e81973db40fc80cb1d3203f41f940e38036044c09c40cb83aa01dc76280f91eea037401d806500a63dda03bc0f91eea03cc07a8e991e5e075403280771eed019629782831ee1014e2e58179230e45ba001c0f91eea037400181171eee067474c80651d8a03d479785cb02f2032c7b780e3040a0704029916f1eda1c640ea90c4840b12ac25384a51efa3dc47b9853b0a82124c9b3405381c6019476280cb1ede014c08b8f77033a3a6407a8f2f02f203e47ba85cb01ee3dac00180dd038245bc8bb871d0d561ab43e28f7d1ef6134c8f0847d263a4ce20e0c0e30a32032c7b780651d8a03d4797819d1d32000c07c8f75017e001401e8f4503823dc45808efb0a8a14f436c41c181c614640328ec501ea3cbc0ce8e99022e3ddc00180dd0a863bec0e991008197045c7bb819d1d32019476280f51e5e05e407c8f750b9603dc7b580030442110438c871d0eae1f1416080b91aad01960ce8e99022e3ddc00180f91eea030c0658f6f038205c40bb92711ee2150c03241c181963dbc0e080bf018e000c06282051e5e4ad47b5819d1d3203e47ba91f912ca1c4c38e82cf05be0b543ca87c51e8a3da48ba92591efa195433594b51ee5032e0e080bf018e000c06282051e5e4ad47b5819d1d3203e47ba822523f2259438e82cf05be0b543e28f451ed245d402c825d24b23df4301866b019612947b94225838202fc0638003018a081479792b5033a3a6408b80f91eea030c0b8817700ca043c2a2853d230a434c17541c1817e031c00180c5040a3cbc95a8f6b033a3a6407c8f7508fa12042428f731ede0ffc5d9912102be3c5411282e1038220aa112c19d1d32045c05f817102ee015c112810f10c5089606180bf00ae043c3c64205833a3a6401d81171eee000c07c8f750b9645bc0bc87150e321c7439087570f8a4ff478a82051ede089423e848105b5089607c8f7501ba030c04b84d3094a0b0a102c19d1d32045c7bb803b22de1c743e287150e4203e47ba85cb0006030c63684eb0585067608b8f77000603e47ba80dd018603cc07d8ec51e5e172c1028f6f090a06740de81bf1e2a041429f8f730af2129427293f8833b03cc76280f91eea08147b78485033a3dc408b8f7701f63cbc2e580fd1ed6000c06e8c6d0e4a1ca43ab87c509a6136442180b90d5a3df47238f7b02ea13ec2a18efa840b06747b880fd1ed6000c07c8f75018e0ff4223862101663dea0cec0f31d8a03ec79781171eee000c07c8f7501ba02fc1128f6f009a0a1c23e84811ee60ffc2c48bb32242057c2bc8f15037e0744102819d0212042c45b8efb0a8a05fca4842058b961d1c3a88204850f03e47ba84a701f63cbc08b8f770006030c40387bf0f7a44b43d6872104fa002421b85190a3a3bec0bf806484fb03cc76280fb1e5e03740618097056606f40df857904e314fc78a422581f63cbc0798ec501f23dd406e84850086201c3df87bd225a1e6c39085cf0182025c77d8505037a501208bc003022e3dc41388ec504fa0a1c7b780f91eea03f47b582251efa1aac136422580c603e47ba84a7090a08947b68325282d089607d8f2f01fa3dac04080f91eea037417d81d512ba45fc38f86ad044a3dea192c0f91eea12141fb84a700c615e41928f150b1a3dcc88f851912e10c9602180f91eea121407d8f2f01fa3dac06e81bf109618b474d82fb021214147b680cf009250b2143c27d04e23b1407c8f75009a0a1c13e80fd1ed609c476280f91eea045c7b884a701ba0c947a28f9f0e521f1442184d51efa1ab407f8f7a864b000c4b885310a524614368860127dd09f61388ec5022e3dc40018e99004a09f405f80c7018a3cbc95a8f6b23b61c5439082e1102d0bae7b58f45066645747cf427d84e23a6476283dd08fa000c1388ec501f23dd42408f73090a3dbc1ff815f1e2a2ecc2c480bf018e031408b8f71004a3cbc95a8f6b094e018ca1f85310a661b4477d866703b24c547be40259d8a3a6401d80f91eea07e4012828304d61c8c3aa87af04f90b6e8958f7284fb03e47ba80dd17fa15e415984811ee6163413e42b381ba030c04b93ab058509c600180f301ea3a64797826b22e203e47ba8003022e3dc40798e9901ea3cbc14180f71ed6031c389871b0eea))))) (q (q (q (ReplayFast.packedGroup 6 0x17401d800b0b8a01a47bb8f71001e009477d809b22823c540268077012a3db4372871e81370f743a5407780060714ac84025823214dc0c3400f800201a47b88f7901f23dd42e28f77000607740f081e31e2a3bec7b68379259d002e0038f2f01f6010476280011ef2009405b800b02063dc40078f72804b037407c8f7500023de425480411d8a001c79780fb1d3204047b5802501363dbc00185af0a3202e477d865b1eda0bec08b402587ba1faa003c0411d8a03e47ba80011ef212a400180dd018607e42e481d700ee3db40128efb01363dbc05c85af0fe21d64101955102ea001a05cc0011ef2031c28c85210215026e24295a318d901de0008f7901f23dd40208ec50faa01be0008f7903ae03e47ba85c9010212a406e87510eb21fa43e285b109a61bdc2408f7d25aa3dcc335830100161eac0318f70808303e47ba80011ef212a400180dd018603dc07a8f2f0b9200140128eeb1ed9009608c81d70cb60de428c81690b5e05c43f887590405001607c8f7500023de407a8f2f0b9203cc06e8efb2aa256ac3aa871701950006001800500ee3cbc09c80011ede010474c809b007e01bc0028bfd01723b1403b804f0006044c0008f6f0082026c11080f91d3211043898795004a3dd405f857927f23dcc2028b7728de05041b192a6817300047b780f900ee010404d8e9908821c4c3ca80251e5e000c7ba80c3037e041478a8f73023a06d42bc93f88083009400080771e5e000c06180f31d8a01040df8f15023a512490f81b500920524445818f254d01060008f6f01f23dd40798ec5004a000c00280771e5e04e4636871f0e8e010432d959117fa3beca9b8f14808303f403b83f2804b00047b7807701f23dd40de802501fa03cc7b58ec5090a31b439487c510863df406783f2804b06f40008f6f0006001403b8f2f02723a6404d803f00dd000600180251d320004003c0e31eed00060128e9901e63b1407e8f6b0006001403b8f2f027203e47ba80dd0186172c02081bd037e041478a8f73009a512425283e307460ec4000800722ae3da2020c0bb004a3a640798ec50006001403b8f2f027203e47ba8e470eb21f1405c804107fa0ffc7b88f730902201a05cc0f91eea02ec03b8f2f0006001409c8e470ea61c842e580251d3203cc76280fd1ed603748f28097017212041ff8f72827307540e98f6d0cb63bea020c0f31d8a000c36486cf017e01047a281131e1102ee03b8f2f000a000c36686c9018605c40ba805b1df5009603b8f2f000a03e47ba80c701763bec0128f7701fe042e91f8f7081ff1474580402580ee3cbc05d8efb03a601b404d805d000603e47ba80dd23b23dc4253802501ee3dac8b8871728aa3da411680ff010e020c7b98f15023a517a07fc00300da01dc79791d91ee2009407b8f6b00ba02ec77d81d301f23dd425380dd013645c438b94551ed2001436780c301fe3db47a88f7d15f60eac9b585c281ff01b403b8f2f23b23dc401280f71ed603e47ba84a7013601744ae8713019502ee0018005018604640b7834106960d2432d8f6d292201dc797818326e23ddc05d81bd28da263c5fe40bb83aa03e45538f74813701dc00280030d9a1b24061817100b6554203bc00500061b3436480c301f63a6403b8f6f013605c402d856f02ed026e03b8f6f017e031c06292b51ed6030c9218ec501f63a6400186c90d9e03e47ba91f90e261d9c04d847d09023dcc1ff92010caa044c02b803721a608b47a292d11ed102e600180c5017e0b3c16f82d51e8a3da4111805927420b1204dd1f90e2a1c8401d80030d921b3c06e80c5017e25947cf8097059e0b547a281bd1ed2088c02c8677058a4e8420f83431c4501de05f80c7018a4ad47b580c324863b1407d8e9900061b2436780f91eea0374242807712ca0b3c16f8f4502260154869867707ea17c49d440778186031406392431d8a03ec74c80bf256a3dac00280030d921b3c0b88bfd022601dc16782df05aa3d147b4822321a642a416283070bf501de07c8f75090a026a026c0030d9a1b2436780c5059e0b5409c4005800603e47ba8519009a3dbc03b80b91d32440c38987190e3a1e7c39b87950eae1f14af98f710a5e150c7bb8efb000a456c7b68f1503be047405d8f2f1da215e42c693f91ee502ee2e5916109d606f4a1e8f72817301dc0268f6f0a32000c07c8f7501ba030c07e80f301f602e47b58ec51e5e3dc404084850a5e150c7bb8efb0b96017c0e98a371efa012405d87230e4a1cec3ed875722b615a4ad58f150a0a06f490f94528177000c36480f91eea31b490b81bd037e0b3c16a8f151ed22bdca00407780ee03ec79780b91ee214bc2a18f7702ea3bea05cc04d1ede03cc762804301f23dd424285192be61e843d6872104f901de28c804d1ede03e47ba8e9900ee3dc401f8bb880ef14bc2a18176809b146407c8f7500ee02ec05c84ab094e12947be8f711ee653ec8ec85431eee3bec026810b1d3205dc07f410b81fa03ec1f940ff9ef6000c36686c90d9e03e47ba80dd018e030c06280bf1d3203fc7979243256a3b147b5803b0d5a4404191810b059e0b5478a813996de3da207fce9901f23dd42e580cb0e261c6439b8757103a456c8b081092c0a3c52065d1711d31013607c8f7500ee129c7b885431df647647bb80dd009a3a640bb80cb000a3cbc39d85cb0eaa) (ReplayFast.packedGroup 6 0x3a6400281cb009e46c402d8405254a422c26086e7042a079498c85e50036453a033c04f0396006c851405b892e4b92002c00b00063cbc00083fd02e2072c88c821501ae079c0bb923f0a2a0014319852b028a211c035400b8016000c1f88f2e80b33a6401d80570a32100420183ff07fa2f9c7b98f7126de428a026c05707ce0902012c51915da0ff47b9932b1ee1003e04780570a8e434c45b82eb08fa2eca005c00b1ede05c4000938900163dbc00d8ec501ca000c79781711d320a7c153803b0c96016430187150e42003c0bb8f99220a428c57886eb037a034c33b400f80163dbc153829f0c06006c0b8959680173b140038e99090a552c38a872118da0f1440b400380063a64003c17100022112001c1f902e201b40bc95511eee043c00180070a6e1a6c0b586ff01ae1132003c00300da07e40bc8f7704d63de4aa8810f01ce05c47b880251e2a016c00386290a0a1454a018f6f007e0fdc00d814117fe013c76281bf02aa3a6c2428f7308fa51447ba4007803607cc0de80d501923de40eb810f01ce04cc7b7800b02da0d842b98f1504ca3de40fc81cd0a0a06f40f98f6d1ee2075c073805d001e001c01f81f301ce013438a8072809b07e43c380c108fa4c4c1f9400f9ee200fc073804c80173dbc7b68f1504ca3dc4087805d0a3214b429c800f1d8a013c00588b7264a53ba02dc06d03f205e47bb826b04ca3dc4aa8810f01ce05c40b58519003604cc7b7803f009b48dc8f540418e3a01ca01cc1551ee5009603681f902f23ddc135826500063de40eb9551021e039c02e81710002022c0f68c6918ea573c28c80391d8a020401281bd03fa530c0d993110af224347b495430b5e0c0c3ee8f7d0f82451c2628f751ee61204269403981164dac0e4875b121a4da489f402598ea14b428c8c691ee2043c01d80251ee600e40998f6f0a4a120c91740398a321bac0458f7106be423402a89d925b619dc7b782cf27be47aa012cc750a5a31a4375808b021e4dcc869835f010231d428c81ed021e017400081331ede47ac3d0912d0e4244bc63682f522463dd2001c06d03f205e47bb826b1ef2075caa8810f01ce01740b880010d9e1b2436680031d8a020401d803906c20de41a4834b06823db40998f6f00823dc4132805b004a3c5404581bb244a07b463a9227037a04ac8918519009a434c7ba85592475009601d8f7903ae039c0df8155004a3dca02dc0d505ea016c8978519225a47aa012c08f032e3db401d8f7900ba009402680079ed20c04003404d81020b14a7a82cf1efa02541849130808314dc63a8f15037e0554195403980063b1403681f902f23ddc1359551021e039c0b8825b237a31a44fa869b0192035478a85191ee209940df80259e2a3db47bc800f1ede015c28a814706b60d0c5bb8f4507ea0ffc03384371ee63da43d0857d150a1eb432a845c801f0fdc8c78436800b1b3436485150cad000e36686c900da07e40bc8f7704d63de40eb9551021e039c02e81710002013c00181f303da3c5400289f50d36003c05690a90de6222c9458238801f09947b8851901063db406b80d5009e022436686cf037a002c116803707ea10dc896912f05f60c247b58f7d26260b94163866b0aee103c352400b9ee23da488694a5002644b421b400583da3c5404181f31eda035402780891ef2075c087836106920d2c1a08b5f02ce05041fa81bd062e00147b48301074e001c69c857d1ee610147b882650e11001e1d380830b4e0e9c041819f07a61d342d64005a9d60b12001c04f01121b34364826b2aa2043c0b8825b00b60de41a4834b0682090428c85371eda4dac0a0814707ea3dc41328f150a22020c21b912d294a44bc7b4830929ea3df2000c0bf0186000c364800b000e3b140798005037a00040b8825b0682013c1c94001800e3b140798e9900023de40058f2f03ae03e47ba85c901ba461c8b84005800e3b1407b8f6b01e63a640008f7900163cbc0eb80f91eea172425480dd001e1d543ac87570e2e1f1493e87a71ed23dec002844122da01c47b78f450072180c173825c800b000c0038ec501e63a6407b8f6b01f23dd40008f790952002c79781d7001e1d5c93e8f69045a001408c80c3018a05c412d83490682013c162809d0281003e0008f7900163cbc07c87d51ee9001e0008f7900163cbc07c8f750b9212a406e800f09a61f043ab87d500163cbc00380c3037a06fc138400f81f23dd42428f6f000e03e47ba80c708fa12049bd8f728017001c0008f791da23c540ee80030016088c06180c5018e490c762808101f63a6401d81011ed603e47ba80011ef212a48ed839d0e2a0bec17e82f70e423db47be8f6915f60eac162866b059e235c7b9400b8186031406392431d8a020407d8e99007604047b580f91eea00047bc84a901ba3d148ed839d05be1c5417e82f70e423df47b488d70132070c7b940078002000c36785790b26001c0de80f91eea00047bc84a90006030c08e959103663db41d8834903c63da40058ec501e603dc07a8e991ed63cbc93e85c90eae355c0b8825a8017000c00381bd023a030c0d983b11ed20214ac88f6d060200047bc81e301f23dd406e800b1d3203ec79785c900de081c0b880491115002e07c8f7500023de4254803b2975001e07c8f7500023de400180dd00823b1404080071e5e03ec0808e991ed6)) (q (ReplayFast.packedGroup 6 0xa92026c057231a292c303862329f60d741058f7c8073001402b918d07fa18d4215800f1e2a020c001803724d6051c01c887512de53ec7be804d213205fc14d8f2f09d23bec7b591b51ef2017c17e80bd1ee9013643a896f29f63df47a28f77042e0ff423e85f11d3200f40268c5f09d2359c9528f791eea219c2e291c6809b3a647a2847d00063dac95b823d0e3a3b143e2849522ea3dd201cc005037a003c78a800300024764af88183031a3de474c8efb1e5e039c559803904463bdc2b640398e32039c001916d1e89003e0028057231a022c088926b07fa10ac00781c918be4fa2007c057001e4632012c111038a003e00d865e800b000c0028a67026e04c42138c32800b003c7b8805307fa144c0028f75009a3a6407580391eee009477d80030002172c2e28f2f1ef2131c0f58bf1088e426c28c80591e2a456c39e871923f245b47628f450112072c27f95050429016602b808b038a0444985940080a7013474c80051eea00e47bb800f1ee2009477d850500063dbc95391030e261cdc02985cb00c63cbc28c806a80a7000c881871d0f8a1c643cc856909d61464195404d800a3dd401c8f77001e3dc40128efb00be000484c804900fa3cbc09280ef0b96074c4c580531ede013401d840502360b2c7b9404d9eee3dd479785cb1ef60164147804c80b33dec7b7898d1e8a3eec2fa8da680a700147ba80391eee003c7b880251df6426479785cb1316074c0778049000201f4092805f0a260ff401d8f7b00a60a3c02c8f7d0d5209b202cc3fd131a13248e290d721361ffc9858a9b0471014e7bd8f75009b02cc7b5403b85364fd47b58f7d09ae12ac17e8706804b00e47bb80051eea003c7b8804d1ef217140018a67026205fc01d8e99004a422a026d1d7254e427a01dcf731ef2499c6cc94c310b9009601c8f77000a3dd40078f710a0a000c28c85431ef21714533856902fa1e640298f2e801f00e47bb80051eea141400180010866017428c84f100b2043c03485cb0b8a3cbc7bc909903d6019c0be91050a8a3a647628865042a010c01d8007037a04ec7b780251ee62d7c026800e80b3016402e84f10a3200e47bb80051eea10cc0008efb0a9e15342cd86eb00da3a6484c804900fa3cbc09b85cb2a7e30cc6d88cc3079a0cdc1b2406d8006414407f873d1e5e01ae8ad8ed11e29016602e851900723ddc0028f75094e10cc00180012682016477d854f0b6e16d406d82f52a7e3cbc84c8e9901d61cac7a481df1e2a3db40e283d72801016601c92a700ae4d0402e8f77000a3dd400080690b9617147978f79213207ac03391050b6a3b1402c80db07b60902034c05d0a3200e47bb80051eea14140018a670ad205fc3cc90511d31017601c8f77000a3dd400080190a36147402e8f791df604d409281311f3207d48f48f2f0b9626342dc92a709e62ba46678da90b8209246d884c309963df43458dab20e6102c8c840638b9617147978f79098e4202005c00b1df5010eaf98043090a1b0202ec51b0a3a3de44ce8efa807300147ba800300ba11f401c856b00f501760028f750a2a3dbc282800300ba15ac0c78e99007e440c38a8787018210547b883f9065501760028f750a2a3dbc28280030002299c4228e99007e440c38987150e6e1e1c06084151ee2004c1fc8f7321164bac53985190a6e3de42d281571df500e628a8f6f000a3dd42828003000201747b895f121163a647b9803f220611fc1fc803880bb14547b780051eea141400083f70aea04c40c1818d031e44fc77d8f2f1d323b1401f8763090a00e69cf8714800b001426d400ba2b63c52003d35b23f1001623e8005001606340038f2e801700147bb811b001632c495390651ee2006428e851b1df63de40fa85ba80173ddc002847d0a0a1254289848f08423dcc005818902fe3cbc8da8efb1eee3dc428e83fb00061f6400c911f1ef249342a68579097a1b242df8cdd0471002e762800300023a648348f7107f612b48fc87130f3e1e5421b93ab0a32146c2bc85b91ef1001623e85050002001479780071eee002c2478f73007241a47b84039800600041fd87d920f23de2005c5170d8e1b3c278811505fe05b477d8f770006524c8438f70800f14147df85151d323dbc073803f000601c438987150e6e1e1c06084151ee20fd400984bb088e146429b881d1df500160018005091e3dcc8d985130b223de47688f150afa2992002d1af0972087484e400382e2000c79780051eea001c74c800b1eee05dc7cc91050dd608342788855235d002e0018f2f000205c40028f7500ba06f40018f2f038a3c540318f6f00163b140038e990076037c0028f75000241e426f8f79097200e2031c51520f90176a7482148017000c79781cb0015016e26d8f748017000c7978171000208548838e9900ba00147ba932f1ede000c79781cf03ca07ac0f48f151ef23db404183f125ca3dac23e849101d20bec7b983f9095e1cb4973400580b600147b880630016000c7978171000208540e781e503d607a478a8f791eda020c034911b23f60b3c5e38f6a80d300147b880031e5e00040b8805b042a079c77d81eb1ef214840f28f15010607a47b681cf213a0c34253806300163a6407592e507e211f47b58a3705f63df489786a5225a52c202dc00b0006072c7974005801605c4877800b099e000c79781710002) (q (ReplayFast.packedGroup 6 0x3abc9528eb0802b03a400a8f811e8e011403987150f0e105c1fb83f91f0a4a947c3401585f200f47ae803f002a48d201ec03d2bf61c42064c3950d8a3ee4142862a818702ec36280b7049e2a5a05ec07708fa182c302865105220a5413f829704161a740008ea91f723f7c01f923505f200563898715221e1e1c1308015082d02ee01080b6817319e495483a0816f31f4a84835505a62a52059c077016611f4666809f049e02da059ccbb0166537c05bc55d16d102ce1e18aea814b05448a840779b7201dc6be80a5198a36ec36a81510de202dc6cd84e722a629a41cb80b31a3e0d242c093370be502de00d8c35077e0294662801b186a4d7c8c94077814a33146dd826d00ee36e436a81510de220dc41a8813209a02cc68f80210d1e10bc6da40b3803625fa03bcd9b00ee166c6dc80a5198a006c61a8dbb04da05444de867d016501de0528cc51b7609b44ca8db90daa0544378883f0ff602dc278924114d2369ca7b859f0f0a576434f94cf0cc236d458880771b6502de6dd86d504da029466281510de220d4826801b186a006440a80b39b6a00841df40a586c2053c6dc409b8776347204cc0931871025623491791d962a1a03dc4f3269a56a40e4868680f30cb431293f12a5e1a3c35f83d5072a0ae41f99489038e03d40f2807b042a4cdc0c280790122157c1ca93370d7e54bc2b68d77014a083c016828b0e1901e60b893f10d3a0b3c74082771eb63ee47ea81b105f621a4754807905160294935860680f703d40e381e5042a1a7403d809109b6097c7408ff880f7029c65e87d70ca6064c154407788ce0d4203ad32505e101c634186472b3101be33e816080db4a2c04f406b80360f0c51f4069803628fa032cead26d9018e010843880bf0d241da405d98ea2a6490e405b8236249a02cc8eb17fd014e33e8256809b452c1774049a1de1ada01dc1ab034a066201cc2b507ae0eda016c3492a5e1a3c1ea81b1035e0ae401686b909da107424d402d84b2029ca444025a9be094a009c4e7079d003e0d484870276218a005c67d26190026027811103920502003c6d71012185a002c3af18a5000e00d81408003001c7b78001000a15dc0c78e99007e41f479780e703063bec2b685190aa6000c03887130e2a1cdc3c3815b103a004c08680090be24ea420c847d0a12136c3e78f75107e411412f400980360d840a78c3d07864472000c0071ede00140018f771aee08340008e99007e002400d8075115e1c4c39b83c10786002ca7f882b029e3b1424c80a91631002e28c800313ce058c6f192190015002600280011eee006c45783c129fe0cb410c4001800a3ddc0048f75000208340bf90791eee46d45f54009a1323cbc7bb8005041a05fc6bb85cb1b5e00244a28a8b001e10e498d400f9eee00140038d77041a05fc77d805f21323cbc7b785cb131a262c0048beb2106251453e8a8b17a23de46d7800f0dce36a49528f7308fe569c1e686930c0a19043c0400f928a420c84c8f2f01de3ddc2e58efb03a6017c024854b1496101c984803b005900267bb90991e5e172c0038f6f000a08340bf8efb03a6000c0048f710b9e1e943ab877280133ddc00390991e5e172c4c5898d1b5e03bc002820d02fe3bec0e9805f009235dc004844300763dec4ed855f23fa053a004ca7d0b3636bc6d494cf1a99001e0028007001235dc7bb4009800e00142b64007801e3dc40008519004a002474c8007007206340c18f2f1df62c0402d4039800a15dc0124009831e4e22003c519001e3dc474c80091eea001c74c4009804a14640078f7100060024797806516023de477d85c90306299a004c003001e3dc428c90510e7a03ac25380250072015c002818d0012050c3d481cb0e3a47e476240258a3200e40078f71000a000c7bb804d1d32016423e80530e7a001c7ba84a700ba03ac79780090f521c748fc8ec5003651d2004c47d0072003c7b88057000a000c29284371ee60fd4004929d18b618cc0388ec50bc61c5401287211e2a025c8ad81bd20f63bea02ec4a7100e1efc8968717086e00248b74007800612542478ec5000e3dca02cc00f1ee2001400180011d820ffc7b980070a4a3b143d292e5247a07243ab8f2f037a3c5428f81d11ef2391c5ab8f74809b3ddc28c8039001e3dc402b80050006000484c807d02fe3cbc00d8efb0a9e074c0a481bd009a3b045ab83ff1eea3dcc72391170a49013602b80050072006c0a481bd03a63ddc0078f71000611f40268f75100e2944723404d800241e201cc00f1ee20014001810f022242b477d8f1508fa076401c851922b61d0439d873d0f8a1d540268f7700a63a6484c8f2f100e3dd424a8ec5037e038410040538e32000c82891f91eea1254762404d821e3bec0888f15000600e428c915b0e721c8400290ad08fa003c7b8857720fa063c7978e9901ce2c047ba849524223b1201cc00500b1003e02b8005231a0ff4215847d001e3c5401c804d00620424089810f1df6014c2ee8d0d00b335dc42d405383b20ff400192a5089611245f891c504ea3dcc28c80d909463de48ad857d0e721d243d681a108b60e8c1668956809b006ca364039800a015c1fe842b1eca001402b918d07fa10aca6f8003000200e4090804d1a8a1804525909b01ae1304264942900460b244ab8a6c809b00040908845000a015c8c6804d0bfe) (ReplayFast.packedGroup 6 0xd2404681412152029c16c404b8146022402540a380b632c204ec56b0a2d02260468349072a0cb4348404b86820d2c1a6805b0096016436684f102824e1c99685370a5e01cc329404b81120e540254089a4aa016c02c834d06960d241a086cd011a13c472780a7006e05046f2921308ca0322025c6cd0dd6194c139863f011202741a586cd0dd6194c139863f24aa016c02c834d068213c49c38141265a073428880c90b1a13144c8804b06620fca04ec349049a04ec04e408980b601641a6834b06920d04366808d25aa022412680a3013b0244b0040898112495437584f1006e02b46f28919019a131400483830a66027202dc059069a0d2c366808d0dd613c4067805b011200dc15683fd24aa43bc196839507e62bec8ef837707b60bb49e586b3054d016e0678059069a0d2c37584f10a2a016c01b83fd0a9a0de41b7945c80b7034c1a5834d0a2a016c7d540d386960d24046823480b713c47b2805a819f0d2c1a4808d08d5016604683490696016406780a7814e015473440cf80b20d241a080ce816b4bf4329813e812f023c044832d072a189476b8233137627044da86bb11f9016602c8b5f07e21dea02cc34b06920d04046802f216a0fc404b8059061a2a141a3409787de0fc4134834b005e0fac1a683490d9a023437584f10396486417794e3062203641c191af179e025c04e853325c246b204ec4f1255a11dc2888546812f13c41fe9124811b1bac278801b016a1b341a5834d01a602340478c5b006e11c42029255270e154c06a8233013a07e404b855103d60e1a04bc335029a01a40bd87430e8a1ddc4208359012e30f204ec0d501a602d41a5834d011a006c0478037080a49540a084f108e2032436681cd05ce027433880dd019b1bac8ef80cd0aa1037605a80d509e20234069834b069a023c01b840508e2032400d92550282073417480dd06de0fca06ec0b501aa13c404680d306960d340478037080a11c4064801b24aa05040e682e929da0db41f940d589e2034c05a834d00360d2c046808f006e101492a814108e2032423686cd01aa19c415b839501ba0bcc04e826901b50376172812681ab19ac50b408d803602d4366834b069a034c06a86eb09e219bc33a808d006e0374156851507fa49340c0934b0a9a05040b383792856027457c86cd0cde19d417184cb069246b490c83f281bb034c05a834b069a1b3433a808d006e379421f84432b71035606a8675011a00dc4758bff08363eba06ac08f0bed034e02b8055009e034c24f84a108c6260a069c01b016a0d24067c05502760b62065c67108e619d2064c34d06923b9452990e6818343bc150807c816b1bac00d935d0bda17ac05a832d09e21deca8288b70276030205ad35d032a04440b285df0a320b3cac692fd016a030c1b083e507d63edc7808f3d1e4603b40ae873f0eea0c8417b82fd1f4a19a480240c387d2087a060c77b17fe434c4878140816b0e54946401d803a006c0a2851508be00ae1ca8770803b00c401580332a0a42b48d2801d018205c40b2810906c2146454d8399061e3be40c6818f02b23cb40af8e94803b00740158031016903061cc823301820d340b2928d0e4e00cc00e8cbf006200ac3758887087a131c31e822903ee2e1c06d8101055103061a68165251a08cc01993ef031e2a4c2ff83e906e102d643686010f11025e0a886f4808730e42af93468083141428c901f00d2010481b8043090a40a46b98d690b92159c81e852f207500fe020803f1d7243bc250403f818608dc27885170a32141480f8041206e11f401f90290a6e3c4403481731e860fbc802403f87ee010caf98ef30f4243bc3c38eb9007e1052020d01f046e030c278850500d2136c23e851728823ae401f80b52052030404b879d01ba010205ac0c328823ae427885170a6e3c440b985971e85025e01f847d0a3203043cb879b0f3e1c8c8f58525016a12cc817903d092214cc7798f11012e05cc0de91b11e85030e2bb820d207501ae0a886f080d301a453880c314da01ac03b83bb00c6295a061c06914e219541e083bb145e295c035807714e6176421c8805017b08cc03c406b94e20f0451782d300d6288205dc021068902e61cb9336816f07bc25f40738dce1142025c6eb04a1011e2e88bd4808b1794025403d8042256200ac02900ed00060598077016e000403980b701760054a6f8022802b01cc00a803d00f2466a01ecdcf01720d24683824f04aa090c30186012b5a06b4438803d003100561a480731a0e027c16982550486180c30090ab2b5a06b44388197008e0062000c077016602ec05b8001002a0114039c0731551011603b80bd008a090c06140458692341c0229579034e13b412a80c3813e466a05ec07700e7093c03c40458692341c328820b0032008c12782d30c1600f4362824a807b373c6e38dc11ae60ea46d14015817602dc1a480150c12518412a82431a0e42ac3c481970032011401e95ad008f1a74105804702a20e5480240479b9e0afc6d140458dd209cc293403da8c22aa200ac0c30c19000603b80b3017602f42ee847d016e082c34e80c30c1a0324000828b05123aa47ef8f5b01d2011403987150f0e105c1fb83f91fce4a947f8400180ee177400a803d053a00047ad871115ea3b8c04490ef008e0c7201ece971d563a7438880450ebe1e1c20b83f707f2)))) (q (q (ReplayFast.packedGroup 6 0x492c01086ec805710e41e0801f059e02c41de813d1831007e00f83c5059e10e400d83c118660ef401580b10456578460f402b95b2578456b401d803610e41e282cf003a02c4aab401d8036007200fc01b08720b3c00f8ab701720e5405d401f88720b3c0588a94803b0b3c3c8400b813630ca000c0011879001600f813b0252002c0158045006a0fbc0e68005047e0b9c9708674800b007c015800309e204ec0058517000a04a4022802f006a0fbc9098861147604bc577801d208220cc329950a805f000c0058005027a13c409d8517005604a402288610dce00bc7568b7f025d00d600180050472000c005957505ad00be00184f10dce065401a835280570014278800b0a2e000c015841f047100ae001800b000a21842788517027a04a409d80370056434c9928cc92a2a0192015c6e70d3a13c400f813b0252000c005800510c200dc28b81310056151488291bb255a073490994e91f3600ba015c6e70d3a13c400f813b0252000c005800510c200dc28b802b01ae264410494e908f6484c017d1cf048e027c740825f06ce40b2015c01f027604a4001800510c200dc0178bdb26d202a4198802a805f00140058003005e2d1484d819a805f1b9c34e84f1003e04ec09480030016001443080370a2e04c40258519007e153c835833f005e426a01fc69d09e2007c09d81290006002c0028861006e28ec28b8131009614648449079235a00be54384a3239e37c4123809f065a08c4740825f05120fbc7948eb31e1a403c7c68f35105d0016278800b0a2e04a400f813b0262000c51d89ef005e4e3c00291bd07b238a4683402f89e2145c20881310252046c20f83fd116a1b9c020400b809a1454094801f027600bc00585a3242500be0229561057a57f4047889480170134094801f0276000c005825f005e4e3c00283c913d6282c50d893d02a6284a017c00b04be136c02685150262007c278813b0252000c017804f00b21a7401f8e81206e2a2497e4059805e1b9c42b8443055d013e51d80390255002e02683a30aa604f409881bd059e157c37a883d107e1c2c3fd804f147e30cc61c8c3b078e5264a0e86af0cfe174c00582fd03f607fc48f89230f55013e02c804d0252007c09d804e80b3157c2a980030dea20dc3bb8515005e053c094813b16662f743028233007e0d6419a95cc809f4e3c00283eb2659013609d812900062184026926b0471013600188610a2a08e409e81290276000c1bd8605006e0d4c6ff803e8097426403e80f3039900fe59a8652803f0cb400f81c50392000c02683f2803f072419682ef00060724a2d832d00960714094808b291233bc13d8293052a013c0d182b5007e000c0e4945b291209ec045812919de0a544a9801f0822106c020401f811604c409481c9291233bc063804b28b609ec14a89530d3a4bf40e2831b275a007a01fc9530d3a4bf409880db020e136c20d803f029e015e1d08dce809f000c11c404b8392000c02583ed2b7a516c11c404b8252022c09d8863039204c40018c6909e2012c177867505e219cc19493b52a9e0cfcac0908d00e5012e0e2800322965172020c07704da053c6e783a104be1ff46e04035a11a1552015d16505e5007601a85ed0576032a002c03727424af2001c089011a000c1ca80b480070014126827300961bac0018165009e1c9a001c00300963d94ae6400389e2012c96c86eb000a423400e8089085a00ac869908f017e1374001813d012d0076025905324aa13c43178a54800b00746588004803b00740028089239e3eac85a401d800a058c65884230039007e1058f4300823bca002c04b26ba0014375801f21b6013e1f2838c803f012c002935d011a01e418880c305d9007699d804b0dd613c428a854d28fe0ff45f884f126ba333c95f801c800b4cec044804b0dd613c40b2800500ae46142168037264a267c00d805a800b019c0b2808d0dd613c4002801f0a2e2a746518002803f01641bf400580964d74033801f02ca0224046805d240e04b40a090c3009e0bc404686eb09e2145c299863728060014a50405d80964d740b28089011a1bac27883752286017c9c583b3254e017499285372a4a138431c4067803e059499d8089009613c428b813b0a6e14cc03a80a3199e52240608067072a146497e8fe51fba3a9c7f781231e79028e025808d0dd6028c054847881470594044808d0dd613c417882f3061655dc32e82b92a4901d609d816702ca0224025808d0dd613c44958263191e1644a01952526d601d200fc01f0276059499d8089009613c46678652803f059c04680a30a7e029c00f804f2a5e39a2053c1650005028e0b2804b0dd613c49538533153a16449b980a302821ae41b9920681471bac02584f10b224dcca01892b0112023400f804f0bde0bc4179800505325282044c395049e022404ec04f29110226025935d0bc2093c99d8d3f02ca4a3404680c3049e178c22982ec80b700740a04059803e0b72025c6cd00b651ac02d84f1013a012c02c834d06960224996813b006e028c05380ad018a09bc03e8395054d02b602c808902760d2c1a6932d006e028c0538349011a2a1448b8059011204ec1a5834d265a00dc05180a7009601f41ca82a706ee0fca053c349051a09e41748327065e073409580b703760e0a051c04b065a4f84151836d055102261a0834d0696) (q (ReplayFast.packedGroup 6 0xc1c9d0954c805700642d08dce804f02cc60340078d06190c2eb83610006001ca67807122920c4c41e8711101a1c2c3b0938d2a8a129c0788026803b30cca4c85cc8007000c0a89151015e1bd2001c02b000605448a8801d005a00ac00185dd2aee006c54a402d82a201ac36b91511b8500ae0a886f522a229f200ec077003a2e9200bc01727cd00260048304804f002403040178012005a012cc651a39007e68a84131a2d0046a4c8c3a80170af43b4400980160044004801f13fe10e40528a14803f002c0088009003e454450a401f803624540088565049e2372005c0110012002c035814f0022002400586f10c8e266400d88f52a9222e2005c0110daa002c00d89228017004436a86db12860eec00886d713321afc00886d512d900261368009106e002c00f8011087220d482687b70f0601fc0438081004a24cc4fe8a030db600b44ad82bd0056009c1e48571015227c492789b2804f1beca398026805b020c04292448057226400d83c31211009e33c92f71331009600d88f5001620dc00f87b7010e02041dd802529be00fc01489f3249e26e2012c3c31119007e008843910261edc0438081010a4a0c501801b124627ec92789c329be0f0c454400b906e002c4098085010e4a0c00d88e90782248a005c00b11aa006c611400b8106004421c88370fc2021c00588cf0bbe007c00d809f00da22b445f83bb07861614459887b004a231a00fc8370fc2020c043801f118e23a493b88ca803f20d482688370f6e007c45e92571195007e2ef801110ee557433c8315260600940558a4111d1002e1e0801b106e1f843db8083010e02041e283bd110223bc619924f11f6141c4919277120d00260088027003a20dc409802724a61f840418087005a0024005802126be27a42c289cb000a27744f9400b906e2004013802f1026494c00881510fc21edc03f8083010e020400f800b077600ac002896d12a234742c3924f12aa003c4a5402b877600443f087b70106021c040894d0b0a255468e924f0ac200ac4a5400b906e204c0139253100200bc00f801102a2002c04380830fc223fc2c289070f6e00440408c33249e158447d802ba52a02a42348411093d002e41b8801004e00bc0088151106a413441e870b0fc21edc04180870102001449189031866161c9278c15120e23ec04a8998801320dc013881324a600b441b80270012015404e4009900200bc40992530be200d401e800b072a00ac0048021113d00ae03f814500060342004c07f001213840088083010200c40198111022a3af47928bcb05ca0b9c4cc8901012200ac05082b709ed00c603f8083010200dc0a480311d7a3c9417292a11e321aac78e4031a62206e43e3828120120fcc678837e8013020c04080850d1e3b1c78b936b00120cb4480400b810602040428031025a05241cb800300821a3c7638f1700164a847b187c71e65010615d82b9003d00f601785f100220544042803d0bd204b411783970ca63e9201ec40d0d8a1b3403f8083010a00dc088952f072a3c5c3368384806b00bc0088151007a00d42ea85f9046602441ca8083010e02040428f1b1db23e74088800904364c440c8403d8106021c0408085025a0e5c78d8ed91f3a0b9415c8901029500d601785f1002205440438035072a194c7f740358dd200d41cb914e806b1ba404180871e36292c34a865d2b4100be008815100fe020c04380811c8a0e3c1a08879048a08cc95d85f91332175437486d1005e3c6c76c81c90d2900be3748a4b2a3a00da016c5f10022020c040808511aa018c45983bb115a39141c7887904ba3b1c78b936b039243c2013c01b106e00bc0138099106e00bc1dd8035007a00841e088d513e600843f087b700fe020c0438081249e49dc4dc802d13d100f61dd803c807f537c4a592571a3900d601a803d8126258201ac0211419009e4098011010a009c93295e7133100be00d89090776256c01089fd14060044043808528b20292015c6830cf6283200fccc112c100460158087010600444fb89ed005e27442c287e710a6286401a801f10e600fc4b3804113c202e449d86e10df219e472f83c9007a42ec50492c5142101064fb8011010e27b401790c713a100fe1dd802a806b00444fb89ed0b3e2862017c01f10e604dc48d802f003e04c4439401f93ee00444f6807f0106021c04080850036246c00f81f903fa228c50c92770b3e1f943f387b91022214c1dd89671422495c1e094af250626fc4718999141202a40c582bd0ae2047c766401f802227dc4f6803513a2021c00f8de113c100d62b19274803f006c00f891a805f0f0c451401f8786228c002803c8023006c48d801f007e282401788a313ee2864011935f12761b8450881ab1432020c0438081010a19f401a947b137e0f240548011076e138475f403f8036246c01788a300fe00fc18381ab0782238c15e85bd250e3c1402893a0807f006c00f891a807b0f044714035810e020404287b5249d00be1e1802b8036246a00fc3bb12cd007600e801f005610e4167813d01620f041de8c18805700ac21c80a5106e20041e082cf012208cc00d804300c62ada015c01b005610e405288371002054400f83c5005e13cc01a806300f6102422240358872029441b88010782054436a82d0805f10e41e08c330056029441a904d078a0b3c56d8ab7007a) (ReplayFast.packedGroup 5 0x279401486bf173900a600080090872000c41b80171002157c05e9346802f000436a80090872000c00d8c3907760f046918b9f26be0d246cf8a390032001405c8d8122a601a2004c0010036157c03b8705001236ac61c83bb0786348c58a94df1b9209b46b7915109a220f441f870b0ff61abc00b86f70b9a1fe474840178abe273c9e180190b36167c9798d9e8013006c00b800916360f0c61f400980ee000400d8705002e09b42bf855f22a2438433e883d063e19144de870b0ef60f245fb84cf00560f0c61980090b3e00a4618402b84da2c3c5868c43160e00a66058461084a1ae200bc00100361c14005c2d300ed00260088c328003006c61e81b704da36bc0198d27002e01dc6e780091b8e008c2ec80010152014c9bb832d291247bc12682ab0562002c35f84891999002e2cd859f24f6368a000c0331a4e00240118dc7002e373c6d7826d1ae656c46d1800128464bcc3ef4009802e373c03b80331a4e09b46d7801b187a26b44d4919b059e0af42de89110466002c0048dc0802f00cc693801b187a005c6e380292335005e0198d270caa008ca6f802b002e00cc6938655004609b400094312866089c6e7402b8066349c32a80231b5e09b44088851002e00049af92f3199a373c01592f0802f36bc6b9826d1b4656c46e74001800216d42db8017035600e451d8e3280030064000834f0d9a1b2436789ad04da36bc00b81ab0fc61a0401c8a3b1c0a484c9be825f005a373c0378dc68003337400d8c3d002e06ac94380010331005e00d92688003138c6e7859b04da000427c80350062537c0db40019b8e09b46e7867d09c6166c00c86df0df221340008d27067220b42ed85d91b82552403b40019b9e371c136867d0b36006436f86f9109e138c1aa80170be255246e085db1016000200bcdcf1b8e09b433e859b00321b7c37c884d1026213c36786cb0d8e138c03b80170bb2532c40582ab199a0ecc139921b04ce0e7a00bcdcf0dbe01dc13689a91b82015c97e94af0bae23b4426884f10a210d4400882d1006202c385943b06760cf41c486b104760be400b403584da01dc6e7859b09e200d46e086dd0bce0f04267841109322e8c1e193ad163100d627c853b0a7a1b3c6e789ad0b3600f42658035007e31f48cd86cf0d96123201fd1a90d46512c18c83b325f208e201ec4f90d96138c03b826d2a36543432083c104e62e8c11c818b0786371c0188053163100d62cd8dcf04da01dc2c486cf006a1464278853d0a76126421485e7228a41b412f885f039e07c48098f271e0e40540b884ad0e1d00d69998cdd1a4e00ce00d8bf88063368c1b3957b1b8d00be1a78ade805b))) (q (ReplayFast.packedGroup 4 0x133c26883c9172617f45c84021802e00045cc8bab0ace04c4034400d802e002400d8001152a018c03b85df278e141c0d58307013e0154017800d09ea00dc023802d0242043c01d83eb07ca04a429880690092250200ec01700362a54004800100c601dc13693c7004630cc1ef90d5107e1fec00e850703560c1c04f8c2b00aa00bc0068d4b008d0076011801700362a54004800100c601dc1ef90d5107e1fec41a904d0bbe30cc13693c70042009c6188e5f0b3e1e1400983c9003a133c2fe8c2c8047006c00b8009000230fc1b583c100c600545d24017803600040048abd0afe0af4031951500ed002600d8023002e002461c83c316290026000801b0046005c2bf800908721a3c1558003106e204ca65826c804700040048439000620dc400801b0abe30fc6e4836b07824d1c05e8ba4802f00040048439000620dc40988010abe005c2ec9357268e1044119803100520e4401140298052000400d80090872000c41b8813002e157c36a883d0e1600aa018c0290012000421c8003106e20042af80170daa20f4385881300362a545b3802b985624e413640298012000421c8003106e20042af801726ae10449a385d90daa204c00d83bb06ae20b42718029152a2d9c00f80052b0d00a6004801700020f0421c8003106a413441b88130692) (q (ReplayFast.packedGroup 3 0x3c98083de801f20f438588370f9200043248005001a005c004800f0776007c68b8d212686025468d400f907a1c2c0008649000a003400d80230daa005c0048c33185a30dc83385e51856004c04a8c30800b003400b80050032006c00080230daa002400a88f718660f7c4e785a1003a31541d283cb11ca301c6188151001e004200ac017001200041dd801d1a3a018c00a401d802e001400c801b0002008c36a80090ab60da44e785a118aa19e41e484cf2bee42ec4a3802529be4eb40989597104d003600d800100461b5400b8009152a018c03b93c70bbe09b400e83c1173200345cb859f0042435462a8bcd0026) (ReplayFast.packedGroup 0 0x68001002e002c0028023001209b400d8017000210e403180070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35842 : (runProg 6 (evenMask 217) (s35842,get4 s35842 0) p35842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s35842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R Z7766 u28 28),(R u1 Z3 1)⟩,⟨(R Z779 u32 32),(R Z4687 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1694 65),(R (R Z5311 u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R (R Z5773 u112 112) u127 127),Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4059,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4867 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,(R Z5398 u112 112),Z1928,Z1928⟩,⟨Z2829,(R Z5864 u124 124),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),Z4278,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z4976 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R (R Z5492 u112 112) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7255 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z575 74),(R (R Z4479 u36 36) u100 100),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1386,Z5226,Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5668 u36 36) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3579,Z7611,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,Z7821,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4739 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5333 u112 112),Z1755,Z1755⟩,⟨Z2646,Z5791,Z2646,Z2646⟩⟩,⟨⟨Z289,(R Z4114 u124 124),Z289,Z289⟩,⟨(R u84 Z1018 84),(R (R Z4886 u112 112) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5414 u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2874 u120 120),(R Z6843 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4310 u127 127),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5005 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2207,(R (R Z5527 u36 36) u100 100),Z2207,Z2207⟩,⟨Z3373,(R Z7359 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z625,(R (R Z4499 u36 36) u100 100),Z625,Z625⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R (R Z5255 u36 36) u100 100) u120 120),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2407,(R (R (R Z5684 u36 36) u100 100) u120 120),Z2407,Z2407⟩,⟨Z3644,(R Z7648 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z4790,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1803,Z5363,Z1803,Z1803⟩,⟨Z2666,(R Z5819 u112 112),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z319 71),Z4216,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,Z4927,Z1064,Z1064⟩,⟨(R u71 Z2016 71),(R (R Z5446 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z487 74),(R Z4366 u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u121 Z1265 121),(R Z5048 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R Z5558 u127 127),Z2232,Z2232⟩,⟨Z3430,Z7483,Z3430,Z3430⟩⟩,⟨⟨(R u30 Z660 30),(R Z4548 u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5275 u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R (R Z5700 u36 36) u100 100) u124 124),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3692,Z7723,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3996,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z4839 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,(R Z5381 u127 127),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5836 u120 120) u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4246 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1090 30),Z4947,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5470 u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3031 57),(R Z6999 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,Z4407,Z525,Z525⟩,⟨Z1341,(R Z5205 u120 120),Z1341,Z1341⟩,⟨Z2254,(R (R Z5585 u120 120) u127 127),Z2254,Z2254⟩,⟨Z3501,Z7553,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4615 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R Z5294 u112 112),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z5753,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R Z7750 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3784,Z7780,(R u1 Z7 1)⟩,⟨(R u96 Z787 96),(R Z4715 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1701 65),Z5316,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),(R Z5777 u124 124),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1005 84),Z4871,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5402 u112 112) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2834,(R (R Z5869 u120 120) u124 124),Z2834,Z2834⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R Z4992 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5502 u127 127),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3328,Z7275,Z3328,Z3328⟩⟩,⟨⟨(R u74 Z583 74),(R (R (R Z4486 u36 36) u100 100) u112 112),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1391,Z5231,Z1391,Z1391⟩,⟨Z2332,(R (R Z5672 u36 36) u100 100),Z2332,Z2332⟩,⟨Z3608,Z7624,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,Z7832,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4748 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R Z5339 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2652,(R Z5796 u112 112),Z2652,Z2652⟩⟩,⟨⟨Z293,(R Z4119 u127 127),Z293,Z293⟩,⟨(R u84 Z1022 84),(R Z4892 u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1986 7),(R (R Z5419 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,(R Z6847 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4322 u36 36) u100 100),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u96 Z1210 96),(R Z5009 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2216,(R (R (R Z5531 u36 36) u100 100) u127 127),Z2216,Z2216⟩,⟨Z3380,Z7391,Z3380,Z3380⟩⟩,⟨⟨Z632,(R (R (R Z4505 u36 36) u100 100) u124 124),Z632,Z632⟩,⟨(R Z1473 u61 61),Z5260,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2413,(R (R (R Z5688 u36 36) u100 100) u112 112),Z2413,Z2413⟩,⟨Z3651,Z7680,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3880,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z899,Z4794,Z899,Z899⟩,⟨(R Z1814 u100 100),Z5368,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2677,Z5823,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z324 71),Z4224,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,Z4933,Z1073,Z1073⟩,⟨(R u71 Z2022 71),(R (R Z5450 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4378,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1274 121),(R (R Z5054 u120 120) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,(R Z5563 u120 120),Z2237,Z2237⟩,⟨Z3443,(R Z7502 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u74 Z683 74),Z4573,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1553,Z5281,Z1553,Z1553⟩,⟨Z2463,(R (R (R Z5704 u36 36) u100 100) u127 127),Z2463,Z2463⟩,⟨Z3708,Z7729,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z4843 u36 36) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1905,Z5386,Z1905,Z1905⟩,⟨Z2758,(R (R Z5841 u112 112) u124 124),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),(R Z4251 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z4952,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z5478 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7023,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,(R Z4416 u124 124),Z540,Z540⟩,⟨(R Z1365 u28 28),(R (R Z5210 u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u36 36),(R (R (R Z5656 u36 36) u100 100) u112 112),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),Z4635,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5298,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2548 121),Z5757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3750,(R Z7754 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z7793,(R u1 Z15 1)⟩,⟨(R u96 Z798 96),(R (R Z4723 u120 120) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨Z2623,(R Z5782 u127 127),Z2623,Z2623⟩⟩,⟨⟨Z247,Z4077,Z247,Z247⟩,⟨(R u84 Z1009 84),Z4878,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1954,(R Z5406 u124 124),Z1954,Z1954⟩,⟨Z2840,Z6761,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4301 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z1167 71),(R (R Z4996 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u74 Z2166 74),(R (R Z5507 u120 120) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3341,Z7292,Z3341,Z3341⟩⟩,⟨⟨(R u74 Z588 74),(R (R Z4490 u36 36) u100 100),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R u84 Z1422 84),(R (R Z5247 u36 36) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5676 u36 36) u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3612,Z7628,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,Z7843,(R u65 Z31 65)⟩,⟨Z859,Z4774,Z859,Z859⟩,⟨(R Z1764 u100 100),(R (R Z5355 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩⟩,⟨⟨Z297,Z4196,Z297,Z297⟩,⟨Z1044,(R (R Z4901 u120 120) u124 124),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5425,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6873,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z479 74),Z4337,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u96 Z1222 96),Z5023,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2221,Z5538,Z2221,Z2221⟩,⟨Z3386,Z7418,Z3386,Z3386⟩⟩,⟨⟨Z644,(R (R (R Z4512 u36 36) u100 100) u127 127),Z644,Z644⟩,⟨Z1490,(R Z5267 u127 127),Z1490,Z1490⟩,⟨Z2425,(R (R (R (R Z5692 u36 36) u100 100) u112 112) u127 127),Z2425,Z2425⟩,⟨Z3666,(R Z7692 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z4798 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,(R Z5372 u127 127),Z1871,Z1871⟩,⟨(R u84 Z2696 84),(R Z5827 u127 127),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4232,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z4938,Z1077,Z1077⟩,⟨Z2044,Z5454,Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6988,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z499,Z4387,Z499,Z499⟩,⟨(R u121 Z1280 121),(R (R Z5196 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,(R (R Z5569 u112 112) u120 120),Z2241,Z2241⟩,⟨Z3469,Z7520,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R Z4583 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),(R Z5285 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5712,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3716,(R Z7738 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4042 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z950 84),(R (R (R Z4847 u36 36) u100 100) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,(R Z5390 u112 112),Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R (R Z5850 u112 112) u120 120) u124 124),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4260,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4967 u36 36) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z5483,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7032,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4469 u36 36) u100 100),Z546,Z546⟩,⟨Z1372,Z5214,Z1372,Z1372⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5660 u36 36) u100 100) u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3546,(R Z7590 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R Z4651 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5302 u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2560,Z5764,Z2560,Z2560⟩,⟨Z3757,(R Z7758 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7808,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4731 u124 124) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u36 36),(R (R Z5328 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2640,(R (R Z5786 u120 120) u124 124),Z2640,Z2640⟩⟩,⟨⟨Z270,Z4099,Z270,Z270⟩,⟨(R u84 Z1014 84),(R Z4882 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1972 u110 110),(R Z5410 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2863,(R Z6808 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z427 65),(R Z4306 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R (R Z5523 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3355,(R Z7343 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z609,(R (R Z4495 u36 36) u100 100),Z609,Z609⟩,⟨(R u84 Z1428 84),(R (R (R Z5251 u36 36) u100 100) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2347 u125 125),(R (R (R Z5680 u36 36) u100 100) u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3633,Z7639,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7849,Z35⟩,⟨Z883,Z4779,Z883,Z883⟩,⟨(R Z1788 u36 36),(R (R Z5359 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,(R (R Z5815 u120 120) u127 127),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4207 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z4922,Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5430 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6883,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4362 u124 124),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u57 Z1242 57),Z5043,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z5551,Z2225,Z2225⟩,⟨Z3424,(R Z7449 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z650,Z4539,Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),Z5271,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R (R Z5696 u36 36) u100 100) u124 124),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3675,(R Z7696 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z4820,Z909,Z909⟩,⟨Z1894,Z5376,Z1894,Z1894⟩,⟨Z2735,(R Z5832 u120 120),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4241 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z4943,Z1082,Z1082⟩,⟨(R Z2056 u36 36),(R Z5463 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3021 57),(R Z6995 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z517,(R Z4396 u112 112),Z517,Z517⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5201 u112 112),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2246,(R Z5578 u120 120),Z2246,Z2246⟩,⟨Z3475,(R Z7529 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R Z4594 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1582 96),(R Z5289 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2512 57),Z5728,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,(R Z7743 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4054,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z4862,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1922,(R Z5394 u120 120),Z1922,Z1922⟩,⟨Z2825,(R Z5858 u124 124),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4269,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z4972 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5487 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7205 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4474 u36 36) u100 100),Z564,Z564⟩,⟨Z1379,(R Z5221 u127 127),Z1379,Z1379⟩,⟨Z2295,(R (R Z5664 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3568,(R Z7594 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4670 u112 112) u127 127),Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5307 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5769 u112 112),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3761,(R Z7762 u28 28),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7767 u28 28),(R u1 Z4 1)⟩,⟨Z780,(R Z4691 u127 127),Z780,Z780⟩,⟨(R u65 Z1695 65),(R (R Z5312 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z5774,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z4868,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,(R Z5399 u112 112),Z1931,Z1931⟩,⟨Z2830,(R (R Z5866 u120 120) u124 124),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z369 71),Z4279,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z4977 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,(R (R Z5493 u112 112) u127 127),Z2131,Z2131⟩,⟨Z3318,(R Z7256 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z576 74),(R (R Z4482 u36 36) u100 100),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1388,(R Z5228 u112 112),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5669 u36 36) u100 100) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3591,Z7616,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,Z7825,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4740,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5335,Z1756,Z1756⟩,⟨Z2647,Z5792,Z2647,Z2647⟩⟩,⟨⟨Z290,(R Z4115 u124 124),Z290,Z290⟩,⟨(R u84 Z1019 84),(R (R Z4888 u112 112) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1977,(R (R Z5415 u120 120) u124 124),Z1977,Z1977⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6844 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4311 u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1205 u20 20),Z5006,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,(R (R Z5528 u36 36) u100 100),Z2210,Z2210⟩,⟨Z3375,(R Z7360 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z628,(R (R Z4500 u36 36) u100 100),Z628,Z628⟩,⟨Z1447,(R (R (R Z5256 u36 36) u100 100) u124 124),Z1447,Z1447⟩,⟨Z2409,(R (R (R Z5685 u36 36) u100 100) u124 124),Z2409,Z2409⟩,⟨Z3645,(R Z7649 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z4791,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,Z5364,Z1805,Z1805⟩,⟨Z2667,(R (R Z5820 u112 112) u120 120),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),Z4221,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,Z4928,Z1067,Z1067⟩,⟨(R u71 Z2018 71),(R (R (R Z5447 u36 36) u100 100) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6957,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4367 u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 Z1268 121),(R Z5050 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z5559 u112 112),Z2233,Z2233⟩,⟨Z3433,Z7488,Z3433,Z3433⟩⟩,⟨⟨(R u30 Z666 30),(R Z4551 u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5276 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2453 u127 127),(R (R (R Z5701 u36 36) u100 100) u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3694,Z7725,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4002 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4840 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,Z5382,Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5837 u124 124) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4247 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z4949 u120 120),Z1103,Z1103⟩,⟨Z2083,(R Z5471 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7000 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z529,Z4408,Z529,Z529⟩,⟨Z1358,(R Z5206 u124 124),Z1358,Z1358⟩,⟨Z2255,(R (R Z5653 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3503,Z7557,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4618 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),(R (R Z5295 u112 112) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R Z5754 u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R Z7751 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,Z7783,(R u1 Z11 1)⟩,⟨(R u96 Z790 96),(R Z4716 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1703 65),Z5318,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5778 u127 127),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4074 u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1006 84),(R Z4875 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5403,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,(R (R Z5871 u124 124) u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z4993 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5503 u120 120),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3335,Z7283,Z3335,Z3335⟩⟩,⟨⟨(R u74 Z584 74),(R (R (R Z4487 u36 36) u100 100) u112 112),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1392,(R Z5232 u120 120),Z1392,Z1392⟩,⟨Z2334,(R (R (R Z5673 u36 36) u100 100) u112 112),Z2334,Z2334⟩,⟨Z3609,Z7625,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7835,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4768,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R (R Z5352 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,(R Z5797 u112 112),Z2655,Z2655⟩⟩,⟨⟨Z294,(R Z4120 u127 127),Z294,Z294⟩,⟨Z1023,(R Z4893 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5420,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6862,Z2888,Z2888⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4323 u36 36) u100 100),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5011 u127 127),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2217,Z5532,Z2217,Z2217⟩,⟨Z3382,Z7392,Z3382,Z3382⟩⟩,⟨⟨Z635,(R (R (R Z4506 u36 36) u100 100) u124 124),Z635,Z635⟩,⟨Z1484,Z5264,Z1484,Z1484⟩,⟨Z2415,(R (R (R Z5689 u36 36) u100 100) u112 112),Z2415,Z2415⟩,⟨Z3661,Z7686,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z4795,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1815 u100 100),Z5369,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z5824,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4227 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,(R Z4934 u120 120),Z1074,Z1074⟩,⟨(R u71 Z2023 71),(R (R (R Z5451 u36 36) u100 100) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6978,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4379,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 Z1276 121),(R (R Z5055 u120 120) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R Z5564 u124 124),Z2238,Z2238⟩,⟨Z3445,Z7508,Z3445,Z3445⟩⟩,⟨⟨(R u74 Z689 74),Z4575,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1566,(R Z5282 u120 120),Z1566,Z1566⟩,⟨Z2472,(R (R (R (R Z5705 u36 36) u100 100) u120 120) u124 124),Z2472,Z2472⟩,⟨Z3710,Z7732,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z4844 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,(R Z5387 u120 120),Z1908,Z1908⟩,⟨Z2761,(R (R Z5842 u112 112) u127 127),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z4254,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R (R Z4954 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2097 57),(R Z5480 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),Z7027,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z541,(R Z4418 u127 127),Z541,Z541⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨Z2272,(R (R Z5657 u36 36) u100 100),Z2272,Z2272⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R Z4642 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5299,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2550 121),(R Z5758 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3753,(R Z7755 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z7798,(R u1 Z16 1)⟩,⟨(R u96 Z801 96),(R (R Z4724 u120 120) u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1729,(R Z5324 u120 120),Z1729,Z1729⟩,⟨Z2632,(R Z5783 u120 120),Z2632,Z2632⟩⟩,⟨⟨Z267,Z4079,Z267,Z267⟩,⟨(R u84 Z1010 84),Z4879,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,(R Z5407 u127 127),Z1957,Z1957⟩,⟨Z2843,(R Z6783 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4302 u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u71 Z1169 71),(R (R Z4997 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u74 Z2171 74),(R (R Z5508 u124 124) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3351,(R Z7297 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z590,(R (R Z4491 u36 36) u100 100),Z590,Z590⟩,⟨Z1423,(R (R Z5248 u36 36) u100 100),Z1423,Z1423⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5677 u36 36) u100 100) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3613,Z7632,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7844,(R u65 Z32 65)⟩,⟨Z864,Z4776,Z864,Z864⟩,⟨Z1765,(R (R (R Z5356 u36 36) u100 100) u112 112),Z1765,Z1765⟩,⟨Z2659,(R Z5806 u127 127),Z2659,Z2659⟩⟩,⟨⟨Z298,Z4199,Z298,Z298⟩,⟨Z1046,(R (R Z4902 u120 120) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6877,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z480 74),Z4347,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5025,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2222,(R Z5544 u112 112),Z2222,Z2222⟩,⟨Z3388,(R Z7424 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z646,Z4531,Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),Z5268,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2426,(R (R Z5693 u36 36) u100 100),Z2426,Z2426⟩,⟨Z3670,(R Z7693 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z4803,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,Z5373,Z1879,Z1879⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z5829 u120 120),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),Z4237,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1078 30),(R (R Z4940 u36 36) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2052 u36 36),Z5455,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨Z503,Z4390,Z503,Z503⟩,⟨Z1282,Z5197,Z1282,Z1282⟩,⟨Z2242,(R (R Z5571 u112 112) u127 127),Z2242,Z2242⟩,⟨Z3470,(R Z7522 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R Z4586 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z5286,Z1579,Z1579⟩,⟨(R (R Z2480 u46 46) u64 64),Z5713,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3718,(R Z7739 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4043 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R (R (R Z4848 u36 36) u100 100) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1919,Z5391,Z1919,Z1919⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R (R Z5851 u112 112) u120 120) u127 127),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4266 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4968,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5484,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7036,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4470 u36 36) u100 100),Z551,Z551⟩,⟨Z1373,Z5216,Z1373,Z1373⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R (R Z5661 u36 36) u100 100) u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3547,(R Z7591 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5304 u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2570,(R Z5765 u120 120),Z2570,Z2570⟩,⟨Z3758,(R Z7759 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,Z7812,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z4732 u124 124) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5329,Z1743,Z1743⟩,⟨Z2642,(R (R Z5787 u120 120) u127 127),Z2642,Z2642⟩⟩,⟨⟨Z271,Z4105,Z271,Z271⟩,⟨(R u84 Z1015 84),(R Z4883 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1973 u118 118),(R Z5411 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2864,Z6815,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z428 65),(R Z4307 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R (R Z5524 u36 36) u100 100),Z2194,Z2194⟩,⟨Z3357,(R Z7356 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z620,(R (R Z4496 u36 36) u100 100),Z620,Z620⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5252 u36 36) u100 100),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2401,(R (R Z5681 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3635,Z7641,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7851,(R u1 Z36 1)⟩,⟨Z884,Z4780,Z884,Z884⟩,⟨(R Z1790 u36 36),(R (R (R Z5360 u36 36) u100 100) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2663,(R (R Z5816 u124 124) u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4208 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z4923,Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R (R Z5443 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4363 u124 124),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u57 Z1244 57),(R Z5044 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2226,(R Z5552 u112 112),Z2226,Z2226⟩,⟨Z3425,(R Z7450 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z651,(R Z4544 u120 120),Z651,Z651⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5272,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2449 u112 112),(R (R (R Z5697 u36 36) u100 100) u127 127),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3689,Z7714,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,⟨Z910,(R Z4823 u120 120),Z910,Z910⟩,⟨Z1895,Z5378,Z1895,Z1895⟩,⟨Z2738,(R Z5833 u124 124),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z333 71),(R Z4242 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1084 30),Z4944,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5466 u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3022 57),(R Z6996 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z518,Z4399,Z518,Z518⟩,⟨(R u74 Z1322 74),Z5202,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2248,(R Z5581 u120 120),Z2248,Z2248⟩,⟨Z3491,(R Z7530 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),Z4602,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1584 96),(R Z5290 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2518 57),(R Z5729 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3727,(R Z7744 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4055,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),Z4863,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1923,(R Z5395 u124 124),Z1923,Z1923⟩,⟨Z2826,(R Z5859 u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),Z4271,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z4973,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R Z5489 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7217 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4476 u36 36) u100 100),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1381,(R (R Z5223 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2306,(R (R (R Z5665 u36 36) u100 100) u112 112),Z2306,Z2306⟩,⟨Z3570,(R Z7595 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z765,(R (R Z4671 u112 112) u127 127),Z765,Z765⟩,⟨(R u1 Z1672 1),(R Z5308 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5770 u112 112),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3762,(R Z7763 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7768 u28 28),(R u1 Z5 1)⟩,⟨(R Z782 u32 32),(R Z4702 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1698 65),Z5313,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5775,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4065,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),(R Z4869 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1937,(R (R Z5400 u112 112) u120 120),Z1937,Z1937⟩,⟨Z2832,(R (R Z5867 u120 120) u127 127),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z370 71),Z4282,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z4978 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5497 u124 124),Z2136,Z2136⟩,⟨Z3319,Z7262,Z3319,Z3319⟩⟩,⟨⟨Z577,(R (R Z4484 u36 36) u100 100),Z577,Z577⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5670 u36 36) u100 100) u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3594,Z7617,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z7827,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4746,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R Z5337 u120 120),Z1757,Z1757⟩,⟨Z2649,(R Z5793 u120 120),Z2649,Z2649⟩⟩,⟨⟨Z291,(R Z4117 u127 127),Z291,Z291⟩,⟨(R u84 Z1020 84),Z4889,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1981 7),(R (R Z5416 u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6845 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z470 74),Z4316,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5007,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2212,(R (R (R Z5529 u36 36) u100 100) u120 120),Z2212,Z2212⟩,⟨Z3376,(R Z7361 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z629,(R (R (R Z4502 u36 36) u100 100) u120 120),Z629,Z629⟩,⟨(R u30 Z1450 30),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2411,(R (R (R Z5686 u36 36) u100 100) u127 127),Z2411,Z2411⟩,⟨Z3647,(R Z7650 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,(R Z4792 u112 112),Z895,Z895⟩,⟨Z1808,Z5365,Z1808,Z1808⟩,⟨Z2668,(R (R Z5821 u112 112) u124 124),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z4222,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,Z4931,Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R (R Z5448 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6961 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4374 u36 36) u100 100),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 Z1270 121),(R Z5052 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z5560,Z2234,Z2234⟩,⟨Z3439,(R Z7491 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u74 Z679 74),Z4554,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5277,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2459,(R (R (R Z5702 u36 36) u100 100) u120 120),Z2459,Z2459⟩,⟨Z3696,Z7727,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4004 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z4841 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z5383 u112 112),Z1902,Z1902⟩,⟨(R Z2745 u61 61),(R Z5838 u112 112),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4248 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z4950 u124 124),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z5472 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7005,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R Z4412 u120 120),Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5207 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,(R (R Z5654 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3505,Z7561,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),Z4630,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5296 u112 112) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 Z2544 121),Z5755,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,(R Z7752 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,Z7787,(R u1 Z12 1)⟩,⟨Z795,(R Z4719 u127 127),Z795,Z795⟩,⟨(R u65 Z1704 65),Z5319,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5779,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4075 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4876 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5404,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2838,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),Z4297,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R (R Z4994 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5504 u124 124),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3337,Z7286,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z585 74),(R (R (R Z4488 u36 36) u100 100) u112 112),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1393,(R Z5233 u124 124),Z1393,Z1393⟩,⟨Z2336,(R (R Z5674 u36 36) u100 100),Z2336,Z2336⟩,⟨Z3610,Z7626,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z7836,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4770,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),(R (R Z5353 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,(R (R Z5799 u112 112) u120 120),Z2656,Z2656⟩⟩,⟨⟨Z295,Z4191,Z295,Z295⟩,⟨Z1032,(R Z4899 u124 124),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5421,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z6866,Z2897,Z2897⟩⟩,⟨⟨(R u74 Z477 74),Z4325,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5015,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2219,Z5534,Z2219,Z2219⟩,⟨Z3384,(R Z7401 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z638,(R (R (R Z4508 u36 36) u100 100) u124 124),Z638,Z638⟩,⟨Z1485,(R Z5265 u120 120),Z1485,Z1485⟩,⟨Z2418,(R (R (R (R Z5690 u36 36) u100 100) u112 112) u120 120),Z2418,Z2418⟩,⟨Z3663,Z7687,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R Z4796 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1816 u100 100),(R Z5370 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z5825 u120 120),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4228 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R Z4935 u124 124),Z1075,Z1075⟩,⟨Z2024,(R (R (R Z5452 u36 36) u100 100) u124 124),Z2024,Z2024⟩,⟨(R u121 Z2962 121),Z6979,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,Z4383,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5193,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,(R Z5565 u127 127),Z2239,Z2239⟩,⟨Z3446,Z7510,Z3446,Z3446⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4578 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1571,(R Z5283 u124 124),Z1571,Z1571⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R (R Z5706 u36 36) u100 100) u120 120) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3712,(R Z7736 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨(R u84 Z947 84),(R (R Z4845 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1909,(R Z5388 u124 124),Z1909,Z1909⟩,⟨Z2764,(R (R Z5846 u112 112) u127 127),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),Z4258,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4957,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R Z5481 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7029,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z543,(R Z4419 u127 127),Z543,Z543⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5658 u36 36) u100 100),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3524,(R Z7588 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4643 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5300 u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 Z2551 121),(R Z5761 u112 112),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3754,(R Z7756 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,Z7803,(R u1 Z17 1)⟩,⟨(R Z806 u112 112),(R (R Z4727 u120 120) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1734 u36 36),(R Z5325 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2634,(R Z5784 u124 124),Z2634,Z2634⟩⟩,⟨⟨Z268,Z4086,Z268,Z268⟩,⟨(R u84 Z1011 84),(R Z4880 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1963,Z5408,Z1963,Z1963⟩,⟨Z2848,(R Z6796 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4303 u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u71 Z1171 71),(R (R Z4998 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u74 Z2177 74),(R (R Z5521 u36 36) u100 100),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z597,(R (R Z4492 u36 36) u100 100),Z597,Z597⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5249 u36 36) u100 100),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5678 u36 36) u100 100) u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3620,(R Z7633 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7846,(R u65 Z33 65)⟩,⟨Z871,(R Z4777 u112 112),Z871,Z871⟩,⟨Z1779,(R (R Z5357 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2660,(R Z5810 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),Z4200,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R (R Z4903 u124 124) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z5427,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6878,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z481 74),Z4353,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1235,(R Z5028 u127 127),Z1235,Z1235⟩,⟨Z2223,Z5547,Z2223,Z2223⟩,⟨Z3390,Z7439,Z3390,Z3390⟩⟩,⟨⟨Z647,Z4532,Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),Z5269,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2438,(R (R Z5694 u36 36) u100 100),Z2438,Z2438⟩,⟨Z3671,(R Z7694 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z3927 u36 36) u100 100),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z906 84),(R Z4811 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5374,Z1885,Z1885⟩,⟨Z2719,(R Z5830 u124 124),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z4239,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z4941,Z1079,Z1079⟩,⟨(R Z2053 u36 36),Z5460,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3019 57),(R Z6992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,Z4391,Z514,Z514⟩,⟨Z1288,Z5198,Z1288,Z1288⟩,⟨Z2243,Z5572,Z2243,Z2243⟩,⟨Z3471,(R Z7527 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4588 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1580 96),Z5287,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2507,(R Z5714 u120 120),Z2507,Z2507⟩,⟨Z3719,(R Z7740 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4046 u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z958,Z4860,Z958,Z958⟩,⟨Z1920,Z5392,Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z5852 u112 112) u124 124) u127 127),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4267 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z4969,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z5485 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7178 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z553,(R (R Z4471 u36 36) u100 100),Z553,Z553⟩,⟨Z1375,(R Z5219 u120 120),Z1375,Z1375⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z5662 u36 36) u100 100) u127 127),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3550,(R Z7592 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4666 u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R Z5305 u124 124),Z1659,Z1659⟩,⟨Z2576,(R Z5766 u124 124),Z2576,Z2576⟩,⟨Z3759,(R Z7760 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,Z7813,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4734,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5330,Z1744,Z1744⟩,⟨Z2644,(R (R Z5788 u124 124) u127 127),Z2644,Z2644⟩⟩,⟨⟨Z287,Z4106,Z287,Z287⟩,⟨(R u84 Z1016 84),(R Z4884 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5412 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6817,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5003,Z1177,Z1177⟩,⟨Z2198,(R (R (R Z5525 u36 36) u100 100) u112 112),Z2198,Z2198⟩,⟨Z3359,(R Z7357 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z621,(R (R Z4497 u36 36) u100 100),Z621,Z621⟩,⟨(R u96 Z1432 96),(R (R Z5253 u36 36) u100 100),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2402,(R (R Z5682 u36 36) u100 100),Z2402,Z2402⟩,⟨Z3641,(R Z7646 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7852,(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z4782 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,(R (R (R Z5361 u36 36) u100 100) u124 124),Z1791,Z1791⟩,⟨Z2664,(R Z5817 u112 112),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z317 7),Z4211,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,(R (R Z4925 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u71 Z2012 71),(R (R Z5444 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),(R Z6922 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4364 u124 124),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u57 Z1245 57),(R Z5045 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2228,Z5553,Z2228,Z2228⟩,⟨Z3427,(R Z7451 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4546 u124 124),Z652,Z652⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5273,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z5698 u36 36) u100 100),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3690,Z7716,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z4824 u124 124),Z915,Z915⟩,⟨Z1897,(R Z5379 u120 120),Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5834 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4243 u120 120),Z334,Z334⟩,⟨(R u30 Z1087 30),(R Z4945 u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2078 u100 100) u112 112),Z5467,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3029 57),(R Z6997 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,Z4400,Z519,Z519⟩,⟨(R u74 Z1328 74),Z5203,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2249,(R Z5582 u124 124),Z2249,Z2249⟩,⟨Z3498,Z7545,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z4607,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1585 96),(R Z5291 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2535 121),(R Z5733 u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,(R Z7746 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4056,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),Z4864,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,(R Z5396 u127 127),Z1924,Z1924⟩,⟨Z2827,(R (R Z5861 u120 120) u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z366 71),Z4272,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z4974,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z5490 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7253 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4477 u36 36) u100 100),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1384,Z5224,Z1384,Z1384⟩,⟨Z2310,(R (R Z5666 u36 36) u100 100),Z2310,Z2310⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z771,Z4679,Z771,Z771⟩,⟨(R u65 Z1689 65),(R Z5309 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5771 u112 112) u120 120),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3763,(R Z7764 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7778,(R u1 Z6 1)⟩,⟨(R Z783 u32 32),(R Z4714 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5315 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5776 u120 120),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4066,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z4870,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5401 u112 112) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2833,(R (R Z5868 u124 124) u127 127),Z2833,Z2833⟩⟩,⟨⟨Z386,Z4283,Z386,Z386⟩,⟨(R u7 Z1148 7),(R (R Z4991 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5498 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,Z7267,Z3326,Z3326⟩⟩,⟨⟨Z579,(R (R (R Z4485 u36 36) u100 100) u112 112),Z579,Z579⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R (R (R Z5671 u36 36) u100 100) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3598,Z7622,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z7828,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4747,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z5338 u124 124),Z1758,Z1758⟩,⟨Z2651,(R Z5794 u124 124),Z2651,Z2651⟩⟩,⟨⟨Z292,(R Z4118 u127 127),Z292,Z292⟩,⟨(R u84 Z1021 84),Z4890,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1984 7),(R (R Z5417 u124 124) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u127 127),(R Z6846 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4321 u36 36) u100 100),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u84 Z1209 84),Z5008,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2214,(R (R (R Z5530 u36 36) u100 100) u124 124),Z2214,Z2214⟩,⟨Z3378,Z7372,Z3378,Z3378⟩⟩,⟨⟨Z631,(R (R (R Z4504 u36 36) u100 100) u120 120),Z631,Z631⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨Z2412,(R (R (R Z5687 u36 36) u100 100) u112 112),Z2412,Z2412⟩,⟨Z3649,Z7671,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,Z4793,Z897,Z897⟩,⟨(R Z1813 u100 100),(R Z5366 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2671,(R (R Z5822 u112 112) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,Z4932,Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R (R Z5449 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4376 u36 36) u100 100),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u121 Z1271 121),(R Z5053 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z5562,Z2236,Z2236⟩,⟨Z3441,Z7500,Z3441,Z3441⟩⟩,⟨⟨Z680,(R Z4562 u112 112),Z680,Z680⟩,⟨(R (R u30 Z1521 30) u32 32),Z5279,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2461,(R (R (R Z5703 u36 36) u100 100) u124 124),Z2461,Z2461⟩,⟨Z3707,Z7728,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R (R Z4842 u36 36) u100 100) u112 112),Z943,Z943⟩,⟨Z1903,Z5384,Z1903,Z1903⟩,⟨Z2757,(R (R Z5840 u112 112) u120 120),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),(R Z4250 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z4951 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5474 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z7020,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z538,(R Z4415 u124 124),Z538,Z538⟩,⟨(R Z1364 u28 28),Z5208,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R (R Z5655 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3517,Z7563,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),Z4634,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1640 96),(R (R Z5297 u112 112) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2547 121),Z5756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R Z7753 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,Z7790,(R u1 Z14 1)⟩,⟨(R u96 Z796 96),(R (R Z4722 u120 120) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1706,(R Z5320 u112 112),Z1706,Z1706⟩,⟨Z2613,(R Z5780 u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4076 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z4877,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R Z5405 u120 120),Z1951,Z1951⟩,⟨Z2839,(R Z6754 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4299,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u71 Z1165 71),(R (R (R Z4995 u36 36) u100 100) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z5505 u127 127),Z2164,Z2164⟩,⟨Z3339,Z7287,Z3339,Z3339⟩⟩,⟨⟨(R u74 Z587 74),(R (R Z4489 u36 36) u100 100),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u96 Z1421 96),(R Z5234 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2339,(R (R Z5675 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3611,Z7627,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7842,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z4772 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),(R (R Z5354 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,(R (R Z5800 u112 112) u124 124),Z2657,Z2657⟩⟩,⟨⟨Z296,Z4192,Z296,Z296⟩,⟨Z1038,(R Z4900 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z5424 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6868,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z478 74),Z4334,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u84 Z1220 84),Z5017,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2220,Z5537,Z2220,Z2220⟩,⟨Z3385,(R Z7413 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z641,(R (R (R Z4510 u36 36) u100 100) u127 127),Z641,Z641⟩,⟨Z1487,(R Z5266 u124 124),Z1487,Z1487⟩,⟨Z2423,(R (R (R (R Z5691 u36 36) u100 100) u112 112) u124 124),Z2423,Z2423⟩,⟨Z3665,(R Z7688 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3883,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z903 84),(R Z4797 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1817,(R Z5371 u124 124),Z1817,Z1817⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z5826 u124 124),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z327 71),Z4231,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R Z4936 u127 127),Z1076,Z1076⟩,⟨Z2030,(R (R (R Z5453 u36 36) u100 100) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6980,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z497,Z4386,Z497,Z497⟩,⟨(R u121 Z1279 121),Z5194,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z5566 u112 112),Z2240,Z2240⟩,⟨Z3447,Z7518,Z3447,Z3447⟩⟩,⟨⟨Z705,(R Z4582 u124 124),Z705,Z705⟩,⟨Z1572,(R Z5284 u127 127),Z1572,Z1572⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R (R Z5707 u36 36) u100 100) u124 124) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3713,(R Z7737 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4034,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R (R Z4846 u36 36) u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z5389 u127 127),Z1911,Z1911⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z5847 u112 112) u120 120),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4259,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4965 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z5482,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7031,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4420 u127 127),Z545,Z545⟩,⟨Z1370,Z5213,Z1370,Z1370⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z5659 u36 36) u100 100),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3545,(R Z7589 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R Z4646 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5301 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2556,Z5762,Z2556,Z2556⟩,⟨Z3756,(R Z7757 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7806,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4730 u124 124) u127 127),Z811,Z811⟩,⟨(R Z1735 u36 36),(R Z5326 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2635,(R Z5785 u127 127),Z2635,Z2635⟩⟩,⟨⟨Z269,Z4097,Z269,Z269⟩,⟨(R u84 Z1012 84),(R Z4881 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5409 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2849,Z6805,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z424 65),(R Z4304 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z4999 u36 36) u100 100) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5522 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3353,(R Z7333 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R Z4494 u36 36) u100 100),Z599,Z599⟩,⟨(R u96 Z1426 96),(R (R Z5250 u36 36) u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5679 u36 36) u100 100) u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3632,Z7638,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7848,(R u65 Z34 65)⟩,⟨Z882,Z4778,Z882,Z882⟩,⟨(R Z1787 u36 36),(R (R Z5358 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,(R (R Z5814 u120 120) u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4206 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,Z4921,Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R Z5428 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6880,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z482 74),Z4355,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u57 Z1239 57),(R Z5036 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z5548 u120 120),Z2224,Z2224⟩,⟨Z3422,(R Z7444 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z649,Z4533,Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5270 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2440,(R (R (R Z5695 u36 36) u100 100) u120 120),Z2440,Z2440⟩,⟨Z3672,(R Z7695 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3982,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z908,(R (R Z4814 u36 36) u100 100),Z908,Z908⟩,⟨Z1893,(R Z5375 u112 112),Z1893,Z1893⟩,⟨Z2731,(R Z5831 u127 127),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),Z4240,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1081 30),Z4942,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2055 u36 36),(R Z5461 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,Z4392,Z515,Z515⟩,⟨(R u30 Z1293 30),Z5200,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2245,(R Z5574 u120 120),Z2245,Z2245⟩,⟨Z3472,(R Z7528 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z4590,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1581 96),Z5288,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2509 57),(R Z5715 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,(R Z7742 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4053,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z969,(R Z4861 u112 112),Z969,Z969⟩,⟨Z1921,Z5393,Z1921,Z1921⟩,⟨(R Z2771 u125 125),(R Z5856 u127 127),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4268 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z4970,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5486 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R Z7192 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z555,(R (R Z4472 u36 36) u100 100),Z555,Z555⟩,⟨Z1378,(R Z5220 u124 124),Z1378,Z1378⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z5663 u36 36) u100 100),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3564,(R Z7593 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4667 u112 112) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5306 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5768 u112 112),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3760,(R Z7761 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7817,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4737,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5331,Z1746,Z1746⟩,⟨Z2645,Z5790,Z2645,Z2645⟩⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,⟨(R u84 Z1017 84),(R Z4885 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5413 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6839 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4309 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5004,Z1182,Z1182⟩,⟨Z2204,(R (R Z5526 u36 36) u100 100),Z2204,Z2204⟩,⟨Z3372,(R Z7358 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z623,(R (R Z4498 u36 36) u100 100),Z623,Z623⟩,⟨(R u84 Z1434 84),(R (R Z5254 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R (R Z5683 u36 36) u100 100),Z2404,Z2404⟩,⟨Z3642,(R Z7647 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z4787 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1802,(R (R (R Z5362 u36 36) u100 100) u127 127),Z1802,Z1802⟩,⟨Z2665,(R Z5818 u112 112),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z4215,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1060,Z4926,Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R (R Z5445 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4365 u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u57 Z1248 57),(R Z5046 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z5555,Z2230,Z2230⟩,⟨Z3428,(R Z7452 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4547 u124 124),Z654,Z654⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5274 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R (R Z5699 u36 36) u100 100) u120 120),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3691,Z7719,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3994,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z4838 u36 36) u100 100),Z917,Z917⟩,⟨Z1898,(R Z5380 u124 124),Z1898,Z1898⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5835 u120 120) u124 124),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4244 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z4946,Z1088,Z1088⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5469,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3030 57),(R Z6998 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z522,Z4406,Z522,Z522⟩,⟨(R (R Z1336 u94 94) u122 122),Z5204,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2252,(R (R Z5584 u120 120) u124 124),Z2252,Z2252⟩,⟨Z3500,Z7548,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4614 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z5292 u112 112),Z1590,Z1590⟩,⟨(R u121 Z2538 121),(R Z5746 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,(R Z7747 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,⟨(R u84 Z1000 84),(R Z4865 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1925,(R Z5397 u112 112),Z1925,Z1925⟩,⟨Z2828,(R (R Z5862 u124 124) u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z367 71),Z4275,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z4975,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z5491 u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7254 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z574 74),(R (R Z4478 u36 36) u100 100),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1385,Z5225,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5667 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3575,Z7610,Z3575,Z3575⟩⟩,⟨⟨Z776,(R Z4683 u120 120),Z776,Z776⟩,⟨(R u65 Z1692 65),(R (R Z5310 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R (R Z5772 u112 112) u124 124),Z2589,Z2589⟩,⟨Z3775,(R Z7765 u28 28),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35842 ok35842)
