import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s40376 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 7453232293481722200100) (lf 90117)) (node (lf 10847144907794593103878) (lf 12483035194) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3375481) (lf 7969903258232626429990) (lf 112711552966797)) (node (lf 16174817457) (lf 9150404810258172526636) (lf 16174817457) (lf 16174817457)) (node (lf 112713566560397) (lf 1103469879031496716) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175161575) (lf 7674728317161321299980) (lf 16175161575) (lf 16175161575))) (node (node (lf 14429905047) (lf 94568469331996) (lf 8560181064089500958776) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1053941275965521972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 1103509465208782916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 6789095455934860443670) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521223348365) (lf 8043744272225569259548) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 7822338327135587500096) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 6789149491433807593480) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7969741122048971030554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3375445) (lf 8191183121224739258404) (lf 1597603)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973270597) (lf 1026938369496318038) (lf 5973270597) (lf 5973270597)) (node (lf 16577781959) (lf 7305604284502109274124) (lf 16577781959) (lf 16577781959))) (node (node (lf 1712305) (lf 12885426187) (lf 7453367404769078444074) (lf 1712305)) (node (lf 6863008549520194945170) (lf 954857685445673004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376005711) (lf 1103509461987557396) (lf 6376005711) (lf 6376005711)) (node (lf 16174948529) (lf 6789095454835348815892) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416360585) (lf 6862963500321660567580) (lf 7969885257028256448574) (lf 12416360585)) (node (lf 12953526455) (lf 864791190456238134) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881943) (lf 6272523563778688778248) (lf 122610110881943) (lf 122610110881943)) (node (lf 991345) (lf 7453232285785140805654) (lf 991345) (lf 991345))) (node (node (lf 4228112407) (lf 8634112140179386712092) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 9150539929242110165056) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 7453277314084833198088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7453376403172240179226) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8560226089090658467876) (lf 11074117765)) (node (lf 97318390292645) (lf 128657222615126) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973352457) (lf 1035953265466703968) (lf 5973352457) (lf 5973352457)) (node (lf 132506789404901) (lf 7305649320498383061004) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 1026919677798285323) (lf 7969822198936891752496) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7084369478396991160372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948557) (lf 1103475378200330276) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 7969714097152671875092) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 7896026204447548293148) (lf 8560226106682844512324) (lf 50031738724379)) (node (lf 103916399648939) (lf 8412679167994082541622) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 5903633718300100444168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 7305766419586253045782) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 128654404042796) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1053947873035288640) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 7453250305681208459296) (lf 3260721) (lf 3260721)))) (node (node (node (lf 614411) (lf 3359083) (lf 7674674288259443916838) (lf 614411)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 128657491853515) (lf 1103464381204840456) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726091) (lf 7305703363693911605260) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 981901273039798283) (lf 7969930285327948841008) (lf 14295408773)) (node (lf 105015777091763) (lf 8486367063997741006900) (lf 105015777091763) (lf 105015777091763)) (node (lf 8043744303020015894674) (lf 1103489672657010736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 7674674278363839266836) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 9150449837458353291292) (lf 8560262142076933308496) (lf 18143888236565)) (node (lf 12953559221) (lf 7896071256936496496698) (lf 12953559221) (lf 12953559221)) (node (lf 136354006221012) (lf 7231844327605877866504) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244303) (lf 6789122479731647971354) (lf 3244303) (lf 3244303))) (node (node (lf 10773132750418740527108) (lf 105565330604086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6778560517) (lf 963882476886474828) (lf 6778560517) (lf 6778560517)) (node (lf 1603338648727339076) (lf 8560226073697495678984) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473723) (lf 7969876233336327274528) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 7969759141945038684196) (lf 155659)) (node (lf 12215181474) (lf 131953878499386) (lf 12215181474) (lf 12215181474)) (node (lf 6912860231) (lf 1080980466318442580) (lf 6912860231) (lf 6912860231)) (node (lf 13208400238163494748198) (lf 6272568601973985820684) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647199) (lf 3506553) (lf 6789194546121779052586) (lf 647199)) (node (lf 3959857203) (lf 7527136367765052981292) (lf 3959857203) (lf 3959857203)) (node (lf 114912724033677) (lf 1103483073171226636) (lf 114912724033677) (lf 114912724033677)) (node (lf 16108044518) (lf 7674737324360576057356) (lf 16108044518) (lf 16108044518))) (node (node (lf 10134659209) (lf 105563585773596) (lf 7969930289725995352120) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 9150611980239078457396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 1103509465343000646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 6493974572352735019030) (lf 2007277) (lf 2007277))) (node (node (lf 8117288054694580748428) (lf 9150548916650155622428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105565935583414) (lf 8412634137495366893632) (lf 105565935583414) (lf 105565935583414)) (node (lf 999919527894007962) (lf 7674593206973476683784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 7453277323980437848090) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 7453367401470543560740) (lf 1409359877)) (node (lf 128654404575394) (lf 126457528238156) (lf 128654404575394) (lf 128654404575394)) (node (lf 7047094343) (lf 1117010363385905238) (lf 7047094343) (lf 7047094343)) (node (lf 9076843046387410583718) (lf 6051252709085342334988) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812111379) (lf 15301640203) (lf 7674737340853250474026) (lf 1812111379)) (node (lf 31339638464533) (lf 9150539918246993887276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1103490770423824406) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931))) (node (node (lf 14563942537) (lf 774704904257503260) (lf 8191264200311683235902) (lf 14563942537)) (node (lf 136902151184565) (lf 8855301946572114755638) (lf 136902151184565) (lf 136902151184565)) (node (lf 122609976631495) (lf 7305541231908302716936) (lf 122609976631495) (lf 122609976631495)) (node (lf 925761) (lf 7674611229068567592982) (lf 925761) (lf 925761))) (node (node (lf 53328528793629) (lf 9150666010240467468316) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288670369) (lf 8486466149786613104704) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070935) (lf 7231952413996934955016) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 8191264180520473935898) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 7453250308979743342630) (lf 13221798021)) (node (lf 103915460059277) (lf 125358956118106) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101532535098593280008) (lf 1053968763756265568) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1117024664621465828) (lf 8560027917512914272268) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981059645083369476) (lf 963872580610506763) (lf 7969849220534656024624) (lf 10182981059645083369476)) (node (lf 1499191) (lf 8486322028001467220020) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 7453223277486374420500) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957988797898440714) (lf 8633895967397272535068) (lf 7969903275824812474438) (lf 85232590957988797898440714)) (node (lf 105015911276699) (lf 9150566945342316298294) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 7453160220494521352200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8634103152771341254720) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 8191237149027105013768) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 8191147090228696973344) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9887797112474035109892) (lf 3539307) (lf 7305766428382346068006) (lf 9887797112474035109892)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 1103475376321282056) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062978719843958954) (lf 8560081960708442816524) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117110136348821) (lf 1117010363385823243) (lf 7674701319752812838968) (lf 117110136348821)) (node (lf 105015777091735) (lf 918833286473154612) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522516036) (lf 1103503966308384816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023655) (lf 7305793440084505690132) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305635348) (lf 8412634117704157593628) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058205) (lf 9150449853951027707962) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224275530) (lf 7969714090555602108424) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 7453205266386399789082) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1035940071327137868) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 5682263784414951669772) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211583) (lf 7969885240535582031904) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 7453277329477995986980) (lf 548883)) (node (lf 126456052375714) (lf 117660629778496) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217821735768159698950) (lf 8855464092651374805076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 7453160222693544607756) (lf 16577798375) (lf 16577798375))) (node (node (lf 1319053) (lf 3416479) (lf 7231952432688632627242) (lf 1319053)) (node (lf 12550840499) (lf 8412580083304722071596) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898132676) (lf 1103500665357533196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 8191264172823892541452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416458903) (lf 119857237147676) (lf 8560289150480558047288) (lf 12416458903)) (node (lf 66524816023607) (lf 9150666023434607001652) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106488855) (lf 1103509466014089296) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941693) (lf 6125057705276382412822) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615890572) (lf 1035913683048071196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592313) (lf 9150503900445091135552) (lf 4362592313) (lf 4362592313)) (node (lf 14832804045) (lf 7231889363602151653384) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 7674674281662374150170) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 7453376408669798318116) (lf 2483134469)) (node (lf 1417261) (lf 14227865684) (lf 1417261) (lf 1417261)) (node (lf 7047012361) (lf 9150639020528540401750) (lf 7047012361) (lf 7047012361)) (node (lf 7047274597) (lf 7231844329804901122060) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013707411) (lf 918828887084204043) (lf 8191264189316566958122) (lf 12013707411)) (node (lf 1387139475112755220) (lf 9150566939844758159404) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6510223439) (lf 1103472078994309146) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 972865490509791368) (lf 7084360458003596869660) (lf 7674737355146901635140) (lf 972865490509791368)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 5903624711100845686792) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 7453277321781414592534) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516225564) (lf 105564659515436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 869299194036617376) (lf 981890278326222912) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 7969822176946659196936) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 7969732118148251156512) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3457381) (lf 7305703377987562766374) (lf 319495)) (node (lf 103915460010125) (lf 136354072559706) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 1117021358502264928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 7674593209172499939340) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14295408787) (lf 105559559241735) (lf 7969876242132420296752) (lf 14295408787)) (node (lf 31339772698647) (lf 8486340042399976734772) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698586323) (lf 1103509463061299236) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 6789149498030877360148) (lf 2007221) (lf 2007221))) (node (node (lf 120409073885339) (lf 7527136358968959959068) (lf 8560226107782356140102) (lf 120409073885339)) (node (lf 855787295844221082) (lf 1080963973644025910) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510288981) (lf 6051225685288554807304) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8855473088855513284672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7969885227341442498568) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7674674284960909033504) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11610988677) (lf 3482023) (lf 7453367402570055188518) (lf 11610988677)) (node (lf 62126769446957) (lf 810742497369554988) (lf 62126769446957) (lf 62126769446957)) (node (lf 1495239061920104516) (lf 1103490769484300296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 7674674273965792755724) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832446984211) (lf 128649974775819) (lf 7453367412465659838520) (lf 47832446984211)) (node (lf 105015642841255) (lf 8634031088580233429044) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 1103496270263746616) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7674737328758622568468) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 7896161312436369653788) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 8043744288718243676218) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 6789140484234552836104) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 7231862351899992031258) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436549) (lf 128655075131446) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 8855464088253328293964) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 6272559594774731063308) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 8191264183819008819232) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 7231952429390097743908) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 126456722931776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 126458200121538) (lf 9150639019429028773972) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108608413863) (lf 6125012663782550487052) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1450121) (lf 1116978477548142603) (lf 7969822195638356869162) (lf 1450121)) (node (lf 12282388643) (lf 9150449846254446313516) (lf 12282388643) (lf 12282388643)) (node (lf 8707854107422429315212) (lf 1103478675661520916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177937) (lf 6051207677487115059220) (lf 16175177937) (lf 16175177937))) (node (node (lf 14564139159) (lf 128653330300956) (lf 7969876249829001691198) (lf 14564139159)) (node (lf 1405189058732695604) (lf 7527136373262611120182) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023615) (lf 7010501420816051503126) (lf 2023615) (lf 2023615))) (node (node (lf 6375612447) (lf 8486529180390187106332) (lf 6375612447) (lf 6375612447)) (node (lf 35737953509409) (lf 8412670166292385923136) (lf 35737953509409) (lf 35737953509409)) (node (lf 1826911) (lf 7969759126551875895304) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7453340374375221149722) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 8560181053094384680996) (lf 10000343173)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159877) (lf 1080983764853325914) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642341) (lf 7969714092754625363980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 7231952435987167510576) (lf 14161207443)) (node (lf 99517816152213) (lf 1116987273641721900) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965261) (lf 1103489671583268896) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 7231844334202947633172) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320413320) (lf 9150395794262824747036) (lf 7674755369545411149892) (lf 972878685320413320)) (node (lf 1414164371814629402) (lf 8486457137089800208438) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8191327264458147414166) (lf 7305577260705321746440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 7305739397988488773654) (lf 3260675) (lf 3260675))) (node (node (lf 12953329821) (lf 119858310889516) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 8855419045659984740416) (lf 5033730115) (lf 5033730115)) (node (lf 6510288929) (lf 7453340364479616499720) (lf 6510288929) (lf 6510288929)) (node (lf 3522861) (lf 7305658338692754096160) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122437) (lf 3408231) (lf 7010591501604692099110) (lf 1122437)) (node (lf 8707655931444491223180) (lf 16107044960) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314784459) (lf 9150666049822886068324) (lf 129207314784459) (lf 129207314784459)) (node (lf 199018786078762) (lf 7674611223571009454092) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 10537312389) (lf 1053954470104891403) (lf 8191246178216592326704) (lf 10537312389)) (node (lf 34638307581975) (lf 7896071253637961613364) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1103500667102363686) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 7453277320681902964756) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250954395) (lf 8412580074508629049372) (lf 8191291228506517274698) (lf 119859250954395)) (node (lf 12953559227) (lf 9150620988537844842550) (lf 12953559227) (lf 12953559227)) (node (lf 136903762043093) (lf 7674539163777948139528) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 8560226081394077073430) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 128654940913716) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 9150666030031676768320) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 7969903241739952013320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277113) (lf 7674701306558673305632) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13758734477) (lf 3473779) (lf 7674737338654227218470) (lf 13758734477)) (node (lf 1369155863667154990) (lf 7822239236948668891180) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 114912724082885) (lf 1103503963624030216) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 7453340366678639755276) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044239291965446) (lf 1117018059967332363) (lf 7453376419664914595896) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 981883681256456244) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 1103490773510832196) (lf 121510599237829) (lf 121510599237829)) (node (lf 8120901689) (lf 8191264177221939052564) (lf 8120901689) (lf 8120901689))) (node (node (lf 103914386186389) (lf 8486457122796149047324) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893935570974) (lf 1080966172667281466) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 121510733373595) (lf 7674584199774221926408) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 7969732114849716273178) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682161262724) (lf 112162668904506) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 963886874932985940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 7231790286609372577804) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 8560262115688654241824) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 6789167521225479897124) (lf 155653)) (node (lf 10847144912193109417990) (lf 125356808634426) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302181955) (lf 1026937269984690260) (lf 5302181955) (lf 5302181955)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453707908) (lf 3408249) (lf 8560199068592405823526) (lf 918828892453707908)) (node (lf 131954281685164) (lf 7084387488397454164012) (lf 131954281685164) (lf 131954281685164)) (node (lf 121509793849485) (lf 1103472078054785036) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974507) (lf 7969876222341210996748) (lf 1974507) (lf 1974507))) (node (node (lf 118209782145171) (lf 98966515908636) (lf 7674755362948341383224) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1080962874132398132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 1103496271203270726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933496) (lf 7010456384819777716246) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386137229) (lf 963856088607408156) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 7896125303430559924288) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867162) (lf 7231871349203642138632) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 7453250302382673575962) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106663500726404) (lf 3391829) (lf 8560118002699601379364) (lf 106663500726404)) (node (lf 129204227498147) (lf 119860458373196) (lf 129204227498147) (lf 129204227498147)) (node (lf 7047012421) (lf 1035945568885276758) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 7453178237092054122508) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845490254872712) (lf 13690830859) (lf 7674728333653995716650) (lf 936845490254872712)) (node (lf 1482805) (lf 8412670155297269645356) (lf 1482805) (lf 1482805)) (node (lf 5302214727) (lf 1103472078725873686) (lf 5302214727) (lf 5302214727)) (node (lf 132506789224625) (lf 7010456383720266088468) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563844233) (lf 7084324429206577840156) (lf 8560181067388035842110) (lf 14563844233)) (node (lf 136902151184567) (lf 8412580088802280210486) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415303) (lf 6493884492663606050824) (lf 135804250415303) (lf 135804250415303)) (node (lf 991329) (lf 6494019608349008805910) (lf 991329) (lf 991329))) (node (node (lf 6375596055) (lf 9150620974244193681436) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 8043744292016778559552) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756520478) (lf 7674638242969750470664) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3260711) (lf 7674737332057157451802) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 8560262117887677497380) (lf 13221601413)) (node (lf 103915728511147) (lf 131955757547606) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047094281) (lf 1053967664244621408) (lf 7047094281) (lf 7047094281)) (node (lf 136904835916005) (lf 7453223273088327909388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801187861) (lf 1116991671687872519) (lf 8560118009296671146032) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 7527091336166825705524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16107839692) (lf 1103478676735262756) (lf 16107839692) (lf 16107839692)) (node (lf 1859795) (lf 6789140490831622602772) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 819740900531290140) (lf 8560262135479863541828) (lf 50031738740763)) (node (lf 103916399648923) (lf 8486466144289054965814) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 6272568599774962565128) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 7453340372176197894166) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 131952938975276) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1080969471202164800) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7453367386077380771848) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7305703374689027883040) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155085) (lf 3441003) (lf 7969822193439333613606) (lf 1155085)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173263995074) (lf 1103469878763061256) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15772442827) (lf 7453277316283856453644) (lf 15772442827) (lf 15772442827))) (node (node (lf 14295670933) (lf 1117009263874179083) (lf 8560262124484747264048) (lf 14295670933)) (node (lf 101717107957927) (lf 8633941016587685855284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1103490772168654896) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7969822183543728963604) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 7822338307344378200092) (lf 8560289163674697580624) (lf 18143888236557)) (node (lf 12953559213) (lf 864793389479493690) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 7305631303900850290696) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687))) (node (node (lf 10773348923200854310916) (lf 112162400469046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 9150548943038434689100) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 8560262102494514708488) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506491) (lf 8560172043696106668064) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 8560054952304818077732) (lf 286731)) (node (lf 15436406946) (lf 136351925076026) (lf 15436406946) (lf 15436406946)) (node (lf 6912925767) (lf 1117009263874277460) (lf 6912925767) (lf 6912925767)) (node (lf 15638257891) (lf 6493929530858903093260) (lf 15638257891) (lf 15638257891))) (node (node (lf 647215) (lf 3539321) (lf 7453277332776530870314) (lf 647215)) (node (lf 3959873587) (lf 7822284272944942678060) (lf 3959873587) (lf 3959873587)) (node (lf 121510062301325) (lf 1103489670241091596) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 7969885229540465754124) (lf 1974385) (lf 1974385))) (node (node (lf 12416376981) (lf 112160655638556) (lf 8191291218610912624696) (lf 12416376981)) (node (lf 1515577) (lf 8634112153373526245428) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1103496271471706186) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 7010483406417541988374) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939732) (lf 981870487116922908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 8486421113790339317824) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 7969741112153366380552) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 8191147086930162090010) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 128655344107691) (lf 131955086458956) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436399625) (lf 8855464093750886432854) (lf 5436399625) (lf 5436399625)) (node (lf 1908841) (lf 6125039685380314759180) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 15435874315) (lf 7969885246033140170794) (lf 1812127763)) (node (lf 1387139475112869924) (lf 963864884700430380) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5436465229) (lf 1103500666028621846) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899))) (node (node (lf 14564139169) (lf 8486276978811053899804) (lf 8560199081786545356862) (lf 14564139169)) (node (lf 16711622837) (lf 9150449851752004452406) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (node (lf 794689) (lf 6789194535126662774806) (lf 794689) (lf 794689))) (node (node (lf 53330676293661) (lf 98967589650476) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118384) (lf 8634040102376557953088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967062742) (lf 7305739390291907379208) (lf 14967062742) (lf 14967062742)) (node (lf 3244331) (lf 8560199061995336056858) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 6789194543922755797030) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 126458467762266) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1080990361923141728) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 6789149493632830849036) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981059645553156100) (lf 981886979388424203) (lf 7305793455477668479024) (lf 10182981059645553156100)) (node (lf 31339772796967) (lf 9150404814656219037748) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933443) (lf 1103496268921569316) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 7674584206371291693076) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897410068490) (lf 9150404801462079504412) (lf 8191264204709729747014) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1026920777310273590) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288983) (lf 7674521149379438624776) (lf 6510288983) (lf 6510288983)) (node (lf 3227913) (lf 7969876227838769135638) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8855464081656258527296) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 8560172030501967134728) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 7231952427191074488352) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9887797121270128132100) (lf 3285391) (lf 7453340380972290916390) (lf 9887797121270128132100)) (node (lf 4228243495) (lf 136355146301546) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 1103478674856214536) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 7231952416195958210572) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283269) (lf 119853210615819) (lf 7969849224932702535736) (lf 117110136283269)) (node (lf 101717107859607) (lf 8633995059783214399540) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522515988) (lf 1103509463866605616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023639) (lf 7453367392674450538516) (lf 2023639) (lf 2023639))) (node (node (lf 1279039888305635340) (lf 8486421093999130017820) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684992669) (lf 8855355991966666555450) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 8560009900915381501960) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 7674566195271317061658) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 12214599734) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 1053954470105055308) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 5903624713299868942348) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244351) (lf 8560181050895361425440) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3440973) (lf 7969786163542802956324) (lf 548899)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 9150611997831264501844) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257863) (lf 7674521151578461880332) (lf 15638257863) (lf 15638257863))) (node (node (lf 1450125) (lf 3383707) (lf 7305739408983605051434) (lf 1450125)) (node (lf 12148170915) (lf 8486367059599694495788) (lf 12148170915) (lf 12148170915)) (node (lf 8117504253868195217548) (lf 1103503963892465676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583965233) (lf 8560199054298754662412) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563942551) (lf 10469769244) (lf 7305793463174249873470) (lf 14563942551)) (node (lf 66524816023605) (lf 7084387493895012302902) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232641372183) (lf 1103503968992739416) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 6272631657866327261206) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 1053928081825988636) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 7896161332227578953792) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 7305676339897124077576) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 7969822186842263846938) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 7674737337554715590692) (lf 4630618117)) (node (lf 26941055131685) (lf 125358553464916) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352517) (lf 9150666042126304673878) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642343) (lf 7305631306099873546252) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 94564442800139) (lf 8560199070791429079082) (lf 14161191059)) (node (lf 101716973740197) (lf 1026915279752134700) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 1103472079396962336) (lf 7583965263) (lf 7583965263)) (node (lf 1666396739890462770) (lf 6125039689778361270292) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 972878685320429716) (lf 7822230220953321111580) (lf 7969885260326791331908) (lf 972878685320429716)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068439) (lf 6051198663690790535176) (lf 135804653068439) (lf 135804653068439)) (node (lf 3219847) (lf 7674638250666331865110) (lf 3219847) (lf 3219847))) (node (node (lf 1297089473536073758) (lf 112161729380396) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 869298094524989600) (lf 8412697187890150195264) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6510338081) (lf 8560117987306438590472) (lf 6510338081) (lf 6510338081)) (node (lf 3440941) (lf 8560027928508030550048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3506533) (lf 7453277330577507614758) (lf 581639)) (node (lf 130303739076749) (lf 15301640288) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385788735498) (lf 1117024657037197408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880548) (lf 6789167508031340363788) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 99516339626131) (lf 981896874993221643) (lf 7453376415266868084784) (lf 99516339626131)) (node (lf 65424767508519) (lf 9150422829054728552500) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916739) (lf 1103483074916057126) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7453232284685629177876) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 7822284264148849655836) (lf 8560262136579375169606) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1116992771199860790) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769429) (lf 6789095448238279049224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7969903249436533407766) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 12080382004) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 9150620994035402981440) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 8191183119025716002848) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13758472325) (lf 3359091) (lf 7674728331454972461094) (lf 13758472325)) (node (lf 1369129474381430828) (lf 8633886968994110799916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1495239061920104460) (lf 1103492968507588616) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177957) (lf 7969822179145682452492) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632915856606773254) (lf 136347495694347) (lf 7674728341350577111096) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 9150539922645040398388) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 1103500668310323256) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 7969885233938512265236) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 8043735265026314502172) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148511) (lf 963872581281824826) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610379350171) (lf 7231862342004387381256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 7305649328194964455450) (lf 3211543) (lf 3211543))) (node (node (lf 810742502000967812) (lf 131953610063926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377182341) (lf 9150611993433217990732) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 6493920523659648335884) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560199065293870940192) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 7305739405685070168100) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 128655746220096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15436792007) (lf 9150666041026793046100) (lf 15436792007) (lf 15436792007)) (node (lf 15504007367) (lf 6789095450437302304780) (lf 15504007367) (lf 15504007367))) (node (node (lf 1712265) (lf 11543085067) (lf 8560118005998136262698) (lf 1712265)) (node (lf 12282388627) (lf 918828888426643500) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1103483073708097556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177905) (lf 7453160227091591118868) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805747849) (lf 131951865233436) (lf 8560172060188781084734) (lf 10805747849)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 5682227753418909384712) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577716415) (lf 7453223278585886048278) (lf 16577716415) (lf 16577716415))) (node (node (lf 2080595991) (lf 8634103132980131954716) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 8486457142587358347328) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034775) (lf 6789194527430081380360) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 7969849208440028119066) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 7674755351953225105444) (lf 11074084997)) (node (lf 1351106279510458404) (lf 136353669906516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973254153) (lf 1117012562409160794) (lf 5973254153) (lf 5973254153)) (node (lf 7584161893) (lf 8560009903114404757516) (lf 7584161893) (lf 7584161893))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 7305739412282139934768) (lf 12013756563)) (node (lf 101716973625493) (lf 8855464070661142249516) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 1103496268653133856) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 7305631310497920057364) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 7969903274725300846660) (lf 1269787)) (node (lf 1414162721943142426) (lf 8634031089679745056822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798002144061571222) (lf 7453151213295266594824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 7453313350578433622038) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 11543511084) (lf 12953329821) (lf 12953329821)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 7674701293364533772296) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 7453232291282698944544) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106507) (lf 3424615) (lf 7231952430489609371686) (lf 106507)) (node (lf 8707709976289488486540) (lf 16643981408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314768067) (lf 9150666053121420951658) (lf 129207314768067) (lf 129207314768067)) (node (lf 199018785882154) (lf 7969759128750899150860) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 12147990677) (lf 1080976068271767563) (lf 7674755358550294872112) (lf 12147990677)) (node (lf 65425170161703) (lf 8043645206227906461748) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 1103509463195516966) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7231952420594004721684) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983818403986) (lf 8486367050803601473564) (lf 8560226109981379395658) (lf 981886983818403986)) (node (lf 12685107381) (lf 9150639002936354357302) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 7969687068957837836296) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 8560262110191096102934) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 131953475846196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704884293) (lf 954875277631717452) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 8191264170624869285896) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8560145022098342395936) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95118293049477) (lf 3506547) (lf 7969885243834116915238) (lf 95118293049477)) (node (lf 12953460909) (lf 7896026213243641315372) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301387) (lf 1103509461182251016) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 7674701295563557027852) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 1080992560946429963) (lf 7674737348549831868472) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237781) (lf 1103496271069052996) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543862660726840) (lf 8560262109091584475156) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506572230805) (lf 8634031075386093895708) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893935505438) (lf 1116994970223116346) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 7969732104954111623176) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 8560027925209495666714) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 8855401042256591503444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003056068993060733092) (lf 7305577262904345001996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227975) (lf 8560289137286418513952) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 7305676355290286866468) (lf 286725)) (node (lf 88859811120685952352403462) (lf 126456320278586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912794691) (lf 1035944469373648980) (lf 6912794691) (lf 6912794691)) (node (lf 13208400238713586335814) (lf 8559955859918876213260) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 253963) (lf 3449251) (lf 7969930279830390702118) (lf 253963)) (node (lf 1466419) (lf 7527109346167288709164) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1103475376589717516) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974503) (lf 8560172032700990390284) (lf 1974503) (lf 1974503))) (node (node (lf 117659959222418) (lf 100066027552796) (lf 7969903268128231079992) (lf 117659959222418)) (node (lf 9076626847213796245654) (lf 1116991671688233012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 1103500669249847366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 7453178242589612261398) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572181645) (lf 8634040082585348653084) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 8043699256020504772672) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253801626) (lf 7305658325498614562824) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 8560054946807259938842) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3424597) (lf 7453340379872779288612) (lf 1089541)) (node (lf 129205167038635) (lf 13690994764) (lf 129205167038635) (lf 129205167038635)) (node (lf 4765294601) (lf 1053959967663194198) (lf 4765294601) (lf 4765294601)) (node (lf 15503777959) (lf 7674539165976971395084) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 14227767307) (lf 7969876238833885413418) (lf 1204243)) (node (lf 31339638579221) (lf 8486457131592242069548) (lf 31339638579221) (lf 31339638579221)) (node (lf 6375989323) (lf 1103483073842315286) (lf 6375989323) (lf 6375989323)) (node (lf 1085497268139327664) (lf 7231817312605183361044) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14564139157) (lf 7527046286976412385308) (lf 7674755366246876266558) (lf 14564139157)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 6789032397843495747592) (lf 119311441649815) (lf 119311441649815)) (node (lf 991297) (lf 7231889371298733047830) (lf 991297) (lf 991297))) (node (node (lf 1318945) (lf 8855491083462813499420) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 963875879816708160) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393488019486) (lf 7969786148149640167432) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 7674755346455666966554) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 6789167522324991524902) (lf 11074183301)) (node (lf 103915460059301) (lf 136353804124246) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047159817) (lf 1080989262411497568) (lf 7047159817) (lf 7047159817)) (node (lf 136905372803303) (lf 7969732107153134878732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182836931262867980292) (lf 1116991671687872523) (lf 7453340386469849055280) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 8043600170231632674868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1103483074781839396) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7231862348601457147924) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 8412535038512355262492) (lf 8560289157077627813956) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 9150548930943806783542) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1116998268757999680) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 7674728314962298044424) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 7453277327278972731424) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42334217805837) (lf 3457387) (lf 8191183122324250886182) (lf 42334217805837)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (node (lf 128657491845314) (lf 1103472077786349576) (lf 128657491845314) (lf 128657491845314)) (node (lf 15772442795) (lf 7674638245168773726220) (lf 15772442795) (lf 15772442795))) (node (node (lf 99516339626117) (lf 981902372551442443) (lf 7305766438277950718008) (lf 99516339626117)) (node (lf 101717107957911) (lf 8855301945472603127860) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369477) (lf 1103496269726875696) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 8560117993903508357140) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 7896125283639350624284) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 8633941019886220738618) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 7453205256490795139080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7231844337501482516506) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499043) (lf 116560447045686) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021381) (lf 981896875395989580) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603336999258325028) (lf 8560289124092278980616) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 7453376406470775062560) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 6789194542823244169252) (lf 548875)) (node (lf 126456052375714) (lf 112163071557696) (lf 126456052375714) (lf 126456052375714)) (node (lf 56630151012419) (lf 8486529211176512684116) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108608643271) (lf 6789077436038792790028) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9961593105864873558022) (lf 3187075) (lf 7969786166841337839658) (lf 9961593105864873558022)) (node (lf 3691405347) (lf 7896071249239915102252) (lf 3691405347) (lf 3691405347)) (node (lf 121509793800333) (lf 1103490769752735756) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161873) (lf 7674755338759085572108) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563860629) (lf 116558702215196) (lf 8560226100085774745656) (lf 14563860629)) (node (lf 35737953558581) (lf 9150620987438333214772) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775721031) (lf 1103509465611436106) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 7453205264187376533526) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939724) (lf 9150566931048665137180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356228145) (lf 8633995066380284166208) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853197) (lf 6494019600652427411464) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 7305739400187512029210) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 7969876235535350530084) (lf 4630585349)) (node (lf 1053944578930204834) (lf 136353133035596) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7047159879) (lf 9150611998930776129622) (lf 7047159879) (lf 7047159879)) (node (lf 62129454243941) (lf 6789122472035066576908) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 16107044875) (lf 7674755355251759988778) (lf 10134659219)) (node (lf 1387139475112869908) (lf 9150548925446248644652) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53331750412365) (lf 1103503964563554326) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091))) (node (node (lf 14564139145) (lf 8633850931400998748188) (lf 7969930293024530235454) (lf 14564139145)) (node (lf 16711688377) (lf 918834385984782390) (lf 16711688377) (lf 16711688377)) (node (lf 118211661586583) (lf 7969624018563054534664) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 1297071879269629980) (lf 100067101294636) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 869299194305118368) (lf 8855401031261475225664) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6510338137) (lf 7453313342881852227592) (lf 6510338137) (lf 6510338137)) (node (lf 3260715) (lf 8560262112390119358490) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3391845) (lf 7010555472807673069606) (lf 73735)) (node (lf 97318390243469) (lf 128657491050586) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 1117019159478976608) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582820) (lf 7305658327697637818380) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537312403) (lf 1026922976333217803) (lf 7453367408067613327408) (lf 10537312403)) (node (lf 34638441930791) (lf 7084387492795500675124) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619411) (lf 1103500666968145956) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 7969732111551181389844) (lf 2007269) (lf 2007269))) (node (node (lf 102814874558611) (lf 7084387479601361141788) (lf 7969930297422576746566) (lf 102814874558611)) (node (lf 102816351084699) (lf 1035927976699232310) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 7969669054559328321544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 7453376400973216923670) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 116560312827956) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7453376393276635529224) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 7305739403486046912544) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9887797121271134789642) (lf 3408241) (lf 7969849215037097885734) (lf 9887797121271134789642)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 1103483072902791176) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 7305739392490930634764) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957683957892) (lf 1026940568519524363) (lf 8560145035292481929272) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 9150503893848021368884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 1103489673193881656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023607) (lf 7674728321559367811092) (lf 2023607) (lf 2023607))) (node (node (lf 1279038238836817932) (lf 8633995046589074866204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084401006900703232156) (lf 954865382027067450) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1558295504352788506) (lf 6272631650169745866760) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 7969714100451206758426) (lf 3227925) (lf 3227925))) (node (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1080976068271931468) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 7674755349754201849888) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 12885688384) (lf 58827831877675) (lf 58827831877675)) (node (lf 14362927298) (lf 8634112170965712289876) (lf 14362927298) (lf 14362927298)) (node (lf 15638257831) (lf 8559964867118130970636) (lf 15638257831) (lf 15638257831))) (node (node (lf 1712269) (lf 10469212171) (lf 7453313361573549899818) (lf 1712269)) (node (lf 12148170899) (lf 8633941012189639344172) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 1103509461450686476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792259289136) (lf 8560226075896518934540) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12416376969) (lf 125354795368476) (lf 7453367415764194721854) (lf 12416376969)) (node (lf 1405158271937331252) (lf 837769592691966006) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103367511432038939215151174) (lf 1103509466550960216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134156258083004) (lf 6493992586751244533782) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214846487) (lf 1080949679992864796) (lf 2214846487) (lf 2214846487)) (node (lf 4362592305) (lf 8043735284817523802176) (lf 4362592305) (lf 4362592305)) (node (lf 14832738461) (lf 7453250292487068925960) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 8191183115727181119514) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 7969885242734605287460) (lf 2483200005)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094341) (lf 1026940568519573594) (lf 7047094341) (lf 7047094341)) (node (lf 7584161895) (lf 7453205258689818394636) (lf 7584161895) (lf 7584161895))) (node (node (lf 10403111059) (lf 1053936877918584843) (lf 8560262121186212380714) (lf 10403111059)) (node (lf 103915996995749) (lf 1053936877919010860) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192783) (lf 1103478676466827296) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 6789122476433113088020) (lf 2023669) (lf 2023669))) (node (node (lf 972878684649324680) (lf 810733701276532764) (lf 8191246189211708604484) (lf 972878684649324680)) (node (lf 32439015923739) (lf 954863183003811894) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 6789068426640514777096) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 8560081966206000955414) (lf 3227907) (lf 3227907))) (node (node (lf 1297089473536073756) (lf 116559775957036) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1597507) (lf 8486484164185122619456) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 7231979435594699227144) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 6789149504627947126816) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3539301) (lf 7674638259462424887334) (lf 1122313)) (node (lf 6936768500368374268044) (lf 15435874400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410282221763) (lf 9150621013826612281444) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 7305676342096147333132) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 112156629106699) (lf 7674737344151785357360) (lf 117108525670547)) (node (lf 34638307680295) (lf 7527136372163099492404) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 1103489671985922086) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7453250299084138692628) (lf 8121147495) (lf 8121147495))) (node (node (lf 102265051635858) (lf 7896071240443822080028) (lf 8560289158177139441734) (lf 102265051635858)) (node (lf 846779546229620890) (lf 8486529194683838267446) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120901717) (lf 7305604282303086018568) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 8560199059796312801302) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 125356405981236) (lf 15235080355) (lf 15235080355)) (node (lf 5167947843) (lf 8855491103254022799424) (lf 5167947843) (lf 5167947843)) (node (lf 15772442819) (lf 8560181037701221892104) (lf 15772442819) (lf 15772442819)) (node (lf 3178809) (lf 8560118000500578123808) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11611119757) (lf 3391859) (lf 7969876236634862157862) (lf 11611119757)) (node (lf 1369155862660497452) (lf 8855247897879028072492) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1495237412451287052) (lf 1103496267042521096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 8191183108030599725068) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777031044682629126) (lf 1053967664244621323) (lf 7969876246530466807864) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 963869282746941492) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785989) (lf 1103503966845255736) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 7674755343157132083220) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 954848889352650780) (lf 121506840682651) (lf 121506840682651)) (node (lf 96111964126363120197550110) (lf 1026922976333529146) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 121510733439179) (lf 7305649318299359805448) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 7453223280784909303834) (lf 3227927) (lf 3227927))) (node (node (lf 1026919682631049378) (lf 136351656640566) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276964839618) (lf 9150639015030982262860) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497435301) (lf 6789068428839538032652) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457347) (lf 7969930276531855818784) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 7453313358275015016484) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 131954281152576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 126458200121538) (lf 981902372954128470) (lf 126458200121538) (lf 126458200121538)) (node (lf 15504007335) (lf 7010456379322219577356) (lf 15504007335) (lf 15504007335))) (node (node (lf 1450145) (lf 12080021515) (lf 7453340383171314171946) (lf 1450145)) (node (lf 12550824099) (lf 8855355984270085161004) (lf 12550824099) (lf 12550824099)) (node (lf 5436465227) (lf 1103489670777962516) (lf 5436465227) (lf 5436465227)) (node (lf 16175145169) (lf 6051225691885624573972) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416458901) (lf 136349911810076) (lf 7453376422963449479230) (lf 12416458901)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 5903588682303826657288) (lf 119311441748119) (lf 119311441748119)) (node (lf 1827007) (lf 6789149499130388987926) (lf 1827007) (lf 1827007))) (node (node (lf 4228112411) (lf 8855464061865049227292) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 8634031095177303195712) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690034767) (lf 7231916385199915925512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 7453367395972985421850) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 7969903257133114802212) (lf 13221568645)) (node (lf 1351104630041640972) (lf 119861129461846) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7046995977) (lf 9150612001129799385178) (lf 7046995977) (lf 7046995977)) (node (lf 8121032805) (lf 6789140486433576091660) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161240211) (lf 963869282075574283) (lf 7453313364872084783152) (lf 14161240211)) (node (lf 103915996881045) (lf 9150611975841031946284) (lf 103915996881045) (lf 103915996881045)) (node (lf 7584096337) (lf 1103500666699710496) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 7453205263087864905748) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 7527091322972686172188) (lf 7969930296323065118788) (lf 32437673631771)) (node (lf 105016045559979) (lf 9150539923744552026166) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076770979996205891734) (lf 7674512142180183867400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 7674674279463350894614) (lf 3293443) (lf 3293443))) (node (node (lf 1581217) (lf 125355869110316) (lf 1581217) (lf 1581217)) (node (lf 97322144410151951708749891) (lf 1026926274868412480) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7969741125347505913888) (lf 3211569) (lf 3211569)))) (node (node (node (lf 221195) (lf 3457383) (lf 7305739406784581795878) (lf 221195)) (node (lf 8707709974640019669132) (lf 126459138850916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860459299010) (lf 1103458883646619656) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630361895557480490) (lf 8560054939110678544396) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295474325) (lf 1117004865827602443) (lf 7969903263730184568880) (lf 14295474325)) (node (lf 65424633159703) (lf 864790090944610356) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 1103478677137915946) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7305739396888977145876) (lf 7986798647) (lf 7986798647))) (node (node (lf 119859250946194) (lf 8633941003393546321948) (lf 8191327257303536304202) (lf 119859250946194)) (node (lf 12685107373) (lf 9150666024534118629430) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 6125039683181291503624) (lf 16711885015) (lf 16711885015)) (node (lf 3162383) (lf 6051252716781923729434) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 8634031101774372962380) (lf 6778626117) (lf 6778626117)) (node (lf 57731139264581) (lf 7969930263337716285448) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 7305793446681575456800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112710479093893) (lf 3539315) (lf 8191246172719034187814) (lf 112710479093893)) (node (lf 132504104607917) (lf 819749696624312364) (lf 132504104607917) (lf 132504104607917)) (node (lf 121509793849541) (lf 1103463281961631756) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 7305793435686459179020) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 1117021358502264843) (lf 7969885253729721565240) (lf 12282159251)) (node (lf 135801968320663) (lf 1026919677798645812) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 1103500669115629636) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 5903651740395191353366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386186381) (lf 8855392004271011168284) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893667069982) (lf 8855464078357723643962) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 8560027915313891016712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 6789149501329412243482) (lf 3195163) (lf 3195163))) (node (node (lf 1026919682631049348) (lf 117660227125306) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 7453151215494289850380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 6789149506826970382372) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 7453250307880231714852) (lf 548869)) (node (lf 127005875298467) (lf 128655343566906) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839118407) (lf 1053958868151566420) (lf 5839118407) (lf 5839118407)) (node (lf 13208400238713586106406) (lf 6051207673089068548108) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 385055) (lf 3473785) (lf 8560262118987189125158) (lf 385055)) (node (lf 3691421747) (lf 8855274919476792344620) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1103478675124649996) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925351) (lf 7453376395475658784780) (lf 1925351) (lf 1925351))) (node (node (lf 10805764245) (lf 102265050841116) (lf 8560199078488010473528) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 8634103146174271488052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1103503967784779846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9187586568371679461560) (lf 7969687076654419230742) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6936696433977169445004) (lf 8855401011470265925660) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325111) (lf 918839883542921280) (lf 12819325111) (lf 12819325111)) (node (lf 990912328639266970) (lf 7453232278088559411208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 7305703371390492999706) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3473749) (lf 7305793448880598712356) (lf 872488965)) (node (lf 102266125508770) (lf 125358016593996) (lf 102266125508770) (lf 102266125508770)) (node (lf 5973352519) (lf 1080981565830070358) (lf 5973352519) (lf 5973352519)) (node (lf 135805189808295) (lf 7969687071156861091852) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 786443) (lf 7453376411968333201450) (lf 1543675923)) (node (lf 29140480991253) (lf 8634031084182186917932) (lf 29140480991253) (lf 29140480991253)) (node (lf 6375989319) (lf 1103489670912180246) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 12416458889) (lf 7822194192156302082076) (lf 7969903271426765963326) (lf 12416458889)) (node (lf 12953526453) (lf 8633941017687197483062) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415255) (lf 7231754255613330292744) (lf 135804250415255) (lf 135804250415255)) (node (lf 925793) (lf 7453250300183650320406) (lf 925793) (lf 925793))) (node (node (lf 35736342749213) (lf 9150638988642703196188) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171377) (lf 8412679173491640680512) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913148743045081579550) (lf 8560081958509419560968) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162411) (lf 7969903251635556663322) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 7305676356389798494246) (lf 13221666949)) (node (lf 95119232770189) (lf 14630518874) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098593296452) (lf 1117018059967332448) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136905372803301) (lf 8191093036038052151308) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981046450943836164) (lf 954865381221548043) (lf 7674701315354766327856) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 819754094670823476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1103489671851704356) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7305649324896429572116) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 8486322014807327686684) (lf 7674755370644922777670) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 981884780768084022) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401685) (lf 7305586267904576503816) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 6644097059) (lf 100067638165556) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7969876220142187741192) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 7674638256163890004000) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9887652997285959254020) (lf 3506539) (lf 8560118003799113007142) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1103473177297993736) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 7969786150348663422988) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670533) (lf 117654187327499) (lf 7453340390867895566392) (lf 117108525670533)) (node (lf 105015777091751) (lf 9150449850652492824628) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1103500667773452336) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7453340371076686266388) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 918820092333621276) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 8855301948771138011194) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 7674566185375712411656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7305631313796454940698) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565667) (lf 117659958689846) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 1026932871938179148) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727093284) (lf 5534689831825006821388) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162431) (lf 7674737335355692335136) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 7305703376888051138596) (lf 286739)) (node (lf 15436529831) (lf 116561118134336) (lf 15436529831) (lf 15436529831)) (node (lf 56630687948871) (lf 8634103163766457532500) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643239) (lf 7231799293808627335180) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155209) (lf 3219847) (lf 8560081977201117233194) (lf 1155209)) (node (lf 12282405043) (lf 864785692898099244) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1103492968776024076) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161841) (lf 7969903243938975268876) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805764233) (lf 117658213859356) (lf 8560262128882793775160) (lf 10805764233)) (node (lf 66524279136309) (lf 9150639001836842729524) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 1103500669920936016) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 8560009908611962896406) (lf 1941725) (lf 1941725))) (node (node (lf 8117414155484147122316) (lf 1026906483659112476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356228129) (lf 8855355995265201438784) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853149) (lf 6789167505832317108232) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7453313352777456877594) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 8560172045895129923620) (lf 1409392645)) (node (lf 128655344099490) (lf 117661971955796) (lf 128655344099490) (lf 128655344099490)) (node (lf 5973270537) (lf 9150621006130030886998) (lf 5973270537) (lf 5973270537)) (node (lf 66527500755045) (lf 7010483400919983849484) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 16643981323) (lf 7969903260431649685546) (lf 10403094675)) (node (lf 1387137825643986964) (lf 981879283209945132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62127843434573) (lf 1103509462121775126) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 8559982885914686996500) (lf 811059) (lf 811059))) (node (node (lf 828750302433935496) (lf 9150359765465805717532) (lf 8560262132181328658494) (lf 828750302433935496)) (node (lf 1116998273120780468) (lf 8412634131997808754742) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804653068487) (lf 5682263782215928414216) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 1297089471455674396) (lf 102266124582956) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 869299194305052832) (lf 9150548936441364922432) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332690018337) (lf 7674674271766769500168) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 6789140497428692369440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3424613) (lf 7231916401692590342182) (lf 188423)) (node (lf 130304007577765) (lf 131956025983066) (lf 130304007577765) (lf 130304007577765)) (node (lf 99739700883462732043010058) (lf 1080992560946430048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 7453232280287582666764) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12147925139) (lf 1116994970222805003) (lf 7674728336952530599984) (lf 12147925139)) (node (lf 34638441930775) (lf 837768493180338228) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430150867) (lf 1103503965503078436) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 8560027921910960783380) (lf 2007253) (lf 2007253))) (node (node (lf 120407060603027) (lf 837755299040804892) (lf 8191291226307494019142) (lf 120407060603027)) (node (lf 855787295844221098) (lf 1053942375477149750) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120901719) (lf 5903651732698609958920) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 15235063971) (lf 117659824472116) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8634112159970596012096) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7674737322161552801800) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 7453313356075991760928) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10537246853) (lf 3441009) (lf 7305793449980110340134) (lf 10537246853)) (node (lf 62126769446959) (lf 7084360466799689891884) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 1103489669972656136) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 7453313345080875483148) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 125351037239307) (lf 7305793459875714990136) (lf 1237015)) (node (lf 135802102669463) (lf 954862083492184116) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531272257522401300) (lf 1103490772705525816) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 7453376399873705295892) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305586188) (lf 9150503880653881835548) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 122610379350227) (lf 6493992579054663139336) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277077) (lf 6789140494130157486106) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565637) (lf 126456051843126) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 1117004865827766348) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 6124985642184786214924) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 7969903254934091546656) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 7010591500505180471332) (lf 1204357)) (node (lf 58827831894059) (lf 125357211287616) (lf 58827831894059) (lf 58827831894059)) (node (lf 15436669122) (lf 9150621005030519259220) (lf 15436669122) (lf 15436669122)) (node (lf 135805324288199) (lf 6051225687487578062860) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1319049) (lf 981870486713761803) (lf 7674674290458467172394) (lf 1319049)) (node (lf 12550856883) (lf 8855301941074556616748) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132620) (lf 1103472078591655956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177961) (lf 8560262104693537964044) (lf 16175177961) (lf 16175177961))) (node (node (lf 14563860617) (lf 126454307012636) (lf 7674728344649111994430) (lf 14563860617)) (node (lf 1405189058732695606) (lf 9150422830154240180278) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038939215151126) (lf 1103509466953613406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023647) (lf 6789140491931134230550) (lf 2023647) (lf 2023647))) (node (node (lf 4228128799) (lf 1116978477548699676) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 954868680561950784) (lf 4362592289) (lf 4362592289)) (node (lf 995415378645057692) (lf 7674611221371986198536) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3293473) (lf 8560117997202043240474) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8191246171619522560036) (lf 4630683653)) (node (lf 24741897609229) (lf 128657088397396) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436383241) (lf 1053962166686449754) (lf 5436383241) (lf 5436383241)) (node (lf 8121032807) (lf 7674566187574735667212) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013723795) (lf 1080958476085461003) (lf 7010591507102250238000) (lf 12013723795)) (node (lf 103915996995733) (lf 1080958476085887020) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510223437) (lf 1103483074513403936) (lf 6510223437) (lf 6510223437)) (node (lf 2007267) (lf 7010483405318030360596) (lf 2007267) (lf 2007267))) (node (node (lf 972878685320429704) (lf 8633886960198017777692) (lf 8560181070686570725444) (lf 972878685320429704)) (node (lf 1414164371814629418) (lf 8412670160794827784246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571270) (lf 7231790284410349322248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 7010591492808599076886) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 117659287601196) (lf 1319069) (lf 1319069)) (node (lf 4765294659) (lf 8634058116775067467840) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 7305766411889671651336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 7010510433512864399392) (lf 3506477) (lf 3506477)))) (node (node (node (lf 145136138895364) (lf 3359079) (lf 7969786164642314584102) (lf 145136138895364)) (node (lf 8707709976289488486564) (lf 15704342624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129206375243971) (lf 9150639028225121796196) (lf 129206375243971) (lf 129206375243971)) (node (lf 199018786078794) (lf 7453250294686092181516) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 117110136283283) (lf 1026932871938015243) (lf 7969885249331675054128) (lf 117110136283283)) (node (lf 30239992635415) (lf 7822284277342989189172) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698602707) (lf 1103496269055787046) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 7305703368091958116372) (lf 8121147479) (lf 8121147479))) (node (node (lf 119857237680274) (lf 864776896805077020) (lf 7969930299621600002122) (lf 119857237680274)) (node (lf 855786745484361882) (lf 9150611981338590085174) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 7453178234893030866952) (lf 8120967257) (lf 8120967257)) (node (lf 3260685) (lf 7969930271034297679894) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 9150639008433912496192) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 7674755336560062316552) (lf 15772442787) (lf 15772442787)) (node (lf 3227961) (lf 7453340377673756033056) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13758603405) (lf 3424627) (lf 7453376409769309945894) (lf 13758603405)) (node (lf 11216124835161333678124) (lf 9150395803058917769260) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1495239061920055308) (lf 1103500665089097736) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177901) (lf 8560117989505461846028) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044238822162438) (lf 1080989262411497483) (lf 8560172056890246201400) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 9150548929844295155764) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 1103509464403476536) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 7969903248337021779988) (lf 8121032793) (lf 8121032793))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935570990) (lf 1053944574500405306) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 121510733439131) (lf 7453223270889304653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 7674584209669826576410) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 9150666036628746534988) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041039229124) (lf 7010429357724455305228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162439) (lf 8560226086891635212320) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 7674674287159932289060) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136352327729216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436399685) (lf 9150566962934502342742) (lf 5436399685) (lf 5436399685)) (node (lf 127008828350631) (lf 7231817308207136849932) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1712289) (lf 12214255627) (lf 7305793452179133595690) (lf 1712289)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 5436465223) (lf 1103500665894404116) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 6125012668180596998164) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563942549) (lf 6715389547731715719196) (lf 7674737351848366751806) (lf 14563942549)) (node (lf 136901614297269) (lf 8043645207327418089526) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881991) (lf 6051162634893771505672) (lf 122610110881991) (lf 122610110881991)) (node (lf 16510599358) (lf 7305658333195195957270) (lf 16510599358) (lf 16510599358))) (node (node (lf 6375596059) (lf 9150611967044938924060) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 8855392024062220468288) (lf 106115691421857) (lf 106115691421857)) (node (lf 52232909938767) (lf 7305703361494888349704) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7674728324857902694426) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 7969930278730879074340) (lf 10000375941)) (node (lf 1351106279510409228) (lf 14362083414) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7047159889) (lf 9150666044325327929434) (lf 7047159889) (lf 7047159889)) (node (lf 8121098345) (lf 7231862344203410636812) (lf 8121098345) (lf 8121098345))) (node (node (lf 7748434236364146507923) (lf 981883680853491723) (lf 7674674293757002055728) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9150638997438796218412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078771788) (lf 1103509462792863776) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2023635) (lf 7674566191972782178324) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 7822239228152575868956) (lf 8191291225207982391364) (lf 32437539397651)) (node (lf 105016045559963) (lf 963870382258569270) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061472918) (lf 5682272789415183171592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 8560117995003019984918) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1035933474257371200) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 8560145008904202862600) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7305676353091263610912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 352267) (lf 3539303) (lf 7453313359374526644262) (lf 352267)) (node (lf 8707709976289488437388) (lf 131956697071716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128656552321218) (lf 1103463281693196296) (lf 128656552321218) (lf 128656552321218)) (node (lf 1630361895557480490) (lf 6789194529629104635916) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147925125) (lf 963886874261880843) (lf 8191264192615101841456) (lf 12147925125)) (node (lf 93696104730989123407855638) (lf 8412580087702768582708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 1103483075587145776) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 7453313349478921994260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 8560262138778398425162) (lf 1286173)) (node (lf 12685107357) (lf 7822284280641524072506) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 6789122469836043321352) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 9150539935839179931724) (lf 6778691653) (lf 6778691653)) (node (lf 57731139018789) (lf 8191291192222633558024) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7674728328156437577760) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112711552835717) (lf 3252619) (lf 7674755353052736733222) (lf 112711552835717)) (node (lf 16174686381) (lf 8412535047308448284716) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871749) (lf 1103464381473275916) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 7453367388276404027404) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642899) (lf 1117024657037197323) (lf 8191246182614638837816) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 1035926877187604532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 1103503967650562116) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904835801273) (lf 6493947550754970746902) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 9150539909450900865052) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732412989545260630046) (lf 9150666026733141884986) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 6494001586253917896712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315))) (node (node (lf 10846928735012479320070) (lf 119859250413626) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839556) (lf 981901273442500692) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041038983332) (lf 7674512144379207122956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 7010510435711887654948) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2032977c7510ef722343bd5241a4260854920529184c6484c11a9290a5db0b444f052eb80b608e40188066a5c721fc447879b0f421ef40f182010c5a09d2917c06125c616dc917875c81e7029c07952e9815e008a973c1c903ed48c6918821ea5cb128404647638ec60232971c49d0119498e931806a8edf21ac3b7523f809a0234026876110fe1dd491f52e1812602740c847f9a46e1fe28d6c04d23594b7e0268056a5bb4a6c0d952db809a015c00281fe8f871f0c04652d984ce484a405c88f10154936046924d01e94b5e0028056a5ab0b6491152d3843e003c0a252d1804e01aa967d2750f5546b613c91ad2425485e90b808ca59b025412f47678ece0232965c04d01e94b263ae808c83fb07f41004875912221d4359529180ce4a443d252c790fe1dd495152c5809a00ac02b52c386660dd2960d2750f7d4afe1df8414a57b098c91152bb8e5606ba95cc39304f1488e026925910821e940ff800f000a488a92cc04d0e9e1de492c47778eee484a3e1c7c304051fb643587eca56f21043d752b1833a017495852b583f24ace0e5825aa5630dd40a292af8fde21043c151f9a3f24a12931d26301194ab60e581f2a5571d7c0465233866602349198144a55349dc0d652a785ce0eba923c1c9248d4a9693a8754a54702ac079421986660862950c4cd0b3615aa94fc05f04311f7644887dca53b01340ca81ad01e64a6e9278792a53321ac3d6529784364a5603392938f5e4a464208758a51f257439289a68e831d0440f528d8a82044c29b528b820e0eb23b2c7650119208e4488822a5130a2415651ab85120ce23d3c7a7235609ca943c1c524d749ac909528585120aaa941c09107654a060a09270a4ff0aec0f95271851249c2918c08d24621ea293ec88d0f4d49ee1c58278a4f321fc3d052778f2649d643f874aa477014491d5273809e023492680faa4e30aac8f583388fb7224c3ed52558f52495413a4753911e1d4a906d20d04e9050e3ae87a7011a050c10f526f8bc648663599219109549b602f8051038a4974935c21b24d31e7c933c88f0f511f0e3e187a0a4cb014492e52638eba22343a84741811a1d043b352618ec202323fdc87f0ff5497e3ce925d838a080292dc3bb0a26104239dc04f0e751cde534821514111cbe027808d0eba1d8439787370e8e1dd492cc057000603ca92bc06704e61d4c92ac88f0f79494e02780f2a4a34934046473b8e760232927c87f0ee949363ba87c390fe1d8239dc73b0ec51cfe39f87c2a49722343b84733809e1cca924c04f0056482e02b808d24161d1a923c2e7041149164358780a48706e41d95241a35a09ca3bbc7a30e771cec3bb80f2a47f082416480f2a43f487c3ce523d833603ca91dc02900ad48e6446879ca46f223c3be5235839608ba3fbc88d0fed48ce3be9231911e1d7a917c72f245b1e3c0d7522b80be09841cc9226a42f485c3b2522980a20e640ff81ad0f3a22343c75227835a0234905878e8e6702ac046875d0ebe1d8439787330e6e1e3c3be8775035e051c2cd80f4a44b1ddc43587a2a44703cc02b92218ee2487e4468746a43b06b406287910ed7223c3b5521b863a07d290cc89310e5485e0ff92158e7e1e920fec7a5011a1cfc3b241f583ea00640fe5213838a07fa908c0b502b9483e139920d811a1eec905c88d0eb948260e48208a40f072410552058036480e01081f28fa71bcc190810105320c0a3a2c7450fa547ae8f587daa4031b3c2ac870483ab074c0ea86c8a3970d942ca91caa3ff040418251fd80ee126a8fdc14102d147e644187c791221f1a8fac6d123e947de36d840b0a2947d614782c0a3e71b9c36583230e0947c68cb8022a3df0d7c06d91ee8fa3224c3e851ef8d960a4419582c0a3db1b3c267855b0b26037428151eb91261f128f4c6cf0522038c16051e7899213aa43bc8770d6547963c38825910a20928f1c8211067224c41951e18d96191438047438a2a113441785690e8620d28efc56b23bb1acc41a888510ed476e28a8821105b224c41651d986a20d4c14e8228a3af473c36451d58f0e1f2644287c8a3a70a041d751d18d2e1c528e7c01d003e17628e6c1d90451472e0dd8077031947261b28714a38f164433c83ed092147162a391c3898e13a28e0c017003e0fda8dfce83047243428dec1cd03960d528ddc3552373072c11451b78396091411351b587060d428d9c3c708b946c61e38464a35f46bc6ee84291ba146be8d18de1085a373a8d6c79d235722343dd51a986ba0d5213bc26504ee0dec3dd91a7911a1f9a8d2c3630e29468e21f84271ba946662d591990a79468620b86ef0829467e4358776a33b105c30686170d91466e1ad8291057d466637585aaa32f07340e786c8a32b02cc27051938dc61c1a8c8c49d097d20f6446883ca31f2a641ae8b68a31b1b2c37087048a7f033c0f280228a7314fc35f8538a3130f048c4518b877e105a8c4c47908b9461e26c84db0d8e1ae415f918583e207a401151838cfa1ae48c0c59506d61c528bfc6b906ca45f62ca8714a2f70744113484d912221328bcc44d0ad945de312916ea2eb02f40ab4bfb97f630242a48c2697f715342a98bfaa2e7134c26a8022a2e307b44ed516f83a208428b6c59b099a15a28b2c54b096e45928b5c54f0aae2e928b4cbaf0a962f128b3c4b9097a2fba8b2c40b088d) (ReplayFast.packedGroup 6 0x34aa94dc05f1c9e3b4c11a80a902ca087494c81448ebb050c3ae87a19f12414c845805d033a0ccc13581c5043e1eac3d7887f10821e843c19129217a04447e2926b02163b62935c05d015205840a2475d8312050c3ae8f83209236540ce929b1f820e4c9518ed5021649aa961c5d500454a8e0b092a924754a6e824819d04ca0444083909525ee3b54166925da4763f963a387e7911a1f9c1be47b58cde1c523d2c7cb0f3b21c43da475d84ca06240a180910eba10146ab8f69032e0e4c0468ea9021a042c7d38f8f059a44a43d2879d108222343cb87d503661ea62ab8316880b071402f8265033a0ccc202821f0f561ea443f888f0f421fa48948fe502164bc47e74fe58666067413292f11d791d766c38f7f1f7609940ce83330726013402f875d043e001402b8747111a1f9c1bd475d87260994980408d8726065c028805f04ca48ec3a3874b111a21fc3ae87930f7e02340d992b90efb12d404a8fa4880b099402f81c50666087c3d5887f0f421cd402880a90efa05846b2802924ba005430083b5080a105c7f2477582c21dd294ac2650e961e848948dad24763b7a894c051225144561b182568eef19e438a4189828606247c49053211609ac02e81c50666087c3d4888f0fd206740878115217a0b3497a92c28313050c3bb9115021e4a520c3c1890e26061a94acfc107260454935d09507620b344f0525f8cfa095a914c0510f564b8c3d4511584ca017c0e2810f011e44547118f69046a484e10d87a9111e1ef43c05115838a017c1328333043e04543d5887f0f4201441329115242608d41668e6ea25744ac0b181611bf944ae71a81651d791e061328780a2530b3490951158f52223c3de87ab10fe1e84028826524260b347e78781872609ca3bec05f033a0ccc98181448eef09948248f7f00be0674199810f1f76023c727823502c608743d788410eb21e0c3c04775835a1dc602f87950f2221ac44787ad0efa4b4a203d2950439050e0a1840720d643147cc909d1e86098c02e819b038a1dc47eb808f1cf208d40b1821b0f5e21043ac8067005e3b9c09090e705a248a23b8c0ab03361dc409390e68ee3098c02882d10eed101e2038f8920a6422c798805d066609ac0e28774880f023c3b884071f063c9c72b80971f8240961c98163033a100c3bfd29b0359101e132805f038a1dfc7828e11033a0ccc11a821f0f561ebc43f88410f421d643c18407024e3c340b1878180ce000c0a2477f85b2071402f805104ca1dfc711823524d51dfe0e2805f04ca0ccc3bac21f0f5621fc3ba84028ee309948248f7f1e42393c02f819d066602ac11a821d0f5e21043c1814502c605947dd811b1da51d7e0908ea8880f014413292f32425100e0ce805105b24a8a0c0c7270365050e201878120d643147cc909d1b723d0c97e84070156066c0e2805d04c601440a18ee7030204743af8fd68303050c773803f00a2057c0c08fd70ec24b1402b9025005a025403b9115224a10ac221911d22560efc2f983f88ec3066c3a5887f0f260e6c0d641438156066c0e2805d04c60144014923b0e8e223439687710f3a050c00a80f504020ed4206850b24be4472203c0ab0336071402e826300a202447eb840702be0584773875f8ec249b410d86010f561ea443f888f0e961d7c02b808d005a10249824761838a098c0288231046640940208083012a119c15d912504e244a43bf887f0ec2023424f911d250e497c28f8441224d497e028881b083a1d1c300888d24bd4a1e010801f03f6471c076481b80ae00b495f91148eff01443ba87a125960804215850b0c02106c88e4271a5ca12842d8875d111a1e3c40d81b304e212fa203c0ab0336017402881470efe1df443f888f0e961dd43d0875f00ae4b2c100808d005a101c30093048f03100c94390532092361c7bf8f2104ca017c199819d01564b1c9798781028a02447dd839302c23b4c96b93018f52223c3f4837aa5af00fc02f8265043e08740df81c3046249fc8004781833a0ccc02f82650efa1e04447886b0f221eb410f821d037e070c1189001008202447dd8393035a058493f8ed2a58f0674026833304ca4a8c3b8888d0e8e013402f925910821ebc96b821ea50f09ac94392f305b23c147988d491e4e01740ce8333038a087c3d587a910fe223c3a587e9258e3c34978c39306f54b1e08e923b1d354a1e13593071aae4bc4782440388064a1c97992c720a641246c38f7f1c9e099402f8333004e08d410e87af10821d64033816302ca3eec08e8ed2a58f0b649808f04a50f100c943840300ba067498390532092361c7908e4f04ca0ccc0268235043a4b1c3d5530d876a1034985c50b0c021074869530784d6067402e93070666071410f93098f52223c3f4837ea60f09ac0ce8f2724463652201d06b218a3e6484e8db91e8639e4028826300ba07140cd80ab004e08d410d926d0f561ea43d7860110fe223c42087350ebe1d6400a808d00d60f542019305a22a462c88e52879efe3e247118f8300a209ac02d8235250d4c0e10f9299a5321e02980c05d00a209ac16c8d491e4e384419981c5004e087c3d5887f0e96015a97fd2590fdf21043f752fda0d643146dc8f4321ce098c97dc19b25f30b4491152f7a1160e3484a52f5871a0e3c7e252f3a5e63c84167905ea5e70b641668f3aa5e30684911480d8fe2)) (q (ReplayFast.packedGroup 6 0x4847908ed3009e00bc03387510eae026c404879520fe12c40d751a3846a098402f91a3000a1d728d6c0672526086a862c05f0466070c3ae411b8122393c11a826102363b4c0b2802f2346019c3aa9275218a4b7c6c350c59c9e3b4c017816500ce1d54927876d0152049c82f810f018a3c84186919a8237393c11a82610236361c01392df0e9e1cfc812c2750e5209ca129c3c507861b220c4c25303111dd600292de872b4b7c910919a843b098401582330386050e10d911d0f5502360a182c9043a02348628f89211609a4199819d038a4c2410f408d811a08740a183950eea3e0c84e8e571f8206741c98163204a0bfc1d891ad1cae3f041c98f8302c604240c38908a04b395c7e083931f06058c0ce9025235b36540138056a04b395c7e08f83204a206e08a8f26872b050c10e87751f06023440d810f07293f9690a874f25bd0e5684e8e571b2a0e547f2512989920f6c2744fe585923f9288ed27525bd3f960138263033a3f9496f506b823a3b5240dd09d05fe3c9c164819d024e4af46ca4775843a0714131808d02860b243ba8e23046a086c3d5927923c11dd60e282630eea1eac93c81fe8eeb087c10d8333046a39e2046c21d02860b2404690c51f12422c1348333038a087c3d587ad249e49e49229129217a1dd47e291931db2466c0858f308eeb0b2484581c5218a09a47c48333043e1eac93c9129217a0444845833304d2071410f87ab249e466c798408d811e08740a182c9011a3e0c84e8d950eea3f041c988790fd348047938ed5021a42bc22087a9812a42b23bad09d033a098c16487750222041c97b925d1da91dd684e819d0592488c793408d843a023c0288143059202440468db91f323f5c43c840723c23d0c77392150e9e0404086881b224e10bc88e408d838a098c16491e10f3e1e8c93387950fb2087c1998d571ed202341c98879032e3aa4782810b021a06cc7c787a91f4d0c1e8f087a3233e466a17fc2ff0d820c1a10ec14305923dfc835904920a60ccc134819d0eea393c94d8235043a1eb43f6921307260e347dd811d20bd1dd67bf906b033a4124134833320a6050c164808f1b0e4b1c790923d1f760e4c1ba87750fd61fa476987d724ce00fc056821f043a06fc00781c30462008c958900102be020c04a91ad05460aec18a905ea47b3dfc9638f21033a09a41998111020e417c769838d00520dd496f92750fd51dd60c98774a35f01449204733833e1cca3aec2610eb944a61359128a35b006c94351a380b6495a8b4c05b2521224e02d926283fb01440fe47c380a21f0a448c2632359223e0ca92488a7f037c29f421980be0862446c26525712216252925a90ff18ac8d7487da2d645a2079c19501e521ee0ca92ca90f3065495e487780b64b42438c26724d921ae022927e90cb11048d1414580ba05120ffc05103fd01ae02d806a8437017c10d414780ba051a0a5c05d0295019e02d806688a30184228441180a61042102c0510409080602882008407014410140fb809e03ea07ac04f01e903de02780f681f3013c07c444f80c2113a034c05b00d101b602d806c843f017c10f445380c2114a10ec05f0439052602e814890b7221443b484f910a216a417c885105d200e44288029093221442748119122204239ac87f0e691f5e43f87d68f3721fc3cd476d90fe1db2404c88d25911cb6446872c8fe7223440447e58fe61f923e7c7f30f9d1ee63f987b88f1b1fcc3c64839909220e2418c849106120a64248828902f212440b48079092201a3c5c8490f150ef643883bc90c321c4432485d90e2217240ac87110292016438880490a321c4428473d91261cf242bc89310c1210e44988568fe31fc4421481f8fe2207a41fc86b107d1f6643587d88f2b21ac3ca4731911e1cc23ccc88f0f311ace43e86b290e721ec35947f590f21aca39ec8730d650ef63fa83bc802b1cf400a47398e72005239ac73500291cc639880148e5b1cb400a4057809a015a909c333033a09a41ba5201809a064c014816100ad47a63418383045d478602892d8a33702ac027923ca327064c93548418dca48023f3c35b23d11ebe36591928bf31b342fc42c38da20b0a162c6d105891c0636587008a071b3c28145f78d9a17da2ffc6cd0bfd17ee36685fa8bfb1b342fe45098d9e1422282c6cf0a09140636785008a0f1b3c28342c18da20b02163c6d1058d0afe36882be8e071b2c38147078d961c1a382c6cb0e091e9e37191e08f431b448cd4405878e10520c4c2510e29050e0a1818920d643147cc909d04c601740e284051fae1e8473c823502c6086c3d788410eb2019c013802f1b723b9c09090e707321d723d0d0c5080a3f5c7cc808f1b72101c773810d224e110404a91248ebb1e9c10d440783260e6c9514405a13a07147cc805d218a098c0838ee7012239e411a802f02ca4a5a0c4c14303121d743d082650fce10147bf8e231f063da402d8235038a484a202c19d080e01442028d951cae3f04013839302c6015a94ac5cb07a1015e9548056880f017413290491b0e3eec727833302c6009c11a84068fcf099408392951daa3e0c8248d95033a044491d909525ee1d1c16687e6a52b041c132805f252a3aa47bf8d571c46071411a821b0e971eac43f874b24754a5602f810704ca0674199929b038a087c3d5887f02224a52969cd3b02ca) (q (ReplayFast.packedGroup 6 0x1ce4798810b0f523b62435c5b7035d1ea6014826724023fbc96f474b856607e239cc0ab00ba1ce40148ed90882049486e473984ce071402892df0e8e492c91c88090e5a03d4932849f076a4c2a102c0f5244a08120c1c08f011a060c8248d9500a2098c3a58ed5023a3f0439c87a88ec3142c91c80510402180420790a7083a462c1da90a1005a1cb239cc10b1e4e3e0c0cd803f00ba1ce4404888f0e8e401c96f802d088610ac22090a12166429c92490ae8e971ea47c1805d04c601440488fc1032648ec3a388090e731284399c71d2161060e04a809125460714028808f061602341b792d10e66355c7d287391d5200fc0858f05032a08742218ec91eea3eac11882bb10d607d400e81cd039e17c47698669030646ec4ec9271140d1ce6130923b0e8e1d3c1de873f0716496a399c09125a24a8c028826100be023c046873903260874399810b024a4b3c118874b22be1d8474dc7470e9a1d3c40483bd0f2a1cfc1c5925c8ec34b7c0168441227640f42f982bb03e91d2e9678231007e087481d8f5122ae0aec222915b10d607d400e85f31da644e40af802d0ec24b7a399d2e503260714028830b25921d2c76480410e6603bc22092ca8e6708c40c9809100a2098402f81311d3602ac77784a104e21ccc233815f01054b96130920124763fbe1c583bd0e8d3bbe028826100be3be47758747249648e4404887b24ca127c28586011fdd3bae775842b1dde4b8e1df851f08294b661df83f6a5af00841fc52d380a2098402f878f099612bc40452d1802a3da28afc4430882457a967c193038a0144130805f043621c476487ab24ce18047a8924f255602ac43d84090a16106c8a352cb9dee046474d52c9880e3bd2963d19703ed3b26130805f0436495493384b325551d2e10e874b02c23b2295cc6cb0e294a8e08d8f7ea4ff20249164fed8fca1aca25ac4b5035d1ce600a819302360714028826100be02347f6808f012a375c09287391bb216dc914876510124adc3c7821f096206ca88ed1bd03e53fb60c981c504c2023c04a8d3b1bae058405492a31fd91cd60d787930eda49e439a92650b8a468a2cec1930f5a499c92287952556051c0d7859d223949ee138911c9fdf106c7774fed83260144130805f0e720e241c58ebd835a1e3c91488088e730b2417483071a91132e13087970f1e1cfc93d83bc881b1dbc39c4259877e107200ac11b038a017c75e801504b10ef60e2923924fa0b4e0ff821f05970b240a1c331071104f691d92df004e37f200acebd002a046c0e28261027a041c08e9287046a009c0a1413d9d7a005408d81c500a2098402f8fef1fda49fc11a8dfd250e39bc05480292476044c3a3874924ea3a3c91c927d0e5a1dac0ff9265043e171416982cb081a498409e80c70996139c3fa842f0779103630083b5081a105c7434e918c020ed420684a11d0e3a44954c531083949fe0e2826110e2086c30087ab24ea49fa7f7c1c500a2098402f811102563fbc11a8dfd1c223a3c05480292476066c3a3924b24721cb407a9265076a142c288926b8c0210747434fef838a0984438821b0c021eac93a926a9fdb071413080ef1f764a1c76f823524764b3c10d4ebd8122005408d8ebd25523f3c7dd8f0d012a3fb408684411fdd4ac61d98388a55304947f7809508823fb2951c3312533051494c821ea537164438a4ebd8122005410e811b038a0144130805f011a3af4054923b00521d1c3a4874f247249f4396876b0e7e07fc932821f0b8a1b7419a929b018a468c1868279012a1a4c7f6529b827a202404a92979fda12847f8c71d1fe14a468cb81faa4ff48ec93581131d35468e06291a3018d49ae91d8eeb1dee10bc8c58eee9dd748ec96f802d1dd5496e34982788e970714028826100be1d2c1198ec9015248ec01487470e9248e493e872d0ed607fc932821f0b8a031406386dd066a468e94284cb1c6b1cf43e2474b838a09848d1821b0e963b226e1c1071bf9005608d81c500be496c00a82599c6a08d412c4015838a0144130805f24fe34ac11a8871043618043d592b7249e1d6493581071a92066c05580f50eca142c2078dcd083a0ed41df80150066370a935cd2b25a649ac69d527f824e07140879287046a49fc92a52879cde3eec708527f838a017c394875ca4db017c862875d046a390a935c02f00cd09663ae872924a9095612c871104a9496e048808f1ac9495613092550435495e0f981cf0cd10a9e0e28261046621c4153821aa453128488ec71d1bb50a9e0e282610f5649e40ff86dd0f361db495b805100be00d491482a69f770b4418342a7806a00540f081e3018e171415383d90bc2132c90c4ed381da020c04a91c6906320c44394e4f8156064c3aa87510eae493c3bd879524a605140d682c909630cc41c583888237046c7dd84b11b0e3b4c727823502c6400601380671e4344743aa4ed383263c8482f8399218a400402092011da6496c0169071012a495c83f52638e8e1d343a788090f2a1cfc92ec1b3096a09e292dc04d04c2017c96f87470e9a1d3c40487950e7e06cc13c8095096a41fa790cf211da604948408095088241fa92bc441088610ac840908320ee492627e92418be648f61df83faa347070c01581429e43064c0b0802907370e6c02b44b182363eec0c9826100be023c727823502c6468c1cc905f022a) (ReplayFast.packedGroup 6 0x3cc40e2805d04ce01440488e63004e4b7c3a3874924fa1d4c3b5821b046e041c8088ed90152059439680c700d20ed4271846707ae433402483f68b8b00a496f44ab802a17148458183217a414c7c48fbb1e623f140c9805d04ce01440848ed902c2045c86e809b21b616dc2198427035e4334869878f077e202425584148c2f1d4c3c845c5802a422c8298183217a3e247dd810f1e6112ae24f84a121a614c486f4335806a0aa406242dd89fa046e12983fa802b046c0c18015212a3e0c04682dd1f82064c1cc83351b2a12ac72b84af804e058c02b44ab84c60e6497d87e8873704348574335a12a0dbc19a8f831f82098c1cc839b080e3c9c0c98163035a1e4c3b687910ea648dc028805d0f1e20243cb873f04f2058c08481171daa42bc054802f095601a406387e1095e139c2cec81508e1101e168919a8737064c925878f035a058c19ac08f1cad0b76046811b030600547c180970122395c16e819f0e650b7684a8d95004e4b7c3a4876b0ea61d1c3bd826325f63c9c02e805106de20240898107215e3b540548165028e051406280c700d2132415284e7066e1f843f18815107211c42508568838f0bec17986c8827b1724334406d80ce03143b68754802b046c0e28263038e08d410d87ab24f249d4031805f030600547c7875d23c20e641688f691e0a041c09e810f1aad005608d81c504c6071c11a821b256e1d643d6879500be01440c180150326058c0d7876505ba06b40368399095a36b404d9102838f046c0c181c71f1e388c0468335073608760cc821c87370e648628f750082017c0478d57080e3aa404a8fa508860e6c2208fab25be3e9c016842b1f3a49247d0440784c6014491d87470e9a1d3c40487950e7e06cc3be8278866b071c71180911ed1087638e8fa8838f046c0c1808d002a071c73781c500be0e643ae823124da4a1c10e8d2b080e37f40868e8f066a00b473f8045191e11142178e931d0e17cc8c5923d0c2e13dc0719290866b064c1318271a5be1d343a787950e7e06cc3938278843b39bc94381c5073249b40c981a500760874084912a843b39bc0e2805f07321d74118926d034a098c0d687930f2e1e3c93c873f24ca09e4300868b0d120ef41d9871106c2495a0e3c0150236060c046808f038e064c10e8335007e16742e28399012a1cd42218441073609c496f802d08561d7c086913b22ba452440dc3bf20791d7e78d8f471e9a3d549248f528e6b0e647a880ad0e6a04348ab47359a16087481d873525be00b4222842f2272456c8a385f3077e468491e802309ee465a39ac74d0f2a06cc2d7871d22b1171679d80952206110408691048b3f49dc0d7459d866a00fc10e81931f76407404a91030886441c220910507364b7c016842b21e2492487c439b80be098c0288e9a866b064c02f826300a20cd41cc9201012a3bd42208ef704e23be49318eea84e3071402f875d04c6014413885b125a606ca19ac4071dbd071e6d68399218a35dc02081c500be1d74118819304c601440e3815f01060254233927b1bad071e028922b0e3a02546ed84a11bad060e0468183038e414c7c4908b1cc601741cd8fc5032616746d08027066a3b640858ec91e6116760908e631f123f140b18ed920a6099c0c980a900ba0144777924b0ef620240a3859d01ea0454798459d8b3e1c7486f439ba1163e2473181271b420cd408e8ed8866b0c2c15342dd804e46b2153c1650152009c0e2805d04ce014496f87470e9248e493e872d0ed64784932821b043e1b742e28237066a468a0e3c183011a046c13181c7054e3e0c71181c5046a086c3d592751efe098c7c18e23038a1d7c0b3802f20910a9e15382dd1cae009c0b18193073512ae0549193018a103e144833685bb098c0e2840f004e0b72207c1c50326017413184071bfa042c70880ab043a390c15d840f005a39fc09284ab0be607d4118887124aa1804345864c89573a3c2228e92881f071402892df0e8e492c91c88090e5a21ec93283b50a16103c93542a7854e365440d82a71cae3654255802f02423b52255c2a71cae058c6ca819300ba098c028812d215e026c72790ad00d216dc255927e8997042c6fe44b585920e22259c5910a050a9e0e2826300a20a9c26584b5013612ca25acd2b1a9200bc0858d3a8967048425a802f0965132e15381c504c60b7469584b3822a3842153c1c504c6014415384cb013612ca265c0ab00ba34ac11a81630b3a086a259c121038a064c02e81a504c6014489584b5005e3a340968e8f0b6e06bc3c788090966132a25ac1a52256064c02e8dfd1dea08d410d92550f5a499c3ca84b525550a9e0e2826305ba34ac090809b054d0b760b19048854f0c1c16e82d7015607140c9805d034a098c028830b22564a648248e8d1bfa0a9c0968e8f0b6e1cd2824c2352359071e08d82630306071c7c18e231ed2071411a821b0f5649d40938f7f9aae1d8601392de838f046c0c180151cae3f040938d9504c6071c0888f26838f009c96f87490ed61d1c925805d00a20c2c0cd80ab072a03d440482dd05ae1d840e381c120d6059406280c705561ce62638e3482373dfc08d904883070234047818320a63e248458da101223f1439c809521b540f629884149ddf1e3c769d2bb03593b260558267038a014496f8747249648e4404872d01ea4c3493247398326)))) (q (q (ReplayFast.packedGroup 6 0x2bc0aa4fab89a214027d4c66b0e293e9e1e384169f3b17847ccc84910c50ffe33986a487eb0fd400d83fe9f1f010c2408f8987820fda7c1c7cf05553dfe41b881508e93dd62c584d10a053da635785e09eab13442834f53864e0b1a7a6c1011e871bcc2a04f3b899e1412798c6c30bf217dc02483c307ed3c9e26785029e370d8438a4f0d851e0b0a782c8570f613be61f685fc9def47ac9444ef58de604041814eef844a46a2775c58d08b21602773c6f30202156c29d4edf82a2160a76cc5cd00453b562e685cb00453b2626885809d7b0d7438a4ea981ba140a74dc0c302d93a4e3dc823c9d230cfc38a4e8f84fa0eba746c12503153a1e40a88369cff0a2419d44bb80c2016c25d4e7980c2017c73144bb897611ca0b5c1ab02d5398e2e0865c9c9f19dc8d24e43899215b23ffc0510ffe1fec90a926100160802711c01703e5376e38887130921370e2c685869b7306b430b806686ff0ccc1bf4dad857601140fc40f3805e013c6ca80f31b43492c3a84d9582ce019a6c3c26507260dd26bbc6d10d9a07e26b2c46d006601aa6a4cd4921ae10ec8654d49884a10bc8684d3b8d421a22695c4d70b01342e05a8154991f19f424c48718afa45d23f4c2cf24a51eb60338617035d1eae05d829102a91ea61c9819700ad1df60828521027105c6057817102a91d660fa83690e6b07d40fb8293058104f6336813c899705540ac80bd0b01102602e805104d6067490b43c98a1616921dec5d725850e6e1cd84a1094e451a1cdd159093e452a1c8c61b0c421b2219ac5d90d910c562c9871485970f2c1e486c8854f017c1349232854b0da415f421d80be09a4199923082870b64201922503fd04fe7f68336811b094c1fb4015827e005404682a7062a087476a8f83028642540498e57004e4b7c3a3924b080e3c9c05090ad08820e6a10ec143212a0dbc7c1826d015200a496f87470e921dec3a9876b0596087406280c7054a024c72b806704761ec43ed8833066e05140a4819f099215a2165c1650126395a0a1c3a11f060b2c76a810b1e4e066c05580931cae009c96f83950e8e0b243bd83bd02860512165c3a11f0600a496f87470ef6024c72b816505963c9c08887351f820cc48c942cb80524b7c3a3877b0152066c1ca82cb02890c56153813f1f06023400a909d04d60cd484a82cd25f612ac793900709963b5402280931cae009c20492df0e8e1d243a692390ea61f640ff8067037e08c40f982a307220c52265c26b059a067401492df0e8e469c1c8837c895f0a8c062440982c6041c7e04335827e0234153833500290ef60b1811d1f810cd67c1909d033a09ac96a8f270812395c01392df0e921d4c2658067077a4b7c3a4876b0e8e1dec135819d25aa3c9c185826d015212bc062814506e212ac19a44cb82ca0ef2204d09d04d63e0c0ce92d51e4e10241de44ab83824b1490f81fe881309ac0ce92d51e4e1024054802925be1d1c3a4877b24721dac0a280c5054612bc1b881ff037e07042559006895f04449008fc0881304447e08161077b042c76a4373851e0afa19ad28505a71e9411d42a7827e005404c8d94843b02a419a413f811a005416982a7027e024c711802706de099c0e292df0e8e48e493e91e1043e086c1458339046e1f7c3e483731f1e0ef41c583a51ed2087401392df0e9a1f643ca80570366059c157872306310dce13383a1077904fe09f819f03263fc404987a9027e066c13383a1077a1d1c96f80270052024c2658e10827f024c3be87ab01420dcc09f802700523a346fe8441021a3a3a09fc1c504ce102410f805f00a24b7c3a3874d247220241de879524ca0e2c94b84af035a3a3409f8e910e590dce13392870eb20dca3d5c0930efa1ea613383a5077a1d1c96f80270052370c943477d838a099c204821f06620e8439a83bd07121d1c16492df060e009c70843739e1a4bec7e742a785a6023400a82a71f32024c3be87a906e61d1a3d4c7611c451df616982a7002a02340498f991c46009c13381c508124b5496f821f1e0a1d1c91c91e1059a0dc47c781111ed2015c0b3877c86e7099c0e2923924fa47841b9821e8efb042c75443a7874e1c52153c2d3011a0054049809d01421df473c8fd7224a0a9c7dd87a908823d0c773810d224d0a9e87382a708823b9c09291268efb1df413381c50666087c204c26700be01443d5926724ea49e495592df24ca00b401384090c0239fc8c58e868f5302a4900802902c24b7c3a3874924721dac8f0830d018912b6337866885a7023400a84ad05a602646ab42d38132024c04e80a11a5635946eb816303261ea41c5922905a51ea60c9826700be014475e4797a49648b23b8c5c90bed1cd61d082e907110b4e13381c500be0144930876524f24adc16944ad811a099c0e2805f00a2005404c8093013a02846ab8db91aca34ac3be8dd70666058c3b89299043e1cd40d7800324ce1d4495584ad00d11df60ce81931fad023600a808d1b0e028483f8443086e10ac841907120ee1d7e1df875d8c26105a39ac33304d21dec93e83d7001e087a255c041049a07ca1ebc333033a05120c1c6750e29023604c8015802a3e24845905304ce060c85e808d095636847dd8f3107ae3f140c987351cc61d66013816325be3fbc02b4735812a436c3d484411db2043486e4733815a04121ebd08b1f76) (q (ReplayFast.packedGroup 6 0x107c6ef53e7899213a29f2c1c126894f8e2bf8156a7c315042b051b7867a46da9efc19521654f760f985fca7b70b248384db982ce36e29ecc4e10d91389e0b381611c4d4f5e35f86c706114f560d1851301e94f4e11c8066a7a34f4421b843d22a14f468988443226d4f3e21e8cf8a79b065402b53cb8b1a125a9e4c16700d11cc602f81c50e614f1e3798308a78b17dc9e1c6c30a0d4f066b08d67083e358a9dfc41f1a954e1e2149386a77b3e340b18e6ca7770b6443c53b9847201aa9dbc6010ca14ed62e385f68e831d0425f53b386be055a9d8c82b0f9e0ac29d7cd351dba10ac77053ad8d521bea9d5c263101242cc3a3800325bd4ea63a392dea74f10b421c8dc0a74b10ac88453a3888243ea9d0d3a12266111489b53a1887610f48a9539f884a10c42179142a73b10bc215843122c14e6e0e281fca7334a8c2f3526584ce499290fc6f3243d1ef63cc87bca72f37542108dcaa72b10846cf53938dc21c029c8c19503654e3e36683faa71b3f442158fcca7173f742158fde8b3f167c9625389a71211042219152a713453422291509c67058c71947fd8df61cf444047fb8ffa1fec8cf9261001203d29c3c4231b894e162e385f8a7071b0c35e853ca2fb1b448be53818ca619442e385fca6ff09ac96a51a38b223c9a7b3c67d23493c8621290f29c67009c79080689c4338847b381651c6538860b381611c4134c62bf8481030d34be92592529a3b066c8d14d1b9a3634c468c81631a5d346e68d8d1d02ca353a68dc16702c2346a9bec1df0bcd4dee9b68daaa6f3131c2df8830a6ef1b8438153758ce617da9b9c5bf0bc14dc626391f6a6df0d8c13e83b2a6db10ac21b90ee9dd3163478d4d39885610dc7744d379a72107c69b536b8dce0c8c3815369885610a46f253678cf61c529b2c32d23194d8e3739361864a1c129afce3505554d767c1901ca6b71b9c38253598dce1c0a81ec36b20794d5e1ad8714a2fb0da48be535587060d641d753538b561c7a9a8c58f0e294d3e9389288a69b19ec2ff534b8b8e18a2418c6db106247da9a4c64703f1361e0cb8d86a68f1bcc165534584c607f29a1c6c30d8e076a9a0c22f04520a5c95bc35d06a1489e2c78190a1bb065c1c792268f0715f40ae421983aa08220a2c333046a08640a28003001e437210cc783248a4adc3ab8219000a019a99fc35f22f94cf62b2814aa1bb098486e533b809e068c3b253398342029c3f4533789b24cd61e786c8a667011c1fc5331817214b4082417982f23f02997d32b0d914cb6057815ca657198c994c3cf08bd4c9e4308656a64b218441b504990ae1f12354c6d50dae1b6435486a70e461c84392904910ce20e46258b51184e2f0c98983850b3216a461c86870ad615a4627813b089a2fb48e5899502822de414b835906a141266258b51184e2f0c98985a918721a1c62786570cb211341098bed214e2adc10a8b791d8f0d6482445dd8f8a1f3c39e888b0bba1bea74ccec71d9a144474c53238dc21a5c380532186b21c5298fc4cf263b1bcc364531b87be4c662e085e0a62f04043799310a4f71aa4355927aa62b0c7483b53138dda0e1438f531189ae16047d38540a61f18c42df85e108e24c3640b88529f1317e42fb80491f114c2e37985369ed31f244248f6905593e762e08f9d0cad4c2614a80d705894c1e2e0930590964c0e42b8656a6030dac33e808104b54bf60218082a5f7360482d842520b94bde2e092f58bc63e0e7c18854a5e7157c38250b79e56412c16c90b6a5e3426c73b823521853ffe1678ffea5cb0d8415f52d38d0e1932707d2d31c2611a470752d388d611b47a452d18dc61c0a967c3e3259721cc964c82909d14b0e33987149d6b165424b4ea19d6a3a840b18df4a4bb49743e652a58bc64a8e42887caa5330a1c15652979d62058c6f652938b82178a943c44d0cad49fe2e082150cb149ee2759277855a49c63e7882aa4df15ac936c5990e3d49ae32387008c17182c3645249842a0cec32c8eb790c21f82717c8510bc1387670e92491d6e05947174e1d9c3a3d8a931c09907653c6e3688f1a8e5b0714396525d905213aa92dc4d70b0d21de9528876a4af0d9492ac1b9075949463728704a49b059c0b08e249d471c4c1d94e1d9d46059c70e524982c2058c6fb4e3982ca38e2919c6e50aba1c12918c4d70b521622916c6eb0e3d48ae0e8820aa45348849294a2194660f74510521f8202133c2809217a31614f2900c1d703b21b228d6c6c903b20d528d1c0ab2165466e22f84650b1a3f128c9c061094a20228afc1c103c145761a58154a2b709048acc1cb044d452e73b802f1dc9452626b8edea27317042f2512b8092046a893c82510c5449604f80911bfd44161e5861b082d437e2b2844ea1bb08d486e4f4b888210dc7a550dd80ce4a4c94f50db8c4a0842866c0a7015637a2859c04f249942c60248022a15f1744856c6f10d91429e13d83630cfa428603c825aa13b09840e1823304354256292908b816a0412841c51f083541fe0ca925101f141de1478369058141c61a58388a0d70d2c11350538dce0c7c382504987020a5c1a7503d8b2a02040c8463993b6277431c89d4a0770cac160501d8b7e178a808c4c70a8a13aa421c8431095401e2df926e9fe30cac7f7c0db05813fb6071832705813f5e37386470e053f1626b85829f83) (ReplayFast.packedGroup 6 0x2eec5e98bc5175e2cac264946696ef1c7c2328347079a0f3c1e086c90e1601e45bb547f97ae1cac628547da8ae51eea3d87230e4a2b72a3dcb050e562b9aa3cc01b03f151de26c8022a8eb0f4c3159318a8e70f3c23254718dca14daa37c82910a551b623283cf078217daa35c22f00421192a34c0b502ad519e8b682870b864772a32c8830f8e208c15686b109d5478e8b691e32021504e1c19412a24f449c2755463a66e11929dac6432769518650e830d13e5515e3658465079a0f3ca2b545f8356269aa2ec023053e21fe26d86c890cb21fc432545b8992390c8f184e8a8b3136c0818f42a8af1b843649455868e1c7aa29c5bf189151461ef8cfca71f1ad438a48698442119400f815723d24adc360871e827f04fc040886906d6512c22a858d010221a41b5822f0142006424d938f0e29512e91a825ea82b505409b53f584f6097a73fce7f23d64a12602c27f04bd21a62c681512306160a09fd3f5027e16342c186b90d7e512c2c6844b234a084c38f836f0cbe21a4a274b6d8e563012434c65b10d21f942078b6d0e562d7aa27cad70e562bba32fcc070e562e7209fd3f50cbe04faa26c85b10c619725b9c1cb0bf9197ea25865f089616347e28583098a1ae435f91a504261c7c1b7865b10c621a441287e5081e2dcca26872b129e030c2a384eaa89b2d8c4a680c320212dce5b0872b16e5197e225858d1f8a160c26286b90d7e1b0ca25865f234a3bcaa1ac3df23893bce77987290e562c0a779cadd15cb1c9c5724ad195ea1cac56c465fa34a084c34287150e3e0914124836f1de617f41e9865f09d247142a88af48cbf209c41088610fb6197c35785c3066e2b42779c2130cb6218c42488251de61caca1a8afc9de7218c4128add15b2151427483d316ef130424d413fa7ea512c2c685831f8a513426f86c30d7e1ae4262858d234a115410987150e3e09141b7822f003203b409f8b6596ca1cac3948c4e96cb2f043938bd4827f1a1420e813f0bf2191c2b08b7716ca1cac3928c5096ef2eac3958c2496cb25745e7887d0186102c779413f96ca1cac6128b77189204fc6214b6596ca2eac5e48bcf027f0a2436d85bf027d513635c858d234a2b8e571872b1601512e2c694498b061ae475e5447850e216aa22c30d2531510e1879298a8831f3c94c543f87e250f60f785fca877216c43154398092097aa1bcc0b0e4a2e5aa1ac3df263647143188c22a8671c945e0507f809e41faa18c721189d50be19082fea7634ec42775421835605a29fad3f5284150b63958723174150ae2b08132a8534804117542783a208baa09c71f0dd2504aa10c22f003a0552a05c6e10e3d4fd62c6835d06964e229e4ccbf1a2e16c468853b98d9a1c529d0c72713494e7e2a9854515ed4e2638a86b50e3d05161328144854f0674153421d833a08728b4c05122d14c3e1ee930ea43f156c90f437f84d20dfa0a1c26b02854e1e3629420a67b12a49c4531f8ce24fd298ac03127711cc60288730a39b10c49c351b5a73e4e828afc19f26794526367931ea15300ac8af4d95805e36523f4c1a10fd1221602988849163162c45850a38092502a7f7c3691fdd3fc601793c89fdb0cb49794edf86c23fb2749c3691fe123ee2c7914891ef0d648da48f58522509a45bc0db262922d61969232914719948e6489ba152428c2128d968f6f19dc33586751166118422f88ef0036020a3d8c89b0cd6228c33688f7113a1ec402d806100be19c43db88b6915b118422f84d10782141a454c46108be00841e68edf0459226e44e88a3115a22a445a889b115123c63a687950b6606ba477c7110e1e236e0a885830d8e0d5245ac8b50f6122a63d8806100b6017c45448d780ba017c73f48b38452008422f48a991f622cc33987b711e9226e339805b00be22a444d942b1152077c44d48b580c2016c33d867711ee39e446b8866916723ec33b88b491472274451872711652366360834e847b077c11e48b38f62018402d805f11e219c433688b311de1ede0ef823d0f6e235e40b83dd08e922c60a894069147018402f865b0f62219c40b84bb114d1ec63d8867911451ec63d888d70cea23dc39388ee8f63016c02f87b1285222c433a866f11f622dc73c81df1d2621a2458d42900b6017c46d88b10cd6077c46c942b847a3c1473c54298cee19f446d47b18f62226c33e88a291ab0a5c18047b180b6017c0ef823d0f62215c73c872711aa19bc478542786b60d3aa12c01d002e07e2a11c01d06ae0d3c0ea835f09ae055aa10c35106ae0d748e6541f88ba04f2a0ec5c90cda17e2a0dc19526fd3f967f28202a8331b1c182541785220d6c1a854158e6604e23c0c2330f01504e3338688a8231bac26b85a90a6d503e2d48fc49edb01140764e3987c644e2713ce271c723db2a06c63b24494e2621593d090ff4e2443f539d86aa09048dd4865a71237844328de2a7134e749c452258c7e2982742ce852002372a3c1c0bd0f051dfe91280f8815702ac0b1877ea81709042f99409839607daa03c4d10b0550162e98022a807199c8cd540183a208a29ffc615041d1dfe0ca838f0efe1fa29fec32b0e054fee480891503be240a9fcd3f9172e15245e253f98a8a15345d053f7839208429fac22504ad4fce0ea820aa7e316540c853d382ce4f4a9f7c26324154fb62c88506a7d71ae435a8540a7d3))) (q (ReplayFast.packedGroup 6 0x150c9c94b5581861634a4c86852606502c95c833f0b06503c2628b55298e2f1c59185c30dba0a1ca1dd43b0cad2d5606194990e562d54a63c5c10cae218c41294bf87be13b25aac0c30d0a2d54a2287cb10c2195c2e18c4096ab2d045aa85c30a8e449e8938656a96b170ca56c2870dba1cf2981c0c30d0a52fca5a85c10cae218c3e49303153252b459554b5979a2f1ca5a8b22a97f1a14a59c7252979526e575944f939249ae39589d295931b545644ed98bfe17e41f88ed8982b0a1c1554c0f8d8a46ea5eec55d0dca1c0259dc3251fad2a9e372926a94f72d4c5c68ab892f70d7c0a894c6847f170489c85e307a618ac24d86a500c609b432b8f05047d25e603b81b7031925de37981010a75254e322870292a318c498d49338c8a249e1928702902708dc731480f8aea112c342949915d6204c46d880f12a2249c4bd8979127e254c4bb893312db077c2e18a7a92a315d457588db101e5264342844b12a225b45538bdd182a2cec6078b9d03be01942df93050f9621443ce88150bc608fc239862b297d25b65758a0f2932112c4b6872b1542077ca6c87cb166a4c16143830d05552e36143830d03be0aaa4b6c72b180525462ba8aeb11b6203ca2748dba7ba117a407c57510262baca4c8685101e236c4a8896d125a26844a4899b12ba0f8c0ef85bf050e0c347c185e492a3204c575844b171a256449189510b824c125c6c44b2932204c395949b0b822e34494930583be4c1471c549b9026263a5c6c5c1124a24f40ef8a7b850e0c34a5982aa92632544a68893a91b7204c57589310e5624d2409c58f1152236a407caeb0d0a15d4225880f14f6204c5c68a9517922f3c1f181df00ca16fc544c475261a1792409c44b2932030c3958c4317d60f8c55a806508ea204c5a787c9288929fe262949a90330f8c032881894f715d440780c315d65264a4a844b260629fc53d8a8907c653643e5882709de13b42a186b1098e504415781df15192a262e08b1915120a1c0ef94b3055d29eea4c94950896535c1f194d90f96209c27784ed0a861ac42639411055a0abc18681df14f553662e09326a9af1cac2e08aeb08962a6c0ef94a50d961b8422f83cd079e1b2432b828510c6532e3e482aea9370cfc2c14a7f889615d4a4c8aeb101e1a145978bc70b86195c43188670f92205c53f4b2f8e56294a53fc0c3165e29fc03283db08e92a46185937694ff29fca228a90965f2cbca228b88a6071a14a5c4b0b97162c64544862f2886077c9524b0781862c8c5488b89178e0a1c36c944300ca170c3e287cd0e7a1e2ca65480f95d61a14225880f14e52bae1ac949a94e72bac5398b0716160f8c03285bf08ea204c42486310bc1203e22594d70b8253641f194db00ca11d4981880ea9b729bc3958a70a9b32b543958ae8a9af2b7c3958afca9ab4c3498c54d38082020aa68c1df050e0c3c7c18e38a99f0a1c18782aa91b7163c1af88daa99b131c2755335879a4cd240cc0c308ea204c40c88250f1a13b4a65ce9b098a04ec2c14f6983be0f8c7b453dd8042006c9ee54c980ca11d2a63c583298b1ae438a54bf84da12a435254ad83be0a1c15754a386b20a5c1c08350a7bb0f3c1e093dca893072c9a4c3f70bf915d61ae813f0aea512495c857906aa0a7422f801b04fe095c12d809526921a92a24c35d295a0d74a51835d2892112ca4c949b28f652fca61d4ab29831c8c3928956a97f1a14a5c8a1f297b030c3958c4d16a6170ca5dc30d29664a62a5cc0c30e461c94a5bcb21177e52d6a2185c329674c9c3e554b190a621543e78829055e1ac427654af905213ba7b4ce39261a11d22bac13f06ba3da42ba835d295b526ca4154a995e61c8c5774f69827e0d742ba835d1ed2528ea4d947e9ed33da409f94a328920d74225949b042651eca4c94ad2956030c50f872b189a2d4c2e18287061a52a432e54ad8e461c945df89571642170c0619443209219727b4c213027e51241ae844b0d0a5264a4d8f6928ff51fca19c72328653da6a3d8f69294a529c06194ab932e1cac4b054a7a94e2f145a98c47050e0c3473194a9a0920ab2a53c72b179a398c1f1886310ce209440b84ef0b6a11c2a52cb910e562fba7b4c7250e4651ec5de895716422efc5c38e6307c6030c187862f1ed2218aa51c5c70c8217dca50c3c108bd527e2e386410bf1527626f81530b05526e1c193890e3e15e4a20c6c111ed4cbe06194408aeb1b2c370940b25720d1c2ba932ea9330e1ca4bc6ed0e3d52561e3845ea25b44b4890841f223151262c78151289152461ef8958827f04fc1ae949091b3236438f54938a923092a48c27f21413a3e1b18e8ea91f4794808548d8b2211e428084d309a21192a45c6eb0d91522631b8a5ca90f45b45d75485861e27ca974c5010a060f049744869878221a2a09c36325712dde4318849263121a62af8500827f04fc434946b06d6165438a86b516ee504a434c86928d5519ea3387270e42302aa33cc090e46306aa2bc72114b521a6a33941310d2515ca41d42d286d519ea339413a8ae504ca3ed47d0e521c943958c52a8fb51f43918721178551f65ec87271789519e434946728f9478e06191e2a8cf084c22594570d0a2ddc36986eb0dda519c391872516422e945e08bbf050e131ca40c5c32899519ea3f94670e5630ec6268b530992170c143944ca8cf) (q (ReplayFast.packedGroup 6 0x19cc2e386410bed24c609f88a90ce6236c3398930915304fc4a888a928f62a0454a858b1582252454c4ac18b161cac55c89498cea112c4a44a95827e22c445494ab150217044a888a928f6112c5608b91152a2a62560ca810b822544454947b08961cac55c8bef152b077c03283dd15112a064548b2493371bbc36448a992a251ec3928aa50e461a14a4c8a8f177e22a459049518cee04fc498c58b0d9e3af232fc58b09a201240228506827f254409f899b0cbd0b5e33993dc827f266c09f895105ae1a1423291b108961b8454a893116da2e6a498c5c30cae219c41c8a310e562e548b68b9291df1b2c14b86e70d9104fe4cd813e90332a04114413f92a20b5c40c893117422b044a894990d0a0b5c230813f11dd24c64a88b1c847f24c411f4b1d8e4a1cac6054ae3852e0d5a40cc81912a325444cd82d72362112c58e86cb0dc211942308a950cea4cfc5718b3717822edc5d591e312b92cde3958a56964f0a1c9af4b1d92a251fc4cdc2d7133604fc2304b07898e2bae1ef8ad1a6364b24429495185ae2544560c96d027e2baa4b6c67312d92546a4c868505ae46c42258aeb0cea04fc4cd89510d961b8499f8465079a0f3c3648285152a2b0456885c10cae218c3e48849160e2c2c15585e3061618ac9bb4b0b83be26c2583c72b160e4fec5aa4b07818651144f54ad195a22b863958a1695a32d2c6208c3518421b7c2e184c928752b063428ac0952b0f3454a4ac1889649ac5688add15be2b845608adb098e45b42e086dd23b9254616b8aeb027e266c33a94990d0a112c5838465078213045788b1d164a170432b886310922c2c4a88bd2964b311c3958bcc963b52e4a604b0b8e5652f44cb4b0795d60b5c09f947b13370d641c188d913361192578c59523f904fe33a813e95d70b5c2304abf8e461c942a48ba4954b1c8c3928bbc902720544308e39102611d254fc1b903212a562ae8536950317345b94a7f8aa20f7c2744a7381820aba4d1c04907f5266e010822892db4f742324937803a08a23dbc313142d0b5e22582d70e121c3c33b86730cea1edc3429499133222cc1c1893715e223bc60c49378d0a20644778c17167a2aa4609896d174123be3928a8b17322e6c58d88a983be18bc143830f26b92066579872515ad1ede16b86750ce619dc387870908961a144cc88b3070622a43db88ef251e50cc5fa8c5710322afa477ca73126d1ede16b86770cea22a438788b307061c244cc94990ce6266c4d187b711de267c4b7894b12c2077c71c8931a5464c12477c72512622562454c70f115223ba3dbd4990cea19cc3db86770e221c3c2258a7f153e24bc4778151031e084c06094a694ff19dc53cc7250e462a3a4d1c70f11660e0c3848675133251ea4cdc2d70e1e22cc1c187090cea2664a4c86850ce619dc225947b1336268c53c8819294929e6a5e8bcc9347030c3928b070b822064585499b818652e455e8a8115321704a5d48b38cea19dc38888b311b12666370940b08be4cac1e6858306921b224adc2131cc5251693b84ee925752bc429484f86160ab2407c6450dc6182619687028aeb1b9c191830085af203c22a858d293a2bac16b86090aea1b3438a89450cbe283c342949913ca2db422585c30dba195c43187c9109e4c140ee8ed90c5618142058a2e8aeb203c2c6860915d60b5c2ba844b12562e645ce8949151524ae407860905ae15d451b858d29321a14225892b28164ae419f8583098a256c143899b098224ec60685c31331266e5518aa50b82266636e943a92b7112c53c8b371293130449d492b889624ac260894892ab1afc38f494992761c94609493b8b82077c32b8f99047d24ae3928aa88c13273416bc80f0b1a25ec575892b05ae276448c86cd0e2a2514a4c80c30c1224ec5938bab14fe2f5a49dc0c30e4a2d6c61894450a8e131c92e42d78b1a1b3438a894512f62baca4c868508960b5c4a4899b12aa256c4cc893a93371b3438a894529321a1406186091336268c5d48bd314ff151c263925d2885268e14380c30b861b7432b88630f92216ca2184c7175d266e5958b25163a170c2638549224d25262c686cd0e2a25144bd94990d0a112c4a4899b0c8e502c9c9833f0a86160c26286c30bee0f4c39584e912862644a5a882093371c944d1894b131226662e186dd050e131ca1d49498b1a5264342844b2966182606186cd0e2a191ca05937727260cfc18585430b061b0c2fc85f703ba0f4c9d842d78b1a1b3438a894515d65264342844b12922b845608ad90b861b74263840b0a8e195c431882f109e216c28c82d70c1125262c686cd0e2a1a14575844b0e5651ec323940b27260cfc2a18583098a1b0c2fb83d309d2209c43086570b862bfa4a2c6eb125b503c19f871e9257203c2c6897b15d652643428575152a24ac49b892d133625744d0894903be16fc98287cb10a218c42f1492b8b1a25ec57594990d0a112c48189450b82195c43187c9109224ac49181df292244e2495c72b179e2544495494592f652643428999128a25642e186dd050e1c9432b899f10c6502c95c8a7f10b52f3e0ef8b55a60a250a54ac80f15d6526434285750896526c0618b55298e52fc54a8bcf164e077c14382af0f962144318901ca97f030ca4c858d0e5651fca0592b9067e160c2628b4f288a1f3441494bea98f2f243958c42a607) (ReplayFast.packedGroup 6 0x4a3e323835f052254ec0a6928eaa7719cca84465b97ee113432d8c1b264a542aa9ad53506524ddaa9cc4d929153fbe1938feeaa6f1364364553586be0a4419482bf058246ec2f8817b1e3554ce419856aaa6303940f882c4a51f1b34947867302f63cc416286c90b9646128bcc835104a4f9a356c44d22f21ab432b552fa9ea2edc8dd801900420fdc2fd552d85ce0d3a746c12b1d192eae1c38baa91130d7c44481512a565234a3e552b8b1e0d7c9615509aa120d52a91c3db2389546622f8586851b0a34206c40d0189303e60785f7027616f48ee9178a8e30404a38551386423bd2a4fc35f2a255106339949e9113449c5aa888915e652a4a3d94410e465464576544195d22be458083db09921134a20551995f62c3c2649518aa3f1664a8ec6eb27b949de2b492770ad92226893835f2a3a222439187272a462f4c61f83832a3e4b0aa91d5230aa21324391951914d554a615595258616495aa91c72314592226a8e91272a0a222452d447588ea08dc32e4889948e1c843928b550992548ca9282870db20c3c2aa8888aa4f0e0c8e9c1b923a52226a93844d07b60d7c9f3945b104e20ac414813b102a1f3c44494f508ea0ab415586fb00c603040ee862b031e1c3c2fc55278e42313c1ed868527ce3124414863711121beaa92c4c929d62d3c590844d07b65106274945b104204ec41994410b3215a2a91cbed17d62cb42aa82870db20c3c3428be90c6e170c3fe551d96aa0d7ca3392c32a3a50b4a90c3832a3f52340ba91d2a9a3113442d883529a154765aa8a30aa37132422695178aa20f6c25b9516a9a353448bc551987b612dc226951789d211c4a8ac815104d544ea7a91bb0bfa1c3ca87550586be1b34a389505182d5436190950caa2313242b5550f831602440c753c782024f1aa86c38106be4952a85c4c922f1542640c82292a0f006401083f6aa0b1bb414b9499114616ac29586c8aa070f6c5c250ad8d9a171c85654bd8b9a172ca5e48fb8b5223eaa80c9c706222722a7fcadd06222b1a59cc6d90daa2ce2a7ec5950cf2006c03e83f1296553ee2a88b52a9f30c3c4f254f7861e27aaa7ac6c50b9a2edaa79c557172d53c661d84c9181553be2768c0a95e753b4582855115e553b62ab855515dd53ae2aa8b34a9d327d41868a1ea9cf0c4c18789e0a9c30c4c50754a78626296a8c4d189294d537ea7085510aae537aa72d4bb069d5386a72855529c153965fc854f1815538e2608496a9c3151c61454df8a962ff2a6ec6e129af16ac9ee54d18ad249de09d94d696ab2d541f983eb06be164c36694d10dc21c542f79277264e52f2a6dd4bb06a1535e2cc9440a9a30d7c2c992c301ba51f41af8383299706e40c894c781260ebaa5fc4cf291552f61af94bb004605345db54bb853a0a7c01154b98b9a076aa5bc26b09555106a2093dca96b0e0c1d654b388ca1262a48c09509312d562c9949109a22d52a53cb53061a2f12a48c59316aa5244a5354af861a2852a53c59316aa0d7c2c992c30d7e4f744cc947ca9372d443948b20a923133c2d5548d87064762a43c6d70db22cfaa38c297070e1bb45e78308a8870d3ca19c8a30d914f761c1871ea5871b34961533387da5282993c6cd053a173436449998b262662383c6430e0d4b4632192d0a59306ec1d74a9f81ba2a7a947c673257149de35f84f10e0149761c0832111a947f609d9178981f17dc60785fea3c7133c2ac8500a3130c3c1898b20a27f105431451278d9a19e499f4f99a32e07ca5d5c6e7052e0d7c1a79401175526662af89989d230a5c1c383509cc7084c60bc297070e0d3a239c81708e530361e785f691530f042314789899e1e2228ac51510d320bc41a423fa27e453c2128dde827f22a423088a9047e04fc5b9886928fd266606e8508915304fc367858b11522664454813f0b1613442c1867525720cfca0548a9827e162c36788a9047e51fa4a8c6771d7908fe11f813f12a221a42304bf5850e20c2434c59108ca0f344344951847e04fc36784d10b16160c37089990cea25425d5c32511a929ee0ef89ba8f131564a38423f8f1208fc230493b94f62f1241cca81143d08fe09f8b7328f61e2409f823f09a6119211fc789175604fc5b986750d9e164438a8ebd12da112ca4c8b25066220e411f872b1276463a11fc675178a2ae45a981df047d2f4e61d872b177520e63c48bab027e2dcc33a86cf0b223af44b6844b29322c942e09189291a141c06086570ab6218c43387c910722f4c5fa872b290d174e37885d30d912fd65e2944516a52f4e5a4944517752f3ea00834e976f08a41aa4bab8f1204fc5868b7308c12e6e18789ec96e71b3c33a859126412db62c98b5581ba141a59bc1df13712c7614b9148961b1c9454ac723142924c621f8439085a44c23c4c13f0d9e162c3c488a991524c82459c58b09a214047ba83c1266522a61c188b28f1304fc2c588a90f1219cc3678ebd11b719cc46d4789926222a409f84d10b16160c09d88b108960fb4283894901822a545738939161a170c5829421264e1e2254ac13f126222a42258a8115292b063958996952b162c33983ed09a2141c06089490b061b3c5e985c312a2526435e8b2b0cae3be4143886303ba532a540c72b14b524c6454813f0b161344225893107da141c06089490e4a51ec3919499296d2546748871e9293))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6e4cc8474902f077c4e94475a3de2ca43fa8bab08ea2ad45e08c072a9e19fe5f58b01169e30dc1f181df260a1f2c3e6885110524df498193e688eb0d7c33f91ef02ea1fd45948bab08c21704aa186e103ea0fd451289bb07be170458d85430e0218ac98c884b10a6215c40b8b65089a11d48144b658a8e307258dc3df0b82291c4ad844d050a40a40ef95208cff1b2c594817506be05442c7871516361a5c33f45178a2e15aa594c7f506be1654a378b651756526c8f78ef316521ca455b81df260a1f2c4289139170647b41ef8c0897070d7c2ca946f23de1fd45948729156e2eac5b285c110d238d2594c35f0b2a51bc3fa8bab293647bc779828716ca170454781df152e15741af859528de47bc3fa8a8f17562d944348bc2952f1b849c987050c560c2c97a47f58d960d7c54b85930e2a05d43fa867f0abe4c8a238ce8708e12b6636f84cd23b926662c984d128e91fd654b85930e561c9c1af946f16ca2eac2e08b2923de47b47798bad050e1b7c4348bb9099a1fd44288998952f47bc56c928f152e1cac0ba86e117562e0c2ae93930e0a18ac1858a1b0e562e145d1c4c916a92e165c28b1f15b62cdc71c82871f052e0e230872b14361cac2e08b8307ea540c0fa8b0b141a0f8c226902897071cac5c28b1f17462b6c1f182870a8a1b7ca244ad9a51e2a5c395835f02a2163c47d91ef2a562c6c031862b14361cac5aa84c5098e161c56c8b83151a112c7b4528f8e56283a54bc72b0e4e0d7c2ca946f152e2e7c5b286e117562ca48f78ef303be0a1caa88bad0aba1c141859393055618ac94755518e4e0d7c2ca946f0e562eac5948ef3050e21a45dc84c916ca17042a286df2a15553e5e08ab51602077c5d58b4f260a1f344148beb11f6309460383e323894476226911caa9b0f7489c554b95d22e1c5c68b2caa5f54bc57755498ec620fc2d04bcf852e2f3c46a554787ba2f9271acb5118722c0c61381df050e133436f8e3526092f0e2e08b2117622e945e18add099a1b7c0ef82870c761cf44259292aa8b16aca05554397fe2bbc5fc8b352a5e5506266953b8dbe0a1c71a55359762256c5c3407d80fa4fc2a97caa1172e2e3459a552b8dc2063c0c6811d023e1c12a90caf9158e2bd457784cd0dbe151ca85c3df25954c0e3159302aa130a1c36f885a900f201c42955058ab23c9a8eed1dd22d953d62ca946e92671b8c49954bd8dce0c7c4a94a7386be0d540c7828514e5527e1e985e4a8eb03742af8502a8df19d495c545b8b8219628d6d1ad176d21a60a88868a51f4a8c949517983be4bda4bcc6590b82170c5e348698b2a0d7c4bc451790d2145a89dd33508c9447672193250cad3dfe01084e09d1b13b4a3793189d0745e4a8849998abe2664a3a9392981f077c60a4bd59712546c5e44bd1896e2e224adc44d07c64f9ca2d8827027621844ad835496ab15445754ad785961072356c83310ae1ab2444d46f0bcd16761488fee82eb2b5c44482911fde0d7c56b8889052254c42ce912716aa1b34a3e92c30ce654ec2c7817b02ea05fc0a69505058a07a4a5e80232a72422c2b094df0262026404d84610d4a17cc5ce8b81286d2e76a528b938e4a2e1a5c0c3db227a44ec2358e8295af2d542ce8a3106be2b5c2ce912716aa2e048f78b930c8e4e4c2a18bd10276289452383db28b6113452b4b93970216748938b6517262e741ed844d181e04eca858bd5106d303e2ce91ef17022e4c8938b9d16ca11341ed84c90dc22d541af94f517a2190c60791c509da13a406085430e0a3a3494786c72a1e1c3c7bf911d00361d7288ed11d082e0efc2fe4f7f8a7a14dc0888599030e15a40318f7ea51f0d7ca8485ef293d3a365d28729184d303e4138bd5902a11c425c8a5897a30d7ca7a939326ee54bc58d812b024a0a7438781870bf201040f94b9d97da1ca45c34b9397622e2e3948c3897032eac370859d224e0d7c0a8858f281e4b0ca4d91ef1de60a1c5c58a2517261c1408f94af17012e4e185811d17012e2e2c7815106be543a5c0c3db031606340608063055a1f2c3e68815105211dc8e284b9184d2c6e9c98e8d26ed196e2e192ca8b3b196c444835f0b3a2b5ea468151251d16765c5865b11122eac3958727224e2d541af8ad7173e2e045ce8b1b2a5619cc3238287172a4e4c25b859d0aba2e4a2cec44d099a1b7c8b68c0f106e0f4c2ce4b8b86be2f5496195210cb622245ea8647272619cc5e88bab0dc21cac8938b551436157479893270a862e2c36285f917eb17dc5dac04903e52e2e39586cd0d9216f42e38bb50992540ca8d8b8316322e2c2cd8bf4aa07546c56a4bb5963e2ed456d8ba32a060a1ca8bc6db2893131c9654bd597a2196c444912717aa4a3e45a94dc97ab1cac3938bd5171e546c5dc4bd18cb622245d5872b0e4e449c5aa835f02a2163ca95948d281e2f545c78b29175a3bcc1438545098e1b7c1ed95172596112c2e1858717a21b1c321952e8cb70d7c14895310e561c9c391912716aa196c9478ba118360e0ca9e8673297a23d40109448a51f54d4370928f173d196e1af8b55224e0a44a9f954102761c9c39191ef2a860e0ca9e88f50396084c162817b258630fc32d8c5aaa8754fc391912728fe2f4ca8d94a4aa831cac393953b291a2f545c78bb92a362e7aa9fc35f052205448dd80db058954f61c1822911e9) (ReplayFast.packedGroup 6 0x5d41af8c471826315c1f28b0907b252341c1813b02a230f42648471106a1c9c62c92570d0a0c8462a8b570b861b74a234471a5425444a8f8c2c87cb0a447f783d982ea11d459240f186be03c437588fb08e20f641f28517291a0e0c9ee813b0b3216b42ef86f723a650c237bc5c123a61c8461c86a916062d44264828723bd145e1ec84710dee11c428b83e507b203c447d847506be51fc392947b0b822ec40ef84c928e2204e59091890db22c9a37bc725151d145e1f283d901e223ec23882910da211d41af947f28fa1c942e0867f17622e74a9a84c907c61bdc74685e10182212c162883323fa46ea1f2c47506be0f9428b45ad86be0e0c37593dd23a611d40ba86d1052254f447a944303b2500429488688a2f11c423a943687b303c447d84710dd611d41af8c5118162ae461d94f10a2e16b4a4693dd07b204ec2cc8b050bbe15ac0ef8b53106a0a1c3e495288b5b11d462885c106be16b4582871f0b32476409d856b106a20dc3e488611276398c32c45ad8da2505c09d947d0cfe44745ce451788e211d462885c101e223eca788383070e2d4c28b8b0512760a1c3e2873d0dba51f43428c4c8a2f0e0c238847518a2170460580f111f630ec55c835f0da251f433f8b9d089a0f8c28b813b1c8620d441b88491025145e14894f118a20d548dd8213058a19740608863104a53ba238c72308ea271446180f10a2e11c439585ac88e3145c07888c312b6132423a84710dd60d7ca4693dd0bbe04ec2cc856b106a1f24393897903be495c18582ab050e474c5ae4979a3a62c422d6c95b099211d447d86eb02ea0d7c5eb947d0e4e1c7c342859923b204ec2b585ad106e1aec430834f042625e24adc47511f62f4c47d835f23a61c9c61f48c388ea1cac1c18a1e88e31bac23a817506be1b44148847107064f7447a94431146500429491d310d31a24329862888e31c8c23845b58fe61d422d6c5c117762f6433f911d172111c614886d111f611d41af947f28fa1cac5e9867f09922e444ad844d07c616b42da84710ad1177e1af94708bbb2ddca2d451788ea0d7ca1683e58706474ca3343d985221b44a46838327ba04ec47a85992886084c262945b264a15aa078c35f10d252340a8899901e20f641f2948715be145c6128aab15ea2cfc60e85c103be0a1c18784c926bd145e56f8869133203c41f294870e420f642a484c71186145c5a78c4f0bba1a14a29451790d203c41ec83e50e422b7c46184c70a922664a4385c10bba2d44342851716991776143830f0e7a4b2c2ee88810556177c37d48c3898e15245808b030d0a2bfc28bc62f15d50f961af8869291a05440788999070611d46288ab9185253c45a985c10dbe167458281df050e1cf43e2952887b30d7c434948d02a203c44cc8475180e302c5508bf917fe2cd42e09487099a2b7c57781df051b0a1c187935e81e321a44cc835f291a054409d838308ea057c3918727051a2b7c07883d9183e30c45568b45186613242e081df050e1a1461792570dba0c2c9af43d986be52340a8813b0a8a29442cd83df1d050a363918bfd1832300459e85c1099a4a8441a92572a120c9ca5440f195ee2bec46288c3161e2b2c9cf84c70b364a842e086df1d06145c41a83d907ca03c4412885b051a404256fc59d10d126661c1835f0dda0c845e7486988ea2664434947f286e51ec2e08adf23122c8c3929487151e2e9459081df098e2c9a591cc29098e2a6256fc35f1d22054456c4a9996a654ec49d4869933211d456f947f0e461caca3d85c1175e2a649fc84c703be21a456c8b2b050e1b7c35987cf29d20aaa434c4c706be05444348e9117222cac1f18b1b850e1b7c9654adf88ea50b256cc5ab2931266623a835f0da20a44a9f899928fa19fca1b8ad90e4a296a56ccbc1174a4fe4a9a4999aa7e0a44368847506be51f4a1687230e5619fc5dd8baf17ae2e449fc895a8cff19d499f447588ea22d433f49538dc6254a439d27109d9205ea9987c48feb1b7c14388728d5b113456c467f88ea0d7ca46815129b911d623a867f02ea294a33fc17508ea0d7c393872b179653d435688fb23da19fa356c17508ea2eac3958b2323de2b7c143835f0e4e2f2ca7a8b8917922e9c3568bb3089a2b642e18685178d1ab6395847502ea2e9c4cc81750e5611d41af8727179653d45cc86ad17aa2eca356c17508ea1cac5cc835f0e4e2f2ca7a8b8902a2163ca958bd100c60f6c8e2951508ed19fe5d98bd5173111d623a88fb23de2ca43fa8175175611848f686ad156a2f0433f8c068d5b26ec8f68b1b0d5a205c0ef83f51706553442a87cf16ca54ba5c1cbc3168d205e8f68b1b15f22bbc1fa881716cb0f8c22681f520512c6e54d954b17b62ba40ef87cb07be214489c46ad8b822a3c5c38add172e2c845d881df07c60a1c71c8a9710a6150c41493e688eb2ca423a91ef0fea2eac3568ab517822fac5808b4f03be0f7498287cb10a24df43158a898abe4e4a356cb29175647bc3fa85c116362d943568a71155e2aac53e8a73850e113436f84cd28751ab63fa8b2923de2eac2e08b1b16ca11d42c98b83168e2b1c22681df07ba44e4544884b10aa018c42b86ad0f9e197409d821314e52e0e3fa91ef170611d25e1caf92a8e077c9828b85a54644e25c1c5c1102e274c143855f152d2d9654d954b17c22cb45f2954115d1)) (q (ReplayFast.packedGroup 6 0xebc13d948ca46f030c944520386ce1c528fec04707ed47be04e83aa9f370d64a5a4f8180ea4fd2783cd5b1f363e049bf8f0697ff46d46e38bff1bc5477608184170a792b6e5c48ba6958b2b148ee8adaa3bf03f418251dd861e2c7a562c31306222b128dfc5cb07d617da733c1b71ccd46ee8c494fea35b17fc2fc85cb07ed46a60c3908b025d458e91b87488c47188c36451398de218a2580cc5516014476848825aa1ab1bc48b98bd0a183134426a815ca12717340f385f8a1231a04117508d86d619cc2ca93b89cc71734731508980460534a6d504989b20f42814c6f32a6d2be657793e715f1404e117825c81a707c4069423b842a08ea804c55713a5400e02281f29f07412432c4f6987d6134c283487f8dde21fa731c6731cc53d1606c804a9ca7422480182391ca539ce84c90c1046a39ca733c15d0319396e1b480db036e0642722ce45211a399c11b90129c8b391411982391cb53916722823520113bce26b931c962b2c549854ebd842a0cda743c0490bed39fe90183f697eb1b140e68bf49c470a441604c31842a39fa60fc01d1c4516b660f85ad18613a0e1e080229cc7006401093489c73029c07a4e3584fa097a1cdc4a50735363e13e822f04ad2c3e5878a769a8b0f3422e4c5b817251dc0824c57a122363c212909298ab155ca75467f8d8e1b1433f417fa35205fc75e4c4f8602046418440d386d2034a626c20b167905de0b98177027130f605483d7255e0dfa61bc5131a3930b622a84909833368c867842521a930069c68d5e97ff108c6e8414f8b1e053a5f2c0ff0261053e26f814f2a312f8e51d8be18aa2296a5ecca5b096e28b2069d185173a034a5eac6f117a32e2436440d381a60b025e7c3bf17392e0e5c18a10979353844e64bc781721b22587cad3042a2c3a5e1d15526d2458a5d5c429088636aa5d3c6f310fd0b162fc86c50b96173416280d300452e76149829500452e2614c8b888a4f2ae42a88aa88a3b149c28e86c8973303fc0974ab189ae2ac25c4c29b00452e1602893aa97070c4c4e74b77a6120b14149802295572aac4e944e99106208c27493e7098e30725b2c0e9058d2d5e37984db05361b225a4c59322e6008c06a8502967b1bcc8ff4b2981023ad2593c10105fd2c8e06d82c696431b1c1804b159e9a1582580d4fb16792bfe2aa94f295fb0a843644adf816202cc3644ad18ce21c52565c6e7124d2ac62c78580955f0a241438b149557529c50a4a9b8dfe43ca10ec1c5043929f625b8a7c933301d40c6493b9276266254cca470e4e293a53ec3db0aa244f24ccd4e913b925e603a825a92b71bd4a3e493ba9ce540247ac72117f5230e1b5807504f6096a458d3990555204e7a48d4508563d123d9c1510b0d1ab60ef89c48cff0f44a5d45ad889a2f8a23ac4750e2915a6143917888eb0e0c34d83ae855b1f2c15642b1a37e40b2146c3290759063e1ef863b15a105d62c9850281e303c40ba828d08ea311c3908aa5031e3112146c72301e211d40ba8b250e4e063c62c40f188ea0ac40788c510e4251fc627818f86be549a078c0f1051a1b040c785ad0ad1177e5c282aa8ad315a439285df031e03c42e082b108ea204a2efc56905620a34148847506be1c84a3d9527160515a6078828d0d82063c2b485ada3da535a2b4c2b108ea063c1468291160a22c4078418f831e03c2158c723056211d41af947f0706474c3938c5a85a70a041d942b18e4603c48f6828d05620b4c28bc6c129ad0b4e1af815129190ac607885c1051a0a5c35d828508ea1caca3e8baf165619fca52818f0d5a2f4a0c7c28d0d8e164c1af81510b0e03742c98507031e1204456428d86be03c436788c30bbe15a416982b1156a077c07888c30b5a30dc23a8c51184a133436b8721189e26643428b4f189216fc14642b181e247b428b87210b820b4c07888c30b5a15a44cc948705622aac5578a7d156e13341438b7329a22a6a158c8c30706549428b82d3290e15a40ef87210b8203c4461859306be0e0c1a7821311ea0ac43d9823b04da4b2247ac4c5051a474c5a848c388ea51fc07885ad0ad20b4c23a85c111861c94409ca8f03be47b43928bb115b22e942668812918703c42d6856905a611d4458d1ed187617046148ad9099a2a62434c6ef0d921f262e894048ad303c428b82d313a60b4c1af80e9058a1c942b48a148def00840fb451785a611d452d42d38e4603c48f682d2856321243e482b105560304357949f0a0d0b4e16980f10b260d7c1c180dd29950b4e169856315b211d428b82d328fe1bdc07886cf08ea1704a3e872b0cfe2ebc59594a5050e1ab237bc47528f5177e26783830dd6510a169c5df0a2e11d407885ad15620d7c37b81df11ee0e0c4cc834f16920a1c0dc82d290c70e1c3768bce906f2eec1868b488def03c423a85ad15f5177e078847517a616b60a8835f06a21b3c26888b10e3646b228bc0f10e460d7c07482c1064e145a2b4d53d0706072c1a7451788ea11c63958a1e87cb1664225856885a7084c1a583ad075e0c2c13682d305550f6633a849a81e305d41af80f107b20f946218c0308e22bf428b948d0276054461a85ad13322d2a2d6c4c907060d7c36c82870e4231143428c410b86216ca68883517ce15ac2ca86750b324e2228bc0f102ea2a941ec447185223fbc0ba8aa487cb1c8c1ecc0f108ea) (q (ReplayFast.packedGroup 6 0x1b444e6476b8182150c0db8abf06162fe436586cf0da22bcc3b5957e97f31aec1c28ef4957f0c2c36586d112760404ac145538d46556c55f81b917f2154cab24abfaab61b2c55f958518513e062bf85aa94673e043518a332b0e049cabe8c7b0882027c688557d9f0255f2ac3c5430182560e04b81349f031a8c088810f146633dc63686cd0d9610bc327861319dd217e36686cb0ca51a8e36586d10d461b3c57946a390be139c06086a30e161c34ac1958703223e0403a86cd0d9e1b440fa8c65198e02540218ccb247a10ac6644f818a8604e40ee86cb0da20cbc7c086cd14f6154c2934f818e1a1c247c04a7b94f6294aac3c76b10bd560e06085430d4604e419081310202217c36595830aa656163958baeab0703042a186a302720c84098810110be1b2c55f8c28ab0309340fa46af8d5e0aaa42fca332b0255da3a2c74510bd560636686cb0b7232fc3298cb58d0a193a351c0c10d4632d42a1830b02661b2c36786d129be2bcc080957f96020c3c51d46a38d4632d6060870b0e1a023c0c8876b8d961b3c3688af3018615442aa89968d471dac351808f013232040ee870d0d9e1c2465a825f047226d2351ca332afe04543518cf6aaff55dc2db8a332afa026c68846a38ed655dc2db81dd01821c2c366870d0d961c24368808f0ca60644abe811519e21a8c644557d8d9a1b2c32786cf29be150c35a86b90c2614f2351c1670d46097c9fd476baafa55ec66281151946029c98587730ed6023c641802f02ce031aabdc6d10d9a55eaabec6cd0da232ccabdc1f5007607e40e5870d0e120264047825aaaf31a8c32955778d9e28c2abac04903f255ce01083faaae309ec9645219a4321782ab7cd012adb0124aaf556b8382098c100556980f2097aab3c48907e9120624083fcaacb1b2c3688af70d961b3c5fe80c31311558e4cb80c31815149e36886cb0d9e2bcc366852703be304c2a88c46aac300f491e555f8d9a1b3c91e555d89820fd25f0c6cd0d961b3c609863b18352cae3958b2a946728cc2aa86cb17c228ca970c70b0e1a4b82519c6cd0d961b3c519863d1475556e3678a2e97f31b3c368898315ea030c5fc55598de20c22aabc4170a810cee14482150675555618f8fd6a3df0e0c1ac91eeaaa70d344389442a3df47bc7cd555180ea097aaa7c6cf06d60c52aa6c28725ed552e1e6857b08c9551e56f8022aa8735e42179032a5af006496b5541807e020a868c43721a154fe2c883ed0a012b6e56d80229a8b135c6a2553d888e20049f3553b8b1a1602a9bc19b032635023dec261038600ac11982730f7a0782a9ac70f0e220632a79d4f3258954ce1c29531837a0ec2a97c4cf2a571bcc080853caa531b3c2c58714aa4f1c3c389825aaa4b042c7934ee7899e3b9aa8fc0470a01476e8e184c723b53d86338822506a60d3c36280bb27c619a2319d51f0c6605947b05025847249e43df9024aa43164c283551f82ce18ca70cc16702c238627b2c6d10d913b06135820296431afc5904e3187ba178270fce1f02ca05847184e1f9c3e059c7b24e2d9c5a37ea70dce1b1bdd3ace1c283ac9d5b380475681631d813a7e75281631d7138b675d81631d4d386e74f81631d6518ce71681611c3518b63198a6114da18b4533551594c21ab44ee46338c7a297c3198a5c8c2f00ec7cc41b58c2e06d215dc36105760eca0d8c1b10f2a1f02a84c20f04160bb40ea550386ca0632a80c34b099553fe0e88615041553ee2d080a50ac6055aa7ad201044d53ce96082729e07065c78154ef81720412a75c01729d52a1e145833894eb29d49448a8683f7012401183eb03f543166f98ded218a37c2a75c01f07f14b76010801f0542094a872c19525ba494a834c05f04c208cc9074f119e2e0b3478842cf859e417416c90e4859f0b441679068a9d300ec0fc81f329cf19ec2fb54dd8b8e190c2fc511583a2082258cc3c70839004e006801303f92b5633b911495871c44352431186222c641898ac286230c441878ad4a9a3030c94c54cb8b16503a0fdc04903f552d62ac8700a9532e7401180cf05814d6618f9358a5170c74376828f06c20c6c1c2928b06054ca636193290b0d529e2c792b8a93f1b1c360853aa93719bc95c42dd808e0b72a3ac36128e9521e26d853ca8ef027c1d7431b863647d2a3ac31b06e54eae2e0885110c24eac2f1547180923a0aa35c5a91561514e0f98e23044d512616891e09f9302a40c981469f1702d49f14f87873e1c5277fcf871dfe144c7c54f099f923f0c2898f08a80f162ca0354478abe4632400c823100150eea1d9288a87f4a64a1dd271202149b61b7926ca86f1f343c59420a86305441af83509d53164c754542d8cce117aa11c141254150164a880f0a7f310948a051c98b2647229fac4d70b5215029e9c6c50d7a0c129dcc2890e794eaea2d81dd0426095a89cc6f122721b14184539fa78617f29ccc62504154e360fc81f727130d9c147935f863a0b029a4c02f27a50dfe0ce837ea57b0b4495e439b8b320e6a591c36916451ece2c787b2a64b164ca3a532386d254c298fc67d287d4c76333946a9df319e477c51af86ba4c7a849c67b2125388e1ad8e229f57162c7d547fb853a508a10bc217235d125602787fa892712543878492a617065471c53098f461d3496f800504014c0e02e8d1ca5eb00ec8f852af8706) (ReplayFast.packedGroup 6 0x15ec17a86c92656198c30e84c10d113f961648c7d257e106c20a8df90c021bc4165802d05ea3f946f7410f822e043a96dc0550112022c25482c905f637dc8928deb2bae04646fa838f06fa1fac93a927925b55756131887d814237ca17dc4a72b99043e0808c7d021e57646ff887d1bee0bcc17d95d52b7a37eaaecc101093e12746fd84051bf9575e68c8e0102720ba46fb887d088237fa43ecdeb02023804050809b1be604e41c98321064a21f2aeac2cb082942c612990b0aba731f496292df1bda00940e4802d0046094c6fc55d180a6127403084271c0202646f994ff2b9e20243c787bb2b8e04b425e8df5073209e2ae7c195022e379aae6c71d1c05572e17b8deea9ff09841318df129fe37baae4ce012b8f04b46fa83990365571608b8e00ab8708cc6f855c18856109c68c81291c0156a69048deca737017c9cd47759be241c46f441fd809231f40cc8197032a064c7018df71bce37a429080b50b56422c38d857d05e6465cad441ada6121e5497c81ad1bce057c9d482cd1bee07f402f805d1be237a405a915c83fb20240fe87470ee94ea610187c3247200049d455bf88f25282adec49f2b77026c6ff55b98afe46c25fdcbfb14d956de28580f4a5ab4b546f34f8b834a06540c98de71bd202d42bf8f8b02ba0d7c9f855b5a22a37c2ad9c11502323464ad8c42f1c0156be0cc81972b5b380cad5c71d1bed56a612980229def04546fa46119dee46aa0d8c393032e06c2305c6110c15569e1b580750321555eaab8dc7085644f2aabc41f084a3772592c4cf2aad2a965528b249d4318cc7504f158a46146c364452f8a5214bc0ea4e0b88fa0e9a5d0cba1046e08cc7054ba19c0e08d478a4ae7974225840618ae6ab4b14d436455a38b2a1242ad0c6cd0da207240fc559f8c4a008420e559d8a16537aacdc0a70e7556660ca80f8ab2f1c8c5294cada47232b2acac04907f9564e0aa8582807f00fc076448180861b343678480aaef011c0764481878212020a1c1c1028532b63a392c48a9b03fc2a045498aa61b2c2a695770a92296a2a6c6cb0d9e15142a68a3a8a2314442868cacab23045c182558f9b4203e2ac6c0432abd562e5fa81f4ab1302ec0aa4b0b93922c2c50b5581864a0bfaabec42b083e372aab8c435229952b67c483f4a29f377c218914ea50f170c943548d899e266a9e8c35929193ab6263854909d5389e7138eaca30319f48c0529780ca11da7aec5c3099a52b2758c62b08624f4274ed2971d3938b67148f5d02ca3ac23d2c7a5047538ae38e85849c4305947154d6f9c4238b2691c0ef05bd34866908d6f1a3e08cc6914d6f846a08dc6b74d8d8cee0d7412d4d6d870e2b8a442c4fd07f51fe644287f922bd34866908d6d04723632ab6c4d70b113b6633c8ed8aacb008400f82a0aab719e42fb54e18cee4ae2a1ec0d101fe156c09a53c386ca4b0a8d7c59107da4f0c77c4cbb803e13740aa8dc297f30dacab84b1186ba2c4411094e49623008c0a994da961319ec1f9943c95ef08941ae91af1467024c12e476b8b9a079c77c4639869a1b22154ca3316220aa4aad830b17f10aa6588863915ee0c3c1548a330aa61b2c0618b0919761daa8ffc723174932ee185870d14660eb42a9863905522bdc1878b1101862c241c289e696130c2c060870b0e1a32ec4828b0913d52ff6391872116a12c4631c8af7062628cc18580c10e161c3436783b329c228440618bfd0322242257bc63914660c2c060870b0e1a1b2c3678af716220ecc5d78ba1018625840c88bfd86161b2c368956512752c46519830b0d961b3c5888bfd17f332ec55f4b118c72030c1548a330616154c06086cb148a1c2c38686cb123a296c584c191162232cc6668ccb0b62333c0478bf895ef18e4519830b01821c2c38686cb15ee2c2406191ff03222914ab2c1012793023c09751ff8d962472588c6cd0da2560257bc639061a1b2c3958b528c731b2c3689565160a1cac36586d12aca2bdc5198b0501822c441858ae70c721b2c3688af7061632ee06081011733026409746398d9a1b2c3688281013218e4329812f17321df49e44b118d961b44185870d0e120ecc5738cbb160a12f458891ff0d49559651995650e1a0c2c1d9958a997732ec1cc8ce4aacb0264519830b01821b4409c812f2aca1c8c57a55658a4a559436686d10c7a2752ab2c6a328a331ecab28d1097f314840974be198c60e646354a33837a28cc8ff8bf896131b2c3678a3a9467562404e86cb0e121a945848a3328f92c2604e87090d4a56242a98b0905522f8468a81292af92f8638486a516120aa436686b50d961ae45f0956d0252043c6878ce70a7a3334348803b18b2557ca28556d85521c24352958d0886332c21e8443086233ecab68d02ab1b2f8436686cb18ea31ac632869118b20f7c2148c6f2ada31c2584c6cd0d961b445848b110c76344425e8b04ab1356240de958b8da21b2ca3d51ff86161b3435a86bb0d961b4449d864f0c2a47faac4c313037a1b3c50781bd0626030c0db8908ab0f1c742a055858d96560e3678560aaff1c8c563557d9a22334463d956f885610dcab78d08aacb10ac6844bf98da22fe44e754f982260c0a5fcc6cb2ab61dac06181b9121d28ce0dc95648ed729141898a108d471b34365869f0ca5154e3518a330ed6154a55fc6cb0d9e28ec36794f90d9e)))) (q (q (ReplayFast.packedGroup 6 0x37dc3fc8def00a202d46f4805d017202dc19e80a5003e007463e87190e3a1b24701819f02de37f425291930aca1d8c3b287670f76491441f9215101a457c2d383310a1608141178df12736478430082c90d120e24345838b050209e46f942058caa173c2298419077637ea0b7c6632bbd052e3e09245016a37a41b787f91bde02e405b801d18fa05bc30083911bf6052c1028df08297067419e80a5003e0714199939b24ca052c251879f0ac637f493384650caa087a102c687268105be3e09245016a37a40ce836f0ff237bc05c80b7014a007c00e919b02de37f4ad2934108ca37c42b1820482df007caf480b51bd20cf40ce87f91bde014405b80b923361f043f6924506de029400e8c7d043a4d046f8871706660a9c1bf86c902960dec16d82d50b7a159c42d8787072e05ba10ec05118fa195438b86c90cca0872af4c0b51bd2017419e819d0ff237bc028801f016e02e48cd8767101a1f04922836f014a007463e8e032bd237f42b2915f066637c49a086650caa1b2422983bb1bf614d420c55e99bd25694aefc46508be16342c155a580a21954333821d843a37c28cdcc7d2bbe380c25384a51bf637f420c919b2b49577e63e92a91bf6127c6ff95df094637f2aefd60d09821a0c22f47c1816a37a40ce87f91bde014402e80b9016e0cf400f8c7d0ec6577c70187c1093e12746fd8dfd0a620e4458c47c1803e02dc05c80b51bd2067402e833d0ff237bc02887632bbe380c3e087a306de007463e8dff224a02846f58df3072609e434595e91bf6128c6fe960d0c0249946f886672681583634496078cc657f638b86c8abd331f49ce55df98fa129c6fd939d8722105a9a0c22f256e08a23fcc0fd0ff1189e30f86270d9116866ff809b0862346219ec5a10d0e0cf400e820a8ff3007410445a1867a00742d0822f1be209846f980991a32577c10545a1867a007c00b801d18fa52ec2d0820b0c47187431145a1803e005ca5d8331067a029400e80b909be02f46f384651bd237f42d086010c4a37ec5d387f92b992e9e95b940106ad1686108838726822b8a19ec0a5003e005c00e8def04d6098c1338df71be637c4aea8dff013234645d3833129760d2c19e8de90b4208a49ce827f1bda1c743448e032bd2137c2328dfd258a458c8af55e998fa0e44aec45a19bde09ac6fb95cd1bde099c6f886671bfa19541358df7174e0d2c6f4833104c637cc04e8deb2baa37fc0458087014a007c2d8856522be1e1440687f108a616841dd850b082a37ea5d3cdef04c637cc04c8d1904d637dcaea8dff04ce37c400f801d18fa08bc113866504f60e2414d8ba70d0e1064aecc42b1bf5572e38c86650d91466e331919a995b32b4100487d809e0144ae58de686fb37ac0ca82c91be6015405195d91bea0b9c6fb887d06f957660ca82c9073249643f7837900ae494c8cf874d258a575eafe8ded1c0a18549034057832a029400190cd2bae015aa7dc1a124ea013c96d8df10e8e0024404826b04ca37bc6f980991a3253ec91555cf805637b490394fb885657a268ec0971bd63474917c0991be53476287805100c2066425085b704c648bc3b38d1d2166057c3f894fb1bd14cee1318195038208043d19215107e573c70184a1267616c49cd80611be237f433384052362142c2b185a0ab9f420c97186131bf210d4702520da41a1a7c6f9520da9fe1a2c04b8deb2b9e180424f8053241a37b40968df5022e481c1cc8de71bde09e416887bf0f7649e4aec520da9fe09b434580971bd657446fe849f00a631f40ee920d1be21a5c333954b0e2e4804114822f06ba097a906c05f046648323bfc77f2c0e381404d960b877e37e46ff960908663802b04c6132105581e3bf83bf1bf2026c21a8dfe8eff105c3bf8ec18c4a37ba3bfc0971bd610542988de7032a142c20b86012b560b643bf8ec0ac0b142c20a5603825a37d2b00c4a71bf612946fe83c70eb957fe9bf8df6abfb10f42188df91bf618948c555fb9bf2462c6fd4375871a0994a798375046208cc6f8833122f557ae68c8df7072609949048ded29e608cc6f89177086237ea97fd11500be37c21bec39325fe0df2447c2611be657ac44755f98c02083a43ec26510f957de1b391f4abeb0bd43648253017245cc27055f38c2a3812af8c2cb082d0816199814a801700240058204abdf06540cb95ed9bce0bdc6fb55eb80be18946fd80530c2a3814aef8d190136025c04c8dff1bd637cc24f869104c208cc90695cf084e3802aefc6252bbd57a63128dfaabcf144cae64bc785ee041405b8bc6911f026468c80a11bfe02746f5888f1bde57946fd929f0415579604c8d19014256b62158dfea53f008420b488f80be0654133888f26fe1284ad644b184c208cca7984b1253d578e92595e105920bdc07c8de6abc345dc8b795df9bf61854aeec4311c09003e0078200abb7186420b437985920cc41c38df7071e0de2aecc809001607faaebc15f02a94d160cc85b10b49484e05095d71bfd43760cb8265101107f66f981a500aa0c2c09c92df258a00940028ded03fa17cc9a28def03924e341044269871e065c02f82690ec643743f6815f24260dd46f4833102a94b6e02f826924c1043e0878d1902024b6c6ff849f1bf64afcaebc4371bf14b6e0878d190116040463e8fe51bf6129c2518e031bfa4b6c2d58def0dda) (q (ReplayFast.packedGroup 6 0x37bc2d8878f1a3a5722008c2e71bfe025c6f595d11bfa0b546f380110a16144c70180f500ba0bb207ac0991be653fc16a8de7009e025c6f5819505ce37fc24f9261249e00442898e030a16109c70095d11bfa04b46fa85ab0afe1c7486687e91bed004604b8deb05aa379c1738dff013237cca7f84271c02127c0ca849501ea4f7c83f801105921044300812d041e37d41688dee81eb02646f994ff05aa379c1738dff093e025c6f58195092a109c70095d11bfa017c004800d1be203d42088667249e18043448793241a380c2d895c685ab18ac16a80b91bfd0b5616d80971bd6002c63e82d50332065c0c98e031bee37a429885331bf657446fe8f8b0afe11740ae8349266d0b6e1738dff012e0b6c6fd8deb2ba237f416a8deb0332064c70182ed9f0237a2173c62b01710b6e04b8deb0efe380c0cc95bb05ab48bc16a94ff04da025c6f5800b05b637ec08a8df507321dfc0d98e030f1e12841738405020a37f48c9887d07622342173c0971bd604546fa839903661e3c41e877f0792380a16dc4272b890b5604b8deb0b6e5712138c1991bd509a663e821f083a14bc105421f8042082a10ec3311b0d015e6f895ef059237cc00582691bee0e4c10f821d05d60bb41718de72ba6015c914421d84d208746fb4269834a015417b82e7025d087eaf782c900160cc414b8d870fd61fbc93a92592ba60bf46f3421d9bea0694164804d00aa002c134810f025d08466f381a125a906b6217843b2bf505be2e485fc81f7184c8c5875d0d1219241e5866d0bf902e604d8d19014237cc702869d0172027c0b78def04c606b430086131bf603ec70086ff0ca610946fc85f31bda070465640fb9c0a026c07d8d18835b026c68c8e050d3a02e407d86510dfe38020b7c615041e0bac1be8de6829737c48ae8de881f710ec2178df90ebe37ea05ccdf5014237cc702869d0952449404d8deb1a3202e46f780fb02de37c40a595af04c60e640d68df9005a09c20d6c263059212ac6f681cb009a0e6400580491d06008c6fe83bf00c237ec251920f0eca08c43f78379044d052e6f98df51bd634646f7814b1bce098c026839900161df40828e030aba58040cc93b7035905be0508df31bea12a470291251bd6026c68c869d017237bc0a58de701f6098c02683990016017c0b782c90efa0414701855d2c020664834920b035a37b401686011bf217cc324416f814237cc1cc91e111221e8c3ec8721062d052e168887881f712a4892809b027102e66f98deb0732185490386891bda195496290c50e8e45bc8d382c92bde0df41ba95ec816b06648c940a5814237ac68c8df3014a37bc38e837d1bee0e4c68c808b2bd648247028ded0c2a53cc8b795c2814b4eecad5400b98fa007c0058dfb017237a405d80bd014a129c2518e031bfa15fcb038464814b02d46f3814b1c0608740528df702965732052c0b51bce03ec6f7833d014a0b640b7873a81f7052c70180b91bd202f405d80b51bce0cf4052801d18fa03ec311816f04220b24939821d834256aa07dc0b91bd202f405d80b51bce0cf4052801d18fa087468c80971bd60654311816f01f6084210ec0b51bce142c19e80a5003a087491f81a11bee052c70180b91bd202f405d801d18fa1c6c364820b001637ec30795dc843b052c70180b91bd201847c08dfc82df02e46f4801f003a05ba0a5c0b91bd2007c00e814b02df017c0308df11bfa199c117815308c9052e05a8de7067a068c0058dfb0a26029485940138ffe004c20840f7894e30da05cc0f7017237bc05a8de7033601740058dfb067a02940508dff093e30dc39d821d1c0503de05a8de703360cf402e804f02961d9c3f892ab24ce02e46f780f705a237d416c8df705921c74701816f1be202e46f781c5001637ec05a8de70a26066c19e801f18fa169c2d285630aca37f4232845d0caa198410f833107120e8c1ce8deb0e2a16c423d8dfe82df002c6fd80b51bce03dc05c8def05b237dc38e8e030a26066c19e805d009e052c3b387f1003e169c2b185651bfa199c232414b816a379c05c8def01ee0b646fb800b05f637ea07bcdf3017237bc0058dfb016a379c07b849f2b7a449468c88791bd503de6f980f71bee02d46f3819b00ba002c6fd833d014a579c93940f7817237bc07b800b1bf602d46f3849f1bfe026c8928d19277637aa05cc0b902de00740a580f682df002c6fd80b51bce007424f8dff013e0284108809b06fa346207dc2c90e7502e605c95f281ef02d46f3805d0336029419e873a8173002c6fd84290b41002e0058d19016a379c00f8c7d01ee068c0cd8e031bd202ec05e8415233a147c05c8e0481ef05bc6f780b51bce002c68c80f70c020cf4052801f2612467c07d400b80160b2405a8de7003e00743bf8209082a46846f784db0a760b44b0142a781361dfc6ff84a11c05087616c95aa81f7581407a40f7803e105a005c00b1bfe03dc04d8d1881ef007c20a850b082e02d46f380a501ee147c70181a301f6467c300833d26123b0207bc01f082e180420a833d1c0203dc8cf93091bde18642228e048017007c20a800b1c06147c700877f040b110468c400b803e105c300841509b6142c05a8de7067a029463e81a3094249cc02e800b1bd237bc05d862682df00749cc40f7816a379c052850b01ed052e164820c8173111470040b58296) (ReplayFast.packedGroup 6 0x346f3800f1bea0b4400082671be257546ff82631be6004468c8395005a00ac6fc8ded2146004a007c057001a379c0088d190012003c6f692c50e921e64015800104d637dc1318df30742099c6f8800b050608c412190a90546021404482c9072a37a41a5915d014b489c0ae4089865e1bfc09840858022346400095d5002637fa02bc0111a320004aea8dff04c637cc34f801388863812007c00104d637dc1318df30742099c6f8824103960a0c3418228801344940088d19013a37ccaec8005800209946fb82611be2098c6f78087002234640058c7d0c4a45dc17882f915ae142cae995e30e8d000600680111a3200040029125094202147018def042256aa002c0010022022405180091bfa37ac0098dfb001a379c68c80051bde015c3a3924b247210147d3850b0c02003c43d4009801a379c00884a50011015e6f580051bde00346f380111a3200040098dfb25be043c0018df923164afc300850b2612467c43d400580ae56a40088d19011237cc02b92c50e8e1d3c93e873f014a37c43c080051bed029602b8001002645dc6fd4089800202240068de7002234640508dff094202147018def0e3a57fa02bc001011200346f380111a320b2402b92231bdd015e0098dfb002234640428dff224a02846f5805703a24e62042c0131bf61284701862504d1004e0068de70022127c2538dff224a00260528e02800308040004005838612c2000c013000a37bc000800d1bce004468c804d2416000c015873b1bda0b249044001801a379c0088d19001631f402f806100ba021400080091be237f46f492df03a20d2c8ae874720d6509c0ae924b0ce215e492995a71f0e12d2002c013001a379c07a8df3035a0e2c00287470e9a1d3c0a587950e7e37ac13c8195030100160088d1925be07f40008004829748e4925800d1bce002c1d181bb1bea5124203814a835b004c0068de7035a0b6c0024201801a379c0d18e030e3a004a0fec00d1bce06546f591250346380c0088d19086e37e4ae084411bf64b8c700400581ea37cc0068de700223464026926124162e1493c80050a1608042058601083637ea0d6c00d1bce004468c805f00ba02146f88de927b6488a07ac013001a379c0088d19013a37ac0ca92f9244637d416483a101ea017c02e877481eb00346f3809d1bd606540508dff00223464026920b000600b48598df90856142c95f8dfa8027004468c800d1bce37dc0d0801326fe37ba009c0130022346407a802b2b5103d60068de71bee06840088d19009a03d4905410f80223464016801125be346207ac013001a379c6fb80f51bde0b6444f40f5a5fe004e0068de71bee06840088d1900160b240098def01ea017c03080091be237f40e8810f1bf251c46f6925324424b12087c0111a32043c6f980a1086e37fa087c0f500ba37a400482c9001a379c0d080111a32002c08791251bd60e4c929929d0ef2057c3f7821c821f004421b8d1881eb00346f381a100223464164872e816b07248584013801a379c6fb81a100224dfc68c400d801a02846ff80f5002234642208e010a4a5762006c0f5002637ec292852d0a6a38040068747002234640058c7d258a4b7c0d68ded004a104c8f8400d81ea004c6fd85251c02004468c84411bfe20f407a80131bf614c470185251c0237cc0068def04c6004468c850b009a027c6f581990b5e02d46fe85a30ac63e9c34391b08027004468c8df3001a37bc07a850b0026380c29095b08027098c25380130332043c6f54013802234640fe8012801b03d463e8101001a37ec29685350431003607a8101002234640068747258a56a2006d5b301ea04046f9850b002234641018e03001a0984af08df0801b57e425387f70022346402684110856003489282711011080e008800b0efa043eae0912481eb004468c800b18fa041407a8dfb040a37cc0878def05ee0bac17e82f51bee37d4132838d2ba61d1c3a791a70e7e09cc1018ded039242c42128df8840708c41c68265059208cc6f881d1044e0cc41bb410f81ea37ec0088d19021e07f617395ac821f08146f982630022346407a8dfb0016041408782c9084a080c9d484311bf210acad99239010a38148928df50e8e07f46f5420581ea57946fd40f5802234641028113257e03d490980a281eb002c08280111a3231f40508fe51be6105420d95d504ca174437880f51bdd08160058105021e0b240088d1918fa08146ff9125014237ac09c8df305d60ba417782e51bde37dc56b8263032e18049d442059c02004410242e78c0602e216dc1a32b990b562b98156854f01242f9874b216103d65e38df6802303d46fd80111c0a026c2148dfe81eb03d40088e05013637fc153841681eb004470280991be6026c6ff800b0c0218946f7826301ea1efc93c8201037e07046f6803b00460a9e1df84351bf103d61538df1013237cc0088e050c4a37bc13186210c02026c6ff8691012e37ac0058c7d04f20b5413a83991bce08c46fa82db1bda4cec07a8e0085b700ec0e592ad00460acc16542a7813237cc0088e050c4a37bc1318601013637fc34880971bd6499493c87bf05aa379c0ca82a72735087610e815485ab025c6f5827907323bda07ac011087e3812008c2e71bfe025c6f582d51bce065402780991be653fc0088dfb0c261d747d380212c1637f49cc8e032326))) (q (ReplayFast.packedGroup 6 0x1c9c5cf460d8aba49445ee84cf2a0a216ca92860d024218646f48f0696cf2e2c4af8ae515ba2d9c3958b5197ba050432286590aba494418592890f8a1f6c704872916a12d9e4af8add0e26030406195050e5628c2572c35d06c62b9439587290d0a2de2572cb630e4e1a145b34add86c60d9c9358add0d0a2b925dcc72b18692e2e6fd836317162ec45ee86450e4e2ee25c5cdfb17ba19143958b8a92c31c4c38685d3899e174c77b495f86c60dac780895f12c2265c5ee86450e5226524b0c36306d63c04395895f92c2255c5ee86450e4e257a780c7230e4a0d8c50a4ef7899e052c2ad8d2f11620efc2804b5f8182253456680c302962d7a764c0950fd53b0632c864e9d6f007c00d80ec8207040c05f4e5d882e4e0a71ac3bf1a5d05a60a0923723aa05a2589cb1329a22b326e8c049248105160b281448fe34704abb460d899e374430687f09c5f4d3c8f34dfb86c60d741b58dfa9c1b24540d58a169c130dc45434dfb8b521bac6fd84529c0b0c2c9194e0387b62e1a700c6c50ec537feac491d702a9272e18989ca9bfb1c4c38885fd02de4ca26fdc4d70e261c342d4940f1bea342c8828f4296630c2c9284aed89ae16a4a0786eb1a1614ea42dc6e510b62102188c31115da2e441868b309bf31b0429e4df7a4e20aba6fac4d7281e5624a454df3a62214846858fc49be3135c2d494cb0dd63464685854126221a1ca4a4ded8d821aec6f64c278e461c846134def816e04126f6c6c7285137ae0aa85869bd302ec0ad4743899a1d0a458c0d101c2008a397c72f1161379e214957c9ba31b3ca464cbb88aa32ea6c7c35d1ec12ca61b292c8828b06740a246b78d6e2ca2087c67d021d0bde17b83889b0f18943444ad584fa2b52697c55b2a5d34760b08fc8986f19dc61b4d198b163b223b8c66d0ee10b161b482c4995b19dc6c74c7d86be42223fdc677202507460e887fa987b067461e4c2d8b1a30b261bc3631c69174e14c85d292f7163c4bd4afb8c7a5222562c1f503f2072ca934837958a20dc57d4bc7808a47c216ac0af02f60b525d0c57f08c92e1635f941884030804aab842f084e10846e2420184022e1421d84331b9d2e1689884411b810806100913296ef4dec87d4b298d7a1b1456b4b058c46097a54dc5a90b165044a4a8ec8900f201c8b24a278ab21d2c4204a218b1e50124cdc6e52969234633b954e916303c433e933e913f1b1c35f93dd0afa23da448c359255d223e10592070b9a17e2442c6e3269648249c244b186ca12c243ec20703b520fe41f943490f71554894487985f61bfc9b7485baa4a14f241fce2f104d20362df86310c090806100914c84070d8c10148098c864daa3ffc0c309dd05a606181688ff3163433c845507d212623f8c6ef0a791fbe18e94a901be47d23f6c0b705411fae12f825506ba08ba3f4c09d0d491f062c885008f0b011c442459f8b3e2e847044781983e3db23bfc5c713351dd6ab282ca8ecf50443af8faa8ecb191c1944763a7e60c12194c6730bf10afe1b08329057e1b04382474f8dc23fb23a5c4cf1e4e140402383f9077e042c29e472f8cde4cfa0b7c66d02dd1abe26b8eea8ccb47d41b980df25cd19860ef884d0f8e1abc2f14659864a48ca313c5930322061c1af90c08c4707d40fc86772565183e5ee832e8c0f3ff480b82d91e2d06c60d8888c8ba30f8c2d141af832a06ba2d3c69b0e29168e14488b0851b0d8414645a18c5e4d722b3ce0f1e8d14d629a8567144d167e0318ba11e2608e4791457980c608d4729456787b628822b2c047023514d61ef8a208a67030c9d8452f8086046a25ac49b0b1a119424944b18642495224ac32725c910462538513082111ee374871e88a70e2438f43c9894a437a1ddc04d27dd0e5632c8eb7066d0dfe1ee863129aa11da1bec3630cee54a21bdc36703da2dda1bcc0af02ad0dde18f91f486eb137c26e9184867b46ec8c48b048677008411343338bae022a18dc01d002e07da18ac59128dd0bf654d913c85f719dc13e86a485f30fbc9f642ef86c23d4a176d0ed21360ccc7cb42eb8cfa095412f871306ba4c7424b42e7875602741d642e58936125c16dc3c108c909cea00955884e34ecc1a7400b801639a472482331cb909a61ac83ac84871c4c1d6421d8d7e1b1c18142118d9a4d9a102c40b0c0d080e13e83aa8403555c21b8dd083fb0d941ac815483870a240ef833b042a08f40b282ae835b133ca9f414b8ab63c9a0a3c0c3269e13ba087c58d01eb1b4490140b98ce20894334408b88b212b2044c35f0d9e0c52042c67d1651015e36286bd0601004678081631c19003e1b283ae801b12842358565028e1e14922880d0eae113c00380688017002c84782372029002e11c8235201500261b0831a800b124c33e91b10b1a126a000c0050592003c6f7800d1bce00049048ded111e56d2002c0111a3200240058df3014600146fd84310171002e0078def000200346f380111a32002c6f8888f2bad002e02b8df7001e37bc0068de700223464004800b03a2004c6f48395004a00ac6f692470482514a02bc0a11bfe003c6f7800d1bce004468c80010116021cae792df0e8e53ec697401386964574835815d0b1e569a007c0111a3200246f58001010e002c13195d504d6099c6f98dff1bee37c40078de9069645748ad815f1bda167c2d895cc801f) (q (ReplayFast.packedGroup 6 0x2a4151803505860214738802f018a100c3b4877b00da42fc11a84e680db456c036403580a20d841b38ee100ce388c0b98d0b1f2202a415182b50526407c01a80c50ed21dec113806da12e0f5c06440519dc2019c71181731a163e4415191f5058e0b040e6829500da42fc049915b241239c484b9061005e05940e2805103d636bc20683b50046012487983b721f60414292843b22111036054805d081907ae0368099217d01b616082c702e6388c8fa80671a163e44770806d03d648245ce9061076a1cb4770802f010a39c2396c23101520a8c2018e71048e425c39887492476023c6d744038152100a036c2c102e61b043638ee100ce388c6858f9101520a8c678808529ea39c484b802f02ca08d403644e7a2b2425a17bc0911ce105ce0b9809100ce388c7708e7105ee407c16382c31e1a0d9c1b08295052605547c88165044e425c11b891f1242248c1b880c885ef3b84738802f1e7a029c0338e2305460bdc118836705820a540aa8f910807059403642f782e60bdc04e90be87ab0e941c4828f0dda0c1217bce2322b239c4770817307aa425c11a8ee1005e1d54035846705460bdc0b28f9100ce388c0aa80bb02b202f400f80171e7a013c20190fb0e5a139c3c681a3221615fc8818d6521e617b41fc44e785820d8479e8e2319e21b2437684e68e5b129c251910b0afe440a273d097009e0e2487481a125b6129c38b910a880702ec05e801f19e24e721ead275012e216a17bc2351dc200bc79e80a700d905ce7708f3d1fa20a8c0b993c91ce105ce0ca80a7005e059c062921d0eda1e4c95d40cb89ce061a033c06706d20b0414a8e23010a0296052818680cf025c03340859c463b840498091011e42fc7e88daf005202140af836920ee1ea495890e8810b02447e88ee1011e36bc0148093217e388c15180851e7a342c7c880a902c2064c062921d0ede0e2c1c9874d21d248ec17b9060810b024404780ef025d019e6d780851dc236bc0148369058e41dc0af8e2305463cf40538067037203147c8876924964824830840301930e2487440679dc20a8c014815f014e03143b687550ed201341b482c10d821b1c16390771c4605cc738805b00ce01a411880c9129a42fc879915b24120f5484b872d20c1021683b836905820a541638085019644244a690f3084a200487d494d839a01245e781f721f617cc218910c819710ec065804921e5139e91392108193029c0178cf1018a1db43aa8067046a53d484b408586ce0b1c16082950546388c0f281eb0192138c0f682311dc225346d7808f012e045c7388fd1221200bc0b384e70aa243cc3d68e8307ea064c0428956929b0d9c16082c703d647d47118b9d076a0a5415181e50192138c0f68ee100aa00a40659109129a43ec21290f31d060fd48818467010a342c7c8895f02263f424afcee1015206940b0877d018a442c3b487f3079125360659109052a20062928104819710bc21d90fb179e43ca064cee1046220046d78029129a032c064815f014e02a479e89579a163e424a6c76f0e9a08c4400885b8b8a36ba400c08f012e39c47e88d9502ce00bc3aa876d01951e3602f826124c11d2e1c1800e8b731c44a20864104961a922d2c547238a2004223456b8c6216fc71844ed8a9613342cd8830834f0d8c1b594aa82d30dac780878d02d2069c56041a98ca250720d3cf011bf605a43c6874b06ce0d741b181a716f62aac38981a909da03042dc44ed9876050494487c50f9a1f6c3c591ab072e47ea0d4cc3b0282138c061923716ce1f143e68b5310661f6c3c586f315b9069e395878c82d31e343958dfb06d60d741b381a90f1a1d2c1188a470e1a1c4c42d8a01122628c40a0850b0992030c7028169246e069c3e287cd10661e2c4148e430ad63a6c27684a508da00cc03585a5107a1d423c6c74b03523c046fd836b06ce0d741b187130e1a1c443c68b631762255c5e2814110b62e5c4a68e05246d253606184c90f8a1f34419878b1052390c74d84ed0896018c1e984991c051e366fd836314263c043c68363143d1e363c683630e1a1c4c1ae83670352216c507478d8e963c041b5836706ba0d8c118855112121c4c06191e7104220ac419878d12be25348c7495f828247ec2d99510929b19642ae8b31129a2d7c589927123cd216e2ae86590dca133c8f1885b25ba105a306c559154e18323a5c36706c6513a306c6e5099e15648f1885b10821d2c1f3841685cb1c4c38882e483530d9c1b181a928f60d8c78081a9143e3c040d4835d16a2257c6fd8f0103521834572872b187605045b3896116a52d9ea2291eb1c112b960d4836706c62b943958aaa95cb18347808dfb0352257c377835d06c62b945a8c72b16f52b9694487c50f9a20cc3ed878b15ba05045e94adda35650841b78c3b29e249ba306cf010352257c38980c101861cac2dcc14b181506a64af83630e262e2c56e8ae50352150c3d39251061616e430680c1018654145a8872918112d46389836312be2e2c56e8ae503521cac2dc460d82822d44a1b92888b73150c928830b0f4e183494487cd0f1647ec2dc8a148c1b03040619505173e2e5a0d4cae515ba257c5c58dfb06d60d741b1871316ce06a406080c32a0a2e5c5ee8645173d06a650a814117ba15743229251061638bc94487c50f9a1f6c3c591ab23f60dbc0d4860d173f) (ReplayFast.packedGroup 6 0x3f9a41fc3df0b7e20fa6b2d1e91d1d34fe2c58f5498870dac0408c358cfa097a5e9c0e906d2548436382c0978b0b448264b979b3a4e546d24b958cee03d25c7c2cf1e820b3478f4999837626623dcc84b10aa1f6c3dc87cf03852e2e685925d21152dd6530863114cd2dae0de812e96a32d446f093f922a12d9e36a86d913dd1f9e3918a4686730ce42ad8edf06c2038c19391f505de1f9c5b392091bde10341eac09907aa04ba5b3c32706c20b9a598c27b08192c4e3918a58958f1b1436086c7043218a219cc0e305de3b7c363850500920c9c3f38ea9052a3dd458986c11fda0d84563802307d60ce45988b638e461c8452c4b31809207dc9b7809f16610ce6177828506c20c9c02481dd067207da598d36f01222cc219cca6107a62d8c48e833914a12d8e31582f116bf0bec04f936e867305042f3884b0fb60ce41b782e696a34cf46f38dd4966712dc25e8b6a96270c9c3f38edf0d823fb45898a0a966309f433b82fb04b642443274b138e460c9c3f38a00958f0a4c76f4ac185160a245634a7ba456235248fc67907da16449e2485b8b261422400c6cd264e51723f7c6cf15be13dc5e347af8d0603c23d4cc43042a2dd23d3ca7b13a51dbe3b78e9c8ef71dec0b281631d7d1dee00081611c6d1dbe716816702c2385a30fcb33061a2e5230ec6cf29be34522dcce7702ce3f5218ec70d07650bd63dc823a85e30bc431e922514bd0bc6a068a6c8577314c2aa8c08843f061c078815c836b08cc71e40ab87f60fdc33c9384807300ec0e495a10412481c01c821f0c3e02ac1df8b8912be1052055c6f10076247c055828f057a0b2c3f7403983920824903861500720aec0da42e3884655c215dc1c90132082401c8097057600220dac6f1063a1c0c342947c81e7450c8a9841f22c102ae18e876f271900e6903861503920824565803b039202640f9809701561dec01c40ab80760724ad08209240e187404c809b03f2185448f81b50de20bd42fa81f304621ebc1648097011e048492382e3025a42c4364808d017a40f495b8e270b7202ac48d863f123902ae7ad8ff91d2e03cc77d403980760724ad08209240e18740fc8615123e06d437882f5012e02ac14b825312be00e4a1541b587d64352055c1c9011e026401d809b240e07cc0fc8615123e17d42dc95a104121bc430e82f504621ebc1648097015606d41788e951eb203cc7fb42f184620b2417887a90f4e3cf40798e708f4f0e645af42f19f8e3f443478800836b00ec0fc85f503e608c41648099012e023c0da87a708520bc45898fcc8f4f3c3c7ea8feb1c76029c01787a700d61d5492793d526723fec38e8fda8f4f119c23594ad1fe506d604b80c1026600ec0f982310592023c0da87a708523cfc0798e768f4f3ce40798e6c836b00ec0f9823103f20b2404c8097011e06d42148b1305e3216c79741b5859206d425e84b70ac2257c5c483e9171e1c945fb41b5836a029c07987a71cd106d679a8e150732059c0da8d948157072404780990076026c90381f303f2185448f85f50b72568410486f10c3a0bd43d78ac116a22d8c2b0803b0392568410492070de2187404c8615123e0bd40fc81f30f5e025c0478133166200e47ad8ff9221e3a5c12980ab05e244ba5b1c09b0132025ca15812321c23fd4884839922c22d7e400863f143d2d460e4808f013200ec90381f303f2185448f85f52b42082430e8b5f12bd2b060e4803b0136481c30a891f2b420824378861d16a22b025afc16904b62d4e3438dec9583094c85886c9007202f45604b51811e026401d809b03e607e448f85f517121a1c117825b06d6562475b8ac08b7316e488e4b318852435c87e8b138d222002560cea71d5e10a475547af80760724ad082090a86481c378861d0c2a025c589891f05ea2b040fc85f50f5e094c364803922e604cc19294de8f5f150c1718b890f5e46fca6f42f585ea040449195f49627150c378828f063a257c36487af22e6537a42dd0d71f863984091885a95cb3a248a3846d22612b767e98e7502c63e5256dc72318892b06379853d27061b1c4af4961a2e6141a4afd02915b503de02e80f692af22c428240bf82b202fa4a6c94d071e0e4c795494d9e6e0e6479649238d92248626f84dd0045100e0178402923f00ec0fc85c729d1159e70785671c2211bc7a8485b81e63b5a400ca6d143a0c4c8b847a99e6603cc73247a7873243923bdc36307651dbe8fa87110bed02ce0598f6c8c1b1e9c306476989ee4652398cf6d2aee17f230cc3250dce4bca10dc40b1add07160e282670435068668e91630b890676a9b8d4f032a34fa0c9c193033606540d08f62832718640c9819d1e1518667818efc84e309c41ab421fabb6186410f472d86925622317cb4d08162cfa273c713081b06f41d943d7a3f21bea1dbc6cf25350bde1c18359069d0ad609f8d1883d72474317891682e70b447ff40c58332068c78740398072551a042c0cd030d01b626b853a80cf26ec39189c480a339348288235208d00d677082a31c46019c0b98d0b1f2202a40288367006a3c340428e71005e059406287690eda1dec3c9806d236e425c06490bf013a3f440c992bb243903260178235080501b60b280a921d20f5c273403580ce388c0b98d0b1f223b8401a816102ca0bdc7e8403580a20d841b38ee100ce388c0b98d0b1f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c4449434a45f29a4914c72714ad0026193947500120a3c0f4810d04160c12913d3a113253e8e2128fa2a1e744346d7843d21e516961ed85a4a44b0f6c911c40b0b49488676a8b89229148761f685910cf23da4a59809508ca471a8cdc4d1185a0f042c350af852e32ec5c44bd5a15e1f245ea48fb91f6466a8d7d1af1df203440708ed4a433170c9dc5213824a042c707c4d70dd6383a906c1690cea482e13f956895db163457647c18ab6133c3e0519b8dd6466a901c67b0d9a4d428fdc27f2aa147e63898711273d47d6047809904bd477e06e835d23be22c28f8c44d299147ae1f68d3ea3cf077497b51df853a08841bc835481eb19ec07a51dd85164862616c4d12a311396272931881d319e41f48c2c81a7034c07451d585561aac37d4bd3a70217fa069cbd307d6034a8e9c3eb17392d9607380d51da91d662c992c281d32d940748bd300921d628aad1cf29154516a088fa71a550b1633d85f90d8a4c8c16240d78cf646fc84985ff07e6035a87dc3212a6542262e3908896eb19d487d499986c6266257dcafb16e9448e25093449db343c476c476987861da20a7c01f029d43c62e590f0a2370d1c6f64def85e637ba812c34b2aa532b61319024944f0d948e946e58dca289a442c363195915e63218884833f09b42bc400d833e003257bc4432add03963388af681a7034c0724de5a28a45542128de49b7f448c6df84252235402e22f900aa39b1b2412984f723f90aee37a82ba8ffb131c14587fc96cb0da45b251c980ee4fc28e2c06308ed1d0e2cd8742a3771c848db49958e42265239cd4d10b861ce2756c0c31d5946de3918b02a34f0a1c4a24b418dae1b645a0519f827202b409b4277872609da570cae114a53d7e09f8584958f1aec5634eaf86ca3aba710d3750d86150270dcd6f0c06386670d8e191c423d7a8cdc5a908a52b2636c8ac896871b545a151958e5a3f0416040e586d20a9416380e51739464e06f8b9ca31f1c8c4a14f4785163d1a5a1c6d70db22d0a8c4c0ff211145f613e8f02928b030c4a251718122096a8b1d00b1ee9457e33e83b6a2a7025412d4f238d9e3c8a87dc59129c53ac675891cd1b8210d46e74bab975636bc21890faa263156c26785911c0a22c40a54e57842a019472b4ee98cf23ba2894c4db230944961438df6a23b0d8419381bd05a5442e08f812507592d261f58b48a1470e1c13850998d9a17b48514c3d987a4262878c3e92ab50c063768321060143a62e3934b077e44fa872c3631e55437e26d90a8a0ef0254a934b13962641da7f2c3eb1fc9435e1f6955a96271c843428b129a5716a469550d5851e038c9af47378e6e270a31fc72314a918de31f863714c90e761ce87149fcb171c1f98fe48577155c15d437b8f3a209a06bc0d706f53b26849941d1d91433636685c916ad43163918aaaa17f1c8c4894c1d89923072859c0fd1da942a637991dca14713c436450778e4641da84dc6c517eb2fd42fc5097826a025c0995091a6de18ac04f82faa11f130435241ad8ab606b2844c5cb1cb941de31b8a54a0d7473c56f50698c56413633b904784fe1a923dbc7b713a940a63958a18a043008400d81f6953f0d9454f5017843a4fca80ac4cf0a81402e268858b1fff37ac057858695632ac4685956c9ff71c8c3d34b37966e2742139c2970702528c763946904e53fe636786c89fe71b3c26886c89fcb1b3c86a4fdb8256044c1824fd38082061a7e6c16904b93f2638486a481d73f1497440d781d6035a284c5910a12140c28083e7116114262c884d322e622c41f785089ea7095c7a9825a8a5f124429784969f8b547c2814f8b89a23e2a7d4c723189526563918994902f205c94440d781ae008a134c38104d13e5614d91de9e570e147954f8b8d9e197c9484adb8e422b6a7c0c36f07293dfe07e80229ec716442484df7898e030c6fb84ea9ec313644344f598cea45f27aac25b232e3d4e02081f89ea30c24a8483029dbf0b2c8ce4e9d8abe3b7a32ec3711d3917962e087df0fc221243ce88610bca08f4236865c8fd3027c3f44f47842a51327a1c2870b413d0636791c89e6f0c8414095329bcf234436785931bcd3cce37585a90e3d379e1af8de69e5b0e1419080a10761205e0a088169e570c841734f279096215ca2d4f23899e21a26f9c5a91be53c7e117825a9cdf48ac334446f9e3e11a6237846b08d239aa237d0f108de39ba78fce71220611b48794f19a5ba0fe278bcb89060928ce51982569e270cb48f74f1186b20e0c787c2811e0f06f41d74f0387062ca2780c32723dd3bf64388157053e510a76fc32b23193b5e2ea95389d7f1634a074eaf83720b4a258c38509613a9ea4a85889be71bac6f98aec9d3b08541ca4e9589961612744c67d282532d665a86a49ccf165403b8e669ceb09fc621930103961a0c1174e698d02193a732c11f07650bd694982f510a9393691a825a9c7709ec9214e31889a0f8c718862b2726150c9f394d9104d38de2268f9c9c6311341f18f9c9c5f00747bf4e2d865a4dda70bc35f26a138562c68459011654042c24e118dc2114a707c5a90a7505360a680849c1319349c9408789564b1404392289c0b0f9c3e04e03884a41ca303c02b279905ce30381731e223c626fdc675076d37e63638df888eb0d6423a4de99f5e40842d8901e9bcf3ea40784dd5884a) (ReplayFast.packedGroup 6 0x1bde02486f69b673fdc2158fea97ff1b44a45953922512fc643292d9087336cc5f88445087210fc6e24bab97fe46d49d38baa828b438c7d690b5225e3bec0a28e96987f380c61f8425086e447a701d1171b6a10ac8894de38b9e21fa6f0c1e90b8e21fa6efcdcb1239373e85f891c9b9735bc68d84251c3e00046e581631d4921fe43f8f61004534e669c8eed084a3bc269ec4370856432a69bcd371a79372e75c84251d75372632784c316a1371e37795869b672fc46d9843b086637826d9cdcb088245026d4c4371f45361633a8f1b090a1d7c3524d83803e0fea6bccd79096e12f45154d798f1e2962559c5010e1e17f21bfc06506fd00261938ab300120d8404c92429a9b3d5c7a58d4c97e32fc46bc8435086e378a6bccddd087a4582559cab3001135762c9859507e92ace0dc80db1565002619c80089a8f37ec1fc4d438ce617342fe4d41882a2ffa61fcdb7083e36ea60dcb7b187d10462088d8090270b44177c81318360bba24ac09325050bbe9df8d46857f164424c40f781ee362421d907281ef11042198d828013066c0044011a0f641d420f908480134474004947500220a8c193849505de1e8414982bf1a82507417880f69a83004415f828c987f43f49d28db0857f002417780df092a0a4c14a86c10d8e0c9c3d0801106c21c0c15f910b232a30fc326866d02de008c95c8e8307d2165c38e8588987f1a1c0084411a0ba10ac830437b9b924fa46e94009837a0c9c1bd8009082130ae7c4813c98230e445a84009837a0d8419383b300220024146c6870ca100261938011051a1a1c0044c0b812a30da5f8d143227a110c6e347fd8ffa27042e189be96fb35ec81f842b20691ff64e289b7135e26b44da8b430ff92d2e02383fa96670fd41004b078be6080213cc26304f12aee86890e095670c9c1b08d5d07591fde3fb8d8a953b1c8c4dd4975a03610ac80f484d808a465c3648bc70b9607da3fbd075086e42123ebcfcb1fa11f562f986f680230d84193840d0502004213cc27925824b7a3ded0bb217210946cd47a9a09e10948284181987e0602396c26714d51bde37b83fa88230c9c203d3770ac1099e3908a68802300449174209821a0c12008c01103370c9c13340f781ee0e2c08f8171020e537c7d68f5b221e378c821819b0412438c3de92bd216a44548434209874a08248978143210d03de19380f6802306f4008832706f74a2ca0a401180221bd42b0401180220c6653682f58e4e296a07bc561282900461c580110616099c07b9376851751c41e081e907f5099e1b08219812e498a07bc0f70d1106766ba8d79083e35ca0c0c2f51b1103de321860107160044185836101ee0b1c15f854325ca0a4c36086c706e618ac36882a301be047c086910b07661cb410c86130e3a024ca5483b504ce067418c87d50fae492c3c98407030248fa133c2670632302c3ea80270fee381c72084111c8d099e0158c0a81ef35044ba8361071600441858d41074a357406f80cf0d121b8c382810d0572030413685430c8618040ee862b0da20a8c050827b28124b9c0fb830500420fec5e3841509c21c74780919505163a5422580f70e6e099c25e8abb182230ac5be823b06f64042133c26705ea2acc5a587a905a2350a39bd30725250bd66c1841f1b09099e21b8f9d14a503de44d80f7187e099c18c87d9261103de6c48d4b1ab2373c07b8dde851713142c6828b0e6e2c1c25b8b3317e20bd454e4737897212f45f38aeb17b50a2e44d828b10da1a5439b428b909a208c94984eb051535761608d4f9bde04ba6a0c38b00220d84185840c98b31234a934975813a0a32004c3a50012414ca0a400986c219340f481f12952007c05083a5012617c42f585f30da21bf40048105257204bc15c89750d92165c1e68492987f30fc21b842b20dd30fe7019078986700a401380009853367420f8d9e96a33ac45a84c1b886e10947a74c0b86321f643a692de9813011c02482c6880f35046ae84071a9d30063b085c500012eae8da939696ff29142058a6696ef43cc5bb8443086a36a25bbcdb3086e43da5aecbab16b9253e5bb894f1e4236ba5bdcb7b1b5e109c6d54b7b885e4e8a5b7c679076d2d766d9910d08564402551c6c507a124ae516844d14a10a2e5b782151545063e1ef892b26350046008856129be0c9c1b08f01130e44241458997181630a45bd8c5322ce131c173818f232a311c7c98ee9028230ea145c72725163c042b094df064e0d844d48b5d1866306c5bf82e7098e1b7c14591951f26050461f8c0918b23004774910917ef12dc5fb4c098b82542a600c32706c2261a008c327231a4a2c0084b0798122bac6224987814225f604f83b292eb1b4437e864d03d217ac49140f784ce03da4a7d36d083e36a2008c32706c2004408682e71bde0b02008c0110d111e3e25c8a2480230c9c9bb862b1e02150c32180110f1e1c9c4a189751306263c4a786df098e17041ef91dc8f1f26744c38b0712f90046193924106c2004438e82e680230c9c9bb8f0106c2502c8ca8613002230040de923a8023184c0d283b30142024c0088add248e068c0d9878f107a448c28993bca48f3e440b18e70a4830c9c9bb86430c56150c393923ea4770d84146923b07653f2e21b8fcaa47f28e452f8b071485300608f812307660284600523b9c4646540498ea09113)) (q (ReplayFast.packedGroup 6 0x26543e3830f0dea5344a334f1b8dd616a460993dd05412bd62ab8af49e17153c6134b038e461c845fe830f1605022e22c808b0446008c4908dc31dd602ecafe487790ee1d82780c71304bd2bd62a78af4826b041409a42bb8e420aea745c2391d1506a637a81a89df748ac5194ef182324f82774c22f14653aee915952c9d731bd46234ea78cee09fc4bc4c118c163042752c15d2a1d14be260852e9d3f2eac34e820094f329e441c4e979daa248a732c72b137539562c68182988b1a7c62241db8d92076c8b94d418ca635020e2d2690389391e2ad8f3a9c3f45d4a34853a97db1c845f64c458d3a028a5ebcc4517ad033e06780df004537865288a450b36296a079c09b01e5377e79392929bab1c8c4944dc99b96242219acb9117ae11345dd42d5a56e0b5438f4327a32e0cd206dc3691fde036c0dc8327052a0ecc04980a49b8f19dc8fd40d391a2034a4c0c67d04f6429c03c944a92e71cac52c4971930225c4266897286eb1b0c1ba85fc9b7f1c8c59a4db78e4627aa5f4c72317d136d63918a30930313242638980985f1c9450a4b59985e2d1436d8b58985f1b7436f8c2e9b4747ac90e4c47800a34f25e6d493180d267e623899f03562f326c2c91d14d627145058a2d16fe08540328e549a7b2c3441c4c51820a04c2622d45f18a126a64d48727132d30a660c89870732253a5d6c7271759306660c8d3d1851304e26b948a9807117c7ff46ef88161bba5e5cbcb0e521cac62243d187a2008a5e5cbbd0e4e2f2a5ffc4db22a92fce70f8e9f00012f9e10a844d29012f7e26392ce97b735bc2188d1a979f094c9ec43d192420f421dec08f092d0cee1de833b00452f1604a8490973b162c6f94ac78cde0eda459c8b322c52a8e1bc8bb6930f4f049c584371ba925fe03f804a929b1c4c28349319fc23fd421b8d6890d3151c4bf48139b7e204c6da84312225204e21e84231b6d0d86434881306c121a68898db5085e4462421c3f323a5204e21d84211b6d1fde89687f7222e109c88947f7884210cc88f47d7929a0e645e247c99e160b447db46ef8b7e181442185e28c531b1c551453f8baa0cee19d833885c7453c22193691ba503ce07989310a7e4504213913681e703cc171913d085244ca29fc4330842454222dc94f102606021e8c45b07a114b62968c1307b60f7c5f9452d87ba0f7c5ef44958a3e3a9a1ead5df0b110eae3eb8d5e86c336f421291208673115c256419b8ce617f2002c19b00090c6e165853c800b00142ce800503720c9c1b083b3000a0c9c1b0831b025e024c065431b81b6001217ed18b10c90a4e60183db17cd07960dd80a4839f41cc7a482d105f900261ee83df17b5001600488b525160a4c00281cf075636141b08327076607947d381f78982024424941e58d0a00120e7c281000b0eac19c8293064e0d8400281cf1f4e261c0f282c705821b143fb849300821944aad80790e69079619381e5008a3e9c1b081f7077e48f40f494a883ef0c9c1b0849509250796328832706c24b943fb89871cca10e20e7c3ab064e00241b08413039e0b1c16082950fee46143298987087214945b541cf80120eac19c832706c2079402282b903ee48f44c381ce83ef1b446f041cf8572011420986d10a7e194c0fb81cf1e2a10e20f2c00908262b1a002c3ab05260c9c1b080a1000a0b1c160920901260a543fb8493078e3e9c8c2865307aa10e2002c293075602840028fa70126462c249400587560ce4149832700120d8436886ef082602845638093008a0ae418d81e503da378c08d800486370ae402286ef0da218a418d87c910d23c54296809d026d2b1e193919325c90eae193800906c22b1c1d983ab0e3a368a563c2810bf521362f9864e8c530ae43689187019e21322fdcb6306310a4e9458009116a0a4a23dce470a810a4e149911d064e00241b0833908f617ec1638e230582456c36282950c523e9c5ce8361064e0b1c13d8eb88c53456c31481f1230a2b1c1458b9d827a1a22563c6510ee241242fb84610e1e37ca2fdc29308f6447419c80090bf6011415c8b9d019e09ec5638eb8973b0ae402280cf0c522b1e76a8bfe8c530fd46e445fb8ca2130c193800906c24b9436386c10d8a18a42fd8c09179e21940869587221511ee149911d064e0d845ce82c7058248246e38ac707aa027409c43d5864e388c00485250a3e0f5423d4dc7864e0d8416382c10126194c2f98613037a1eac6e589951bbd2e7600486d11d4a171c5ce8045057207a443f4b9d80120c9c97280df1b8e104c5ce4dc780120c9c37792e50d8e3a5c97286c706c2371c1d64ea5867244747524eb9a042105a758c72113850a4e1b0832705260b1c88e83391d4a07b4a6984c3037a028a752c6530c510a4e19c8293223a194419380df09860d84752462989860bc41fa85351af24502149c339223a130c193800906c2033c06f8293057218a2752c3b3023e2fc2314c6ef0da21f24434887f230e072432986290a362fc2149c0df06c24b9414994a925ca1b1c00486ef06c2104c1d98e97823e041c29e4dc78dde1c746e38e47821a14da703c4252065368e6d182c10d8e1b049464da3820e047c29c47f798122f3a07bc0f70fed2cb63918b2c95772aec6d1843b0882433a6d1cda30866367255dcabb1b49380e3288770956b1c8c55a400d81520032495c92b14d5) (q (ReplayFast.packedGroup 6 0x1f2c3e2885109ca1cf24c0ca9d0b42099c32a836313012a7613386f9153a45e43918aae94e3463c14391791ba91be613385db0e4629c456782150f4e377a133c5a10df219f413386cf0b224692133c6f90b422ad457c82670e461a146038993169e21cc0ee920d17992ad64ec868323751be65968ab515d2099c2d085910d9e19bc9908eb103be1c8c37c9024965b2ad457486f504ce1c8c4ca946710e61be634386f895d346ec55acae90d062ad40ef87230d0a2d3a574c68313b116862ed86f5188e16822f3c01f02ad168658985e70b4224d63918bec8b4324d42f3885903ba2ba4143830f0b422fa4340872325ee2faa574c5e7165924d62f3872315d1179e5898b0d10ea24d442c8f4f16c607d40ee8723209e0df482885e70d0a2d32828c6010b4240743588287155e212c5a38683106649dc2268b4ea09f1c8c2f386f5166a2c065808872926b18f449a904f126a21640ee918f050e414497b8723132541463418994a09f0c3c8c745e78bce305249ac7231269410e0b4836c952b024412f45e78f9621441ee85e690b31c9454a80572b2e2d8c34288110616410c1b182e710b1410e40880570dea311c5898f4f0e460c2c8f79043122626ec50087b915f2295a42cc8591021410e3d3901d14a93f2e36786eb099e50a237cc6f90e422ff455b8fcb189540963908b790d522c0c1eb4b9b973627522ced4b126f9036e2ce80daa03f162c8cd4c2d8b1630b2804c01f21bd3fde36794be858b07b416240d783da035a19cc5d5067138162698e049d3b3a746234e3b86c638ea6f8c58b1be13fbe1a290249d9319ec764460d8ab21832180c38506013f962e391888bcb077c2f2461d8d9618724e5c9cb14593ede391800890232c4c4088b629b1f29543938a6498a309ec7834c498aaa21ca46cc2251b1e2362408c811186e31441c28c4898a3204456a8c371d76084c37a8c471f6e3d3c4ef872314021a0c52b85c1072a02446284fe18dea193a75dc3831893024474748119f6e20445b186f5188e1a0c3428ebb1e9e2a740ef872314020a248bc85a118913aee34286ed06b20a5c8f78ebb24b920465b188111f6d3d0e3418a5690231a0c3428811153a077c3918b4f2a9a27aa5a7cb4f1e8631224efc2870512277a7e5c1df1e853ede02b95969f5b117405c4fa3864209a27ced2a326f90a4e6b884252035002600482929f13559499a4db79de6135c6db4db58b1e36d27b0ceb91a453d6e1f583f31712053c76a8ff280af015c5864f4580f63d124e5c9cb14192bd68b5831315e92e4e3918b92973b2e742d482b49eaf05bc866887c9d8f162c7634f21916234fa763c153233511ce2ad84729c3b133c2ad895694f71bb41ae838714f6305a700c4c7277136de17985409b6b16a498b4d238dea43125b2c6bd0d9a42cc5594b498d862d94a904ab38d86380254fc0ed0271221626783eb215221f61f983eb24411f9e8b18f751f560f048054473899e34bc080841721120fac559405788e612c402b42738b262a7a02bcb4904f6015ca2085c70fce11cc36686f504e608ac43e88851fca2f4c3888f2a910b2d2402b84730b8e3ae437886f5013a026436683211e5622143888c5595be1cc25f3c76f1c3a346ca5b8e1880af2d243f384730642015c34485cd0d3e0ca202bc3850d121a7c105805706512e2e2d5931290fb0a6443e42738de20a5c1c08ec7294609cca008ef3171655625a4d0fb08e528162d4931283cb0d9406e81e4910b04e42b08101025d1ffe1b293508fcf1a1ca0e86f50d061942173c38505cd11ce6db8eb908e60c3c7a744739b6e11cc36687e70cf62c343ff859323491ffe3ff8af9161a1f9c5b18e6311091ffe23987e7161a45f45b147e788e62c343f383650eb22d8a3f3cb630ffe0a1c502847315f203c436c94410e461f9c5188a57144a26ec5008a5509922f9a502c4730b1e2c349e18b6293f327f450089f922ca281257cc68316c52bce5848b4895df0dac90147ff9d7246ec2398b0d06ca1d6475c86f515e62c4c75c8473161a0d9433986cd26a21b6437d888310461c8c5778ae907b62be2239c8590ffe11cc6da47ff8ffe11cc6918c5490e7030c7ab47ff9e42348c439944116261ffc7ab80c307b624f27abd27b28ca1bea3ffc7ff11061bec35586d5128a251a3ffc8230ffe2412790ceb92afe348e40886d91626155437d88830f8e534485f4c5186de3a3a439c4730dea519c39084731d722c4c8db85551e411f462d4951c8caf030c43994d088e73ae443a8473161a0d8c5b18c3704fa023c32b854301220ebc3418ad5223619ec36691a5070608bc00e85cd1a8652fc27f8c508caf1c8c4f5872316c6510432b8b130df6220c3e38eb9161a11cc61b808f13a64a64060828711021f4413e83631eae02441d7813106de348a5f2cbe5004521d63918867a9ee274a2abd009061e155a239c47310b320441878db690233ae47a746578daa1b645a6447396c651045b38eb916263d3c39189bb122627ac52a8a2500ca3d5c3418a570b86204442c88830df6153c51f8a9b148e11342e186050cae109c239886690230a1c3e3881110ea4a6426280c10a0a3dd41e991f1148d3d5ea208a551626150c37d888710ba156c51f840b0d06295c2e186049e9f1c8c4e945578aae27aa7a5c36304213c9e33d825e9e432ff418793ad1106) (ReplayFast.packedGroup 6 0x2a4e48d872712252a4601d81171e2d2a368f986e70616044c1c28bc504160bfa2bdc30b0af60b9a3bbc5950eed15ee79b857a93f727ec1054a8b89820f624fdce2f27e515ee344936b23e60c2c32688b517164c4c1c2835906ca1c4436582c9037a17245e683b1021a342c08b80930af62adc1058be712360c2c1c2871126264dac8f9864d0b9215ec5e68117021a06f439389fa8af72c842bd8e6e93f70d641b2830b070a2f3468586cb05922adc1058be7122526061f483f1171124ce1f984f107d62f420c7c18f188e24cc0c78aab031e2ad423841d58e1a21c40ea49339e6e2ad40c78318925f030c51d483f9552030c49746658dce24cc31e810d0e0918f6147863c831f1b9c18586190cca24cc38186590c56063c5188a55107e28fa0c7c18f0c321994499865906161b9c382854313024a3c3958a19101a2842332c6590c3219944fd8d3706164a3c9bb862b0e4e290c1c0868714d127ee0c7898186160dda332c5db0c9a2a4231dc07901450dde1b182e6831f2fac0c78377126634da1bbc5db1596193432c862b0c321a0c5f6418f8cb22b2c30c8beb031e18ac3958d40831f18ec18585db231a08241ad828f0cb22b2c30c88b717d61b9c0ee8f0d0182047c08683050c2a0c2c373830522f646342a185db0c561b2c3268ad70d060ddc332818f11131cac50d4665946a24345078a2f13f628dc0d5840b042a3efa1bbc72b1515082614786e70cca08241bb463b97d6260430c863b0cb224cc373888895172a2c549880d1519222618587030c561c142a18d410e5628c451f880d14a918ee18593770cb218ac31d872b173e22245d64d41941e2224508463b946228fc52c863b111134e64e181df13b534de52c8c4f8e522852603c72b0e4e28724c0cbeb13010a9614782a49303176c4c08bf78e561e9a5f5c4b10bb647cc00281f50dce22d49b5862b06162fac7d18bf71e560e1479b8b8b0e260ec432686870c2a024c7ca8b2105fe05546f5810d0ede112c39b922697ef47cc0028fa30bb607d4373936b05924fec1c28f370762193430a809301323e5417f8155021a2f9a5f5cf3717d52fb65188a57070228fa5f5cf2b23e6176c9b5864d02260e7c30a958097d327640ef89c0979b1b9c365901705fd2f1614c94f896f334e469b4b7783be1bba5b9c63107011bbe31886ee901b0f7c406480787ba201c2b54b4f89660fe42824aeb8a8e545a1c0c4c70a8e2baa134c297070253e4134480d88161b6c8e1882710ba203224cc405257e12622eac5d51cb92cd6813902b08560672596c55d28f9174637685d08f471e8c3ec83169603157c8f94ae9a2ce2fdc6294acfa40228ca15fc591178a0afa10ec101070a1f4c593821d273254aa55bc2990dda07541804ab59ec23cdc5b14aa18c922d42103c207167926062ed8b0a8207136c08143038de22e246278303040e3dfa49ac08f11eb026c24d48d594320c4c4eb4875804645cc14d80fd01a202fa3fec27d0ca518f690383048ba30e1c46a45c181b62c32247c03d07f501f61fd8b4b00f911ee197813484cf19bc2ca835f298a170206dc26701b60792139c1bb04e5079631e81e484e719bc2ca83651f361ed41d683b322fe472c3fe80cd25c1079643a82670372099c23d86cf03ca1cbc7a0859506ca0374139818b091e43049f6447b84ce079423d873d0ba202060dc85950cfa0d9439e9183010240f4a8180af0ffa26041d747fd82ba1c7477545d184f64c0491a8c4288f7099c0dc81e50dea176c23d87fd0ba2130465a45d184ce07941b2847b076624d41c191cb0ba201dc9f880cd242605722e8c26703ca176c0fa847b06ca16543fe87152396057c47a908b23920ecc09283b302420e2c2e847fd8dea099c1b2847b076624d41c181e50b2a176c384866f0cea2a849f8950302160334090812502ba383c47a87fd0dd2028c24386531a821dd45d54aa183ca01dc133447b8bb624d413381e50b2a0d9437a83a108f61c5467b8a9d8502194a53ac56119e511ee49a838304ce07941b291cb00ee4fc4057815d0142026433a866f074229d437585a928d6135c23f847b0d12184c5bb4a7584ce0d940f2807727e2030433a866f14e924d613381e500ee24d23fed3ad11061ff433091ba8ffb099c07886f50ff924d6133836503ca0eb41d7859527e2540c06080cd126a03c44c0867502ba484c53ac8f5275a220c39087c704ce03c48db866114e926069c7871f014205742bf8496926b19bc3da86bb0142125c22c866705ee0572443c6f9178d17466558c77199a181c65e45c188b21eca0f2c2670bb620442b494250e7a17043678593031207922e0c6f504ce20442ed85690e7a07742e091bb0e421c8c49a94670ba22de239ec38317f11be601094788b83099c2ed88110ad209f478186830cee168691a88c28ad307d440842679d7221d41338b0c89cb1bd4a3d94c11892520a133c63d0dea311c2d084e50d9e16447b384e504ce16842e08a9d16e61c843918bfd0ad22ada2e0c4e50b421be45b991ba89cb099c37a89810b82221c272872328ce2cd4538828723cd139639e84e5217d221e2e0898104ce55fc8dd86d914e207749498851110e53b437d4a719d7630da2e0c2670b8229c46df82870e4645e45504a718e7a1394538473d8dea2c048c745c193023c448dd44e5850e1b642e094d110e6)))) (q (q (ReplayFast.packedGroup 6 0x4c04c824101422bc420d830b1fae0b243448655030235e45fa81c51135004e5e8830b04d2022c373807b0a3a2fac1058f95036e19ec1b5817f011e048c12d8013030d05fe18586e704d22f445f5808b04163e5419b81b70cf61b341e18695048e06140bf830b04d22f445f5820b0dce022c7ca833703de284c10b418586d60bcc0c28210842f3f5c26186e717da082c36682c915ae4cd460c8c29030204f46bc89f71436085c44d469586163f5c26180a287871b341b58776866f19ec36685fd15663b5408b8f4480f72f44134808b15de157c1858fd70dce14741b7862b0cf61b341b583d30bd217cc77d91f51f2a1c1c03d826d00ea460412e8bcf04260a1414b8d79066e363c34a8a43244628e219bc86d066e21ba03dc6e706d6310c12f82572a0e01ec5f683c311de08bc56881c7030b061409747078cf60dac1bd451d94262f4404582690a3a2aac10381e307a21944205908d1396234425b869d083615848a6451d97a209a40458aef2a8911c63668776840f2e0c522408b94260c2c0458bd11fae03ce555872308e1022e079829904d22f44849830b0116147410386508a3b05a437982992126079c2e6867b0d9a190c77d83050a3a4632045c26917a203cc0f38a130cf6022ca6e947c811709a45e880f3212619445f5808b0c32541a045c26917a203cc84986510dce00845f582990b9a0074366876b179e022c34445d38db6476a079cbd101e6171c3788a1304d20c2c3bd8101108e1c1c555887f098621142e98d2f16122c742098874908b272c18588450fe2425a43fc1010a12425c75b887e908f1dec5098b2c908b29f4401cbc914750c4e1898a508fbb1b341f4802301fa2b7c84b477b86162f4407986f10ef61c1c3d1ca1328f91dee3bd8bd101e61adc2b0477b94261864a3e43d195562bd42a58a4483c7235453340f3942609a45e8867b0d9a0c2c5e980f30de604046268ab305361cc4a3e81010aba425a079c30b04d22f445098bd30cf6078c555865129be15842bd820b067212f42e886ed1f2a05541e8809901e6023c04d9577012e43847fa8307073224221e8c8651756313c261433992b629b20f1c30b04d21b9c19c8a7b231a082c7ca815503c6023c094812307a116ee5f98d6f083e0c1a1e8c4c3152635e4183c77b0b763daa0f1c26917a2284c1858bd30672078c373820b1f2a29ec0aa841b0dea0b243ee8f6d060e130c549830b1b9635e4123824d17ea30a43d1430797a20c2c9bb85eb04d207bc3738f9502aa463433d86cd0592027408980911eda130c54982ef183206046bc8845108e0f44117889b060e200a423c5970b561c5411f82450346226c95e83071ab121167768e8102ca3e7a401cda91ab11f761348bd114260c2c5e9833903c61b9c1058f95231a19ec36685fd15663b5408680710095078e18586e704163e5453d8155231a4ddc33d86cd07a617cc0f18117007a47d45c28e830e26161c18593770c5646342a188028b771dec9268eaa83c71fc41e9830b0dce3e5453d815526ee18ac8c6854304622a4c0f18305170a0bfc097828506de069404e809106f6095438982130fba200c2c185991af216ec5188a55244628fa401cd79152a1cac5188a55148e28fc205953c8fbb211442383378fba200c19b89f883c71fc41e9830b26ee18ac8c684c30dce063c08981e30086024c04682f31af22a545c08399071e431a5c0cfc7071a3f6254aca19141e488c50841e39a3630cc0f1497f8a8e2e023cccbf31c4e10846b7437b813a2a520f1cd1b1c321dbc0e081e30f321d2496f43398dce0c2c1348bd114262f4c627935b159625fc98f8bed06721b9c105830506f61a2219cc30b14f632ec0ac8eb70cf617f420d8113022e1a2419c82471b96115e484872b12250dee20d84570c5108fe1bd823e98a71c4c1288c8e92ff313c36685cb156617ac07e8117021a25fc0114c4f87d20fc45f64bd38cf61b345f386190ca22f4c8df8023171203f4376876290ff171c98f86cd171221fa1d2c363074a45c25fac89b23c206025f6c02304163e525e9c67b03de0fcc5e9437b86f610ac21b913497d719ec2e681e70bf92f9e3618b0922e52f460c78a1315c12b3e8cb8ace979716347444bc59886015a045c6cd0b924c7c04549338dda1b342f4893297871b2c8c04ab5831e2f2a509c30b06ee09a2189ca1306262742081c29b020509a61348ab517862962134c72304d12eb62c684591bd5247e48f85cd21ad09a655a8269175a314c5e1c2691e6e2aaa2e9c6cf0b16174a593cb270fa63bd410586c50c2a2fd25d6c269156a29b479b847085c70b8c5e1491fa1e222c448f4b9f86ca0b9a590d1af00ad258626889608ba7174c90f4ab58e4e09a4a2b4a8d8dae1b5461149618d9e197c7cc480981ba45cc7b489610a062e2484c4269831e0c2c546880904d22a34395818f0616285c7eb8a1c951b09a44cec727189d20265298fd714b11f661df853c8d6f190c565457b8d6e09642fb45758c861c0a18bc5f70bf201244af42698dce063c18582c926d647cc134880912a607d425882e7070a18540de8f9505fe0ec40fe810d022e024c5f3898f0e4e2672134c30b0af609a47eb81f484d315ec8f9838b0dce1bd418582c91fda09a49028c1f151a12c41c281551eda0ec49038099012615d45c48025062e1f643a692df1a36) (q (ReplayFast.packedGroup 6 0x29c0d987550ea2493c86e93d5156506ce53e93490be63ff20bfc0ab20c2127c029808f1c9602ac830846b00b6025c7da8099209605fc7fe8031262a08e43a887570eb6224c86e8795103e416438e90650b62464413781b282ff17cc09181170ca63b4478e855f02ce00bc7f880a713461d5437c876d095d02ae04a809b1c9636043b0809b1b02027c7da80951c9602848258cd30e8e1d2493a87f30ea62ad457a90630e9a3b44588906502fe02ac82d843d20ce1a74309875d1f4e1a241da905f0caa11b42528450815713f48c583bf257e1d7c02386210c3602ac28d8a9282ff3604026802700b6417497d817f086213f402390dd0f1a419c82c90450b6a3ff498a92eb08ce057c0b191c122ba3df22dac5b50be6119ca04823100d52c466c080271622417497d8431008e419c34e84c308ce4c540358ffd046208d42f9940920892c4657a906325c6147c82d8373087a419a57ac43b088a10bc82d90670ebe4172579c71d20c91d363a6879502ce3b4a55ac199032e2ace832871d20b12a4e56f8bc694fb0fe43c284671fe23b4253dcd8120c2104421b918b20b5284e650871493f313049e547a58f4a4a120f2c01303ca2e6a133c26701e124b682185a9125927de2a39370923f370c477d34312412356a5d8dec913713445d6487f845e08ac0e58e8f012230da43ac62b0c8e201c50b45b58be60fd217ec2fd08710f26522830f139d0ee61dc846d079216d4034486dab3e436a34ac86d0d2921be43788751ace109c6b44875885610bc7fa486f9fce358c2208fe890db21b421884291acd21b67f384431ac5050e6c48dbb1a96050c6ac4771877e1dc2423c1631ced20fe41f8a76908b1ab4530480986ca11c2400c5930dc91b8e2e386430dc6482489f47ed864647ba3f3c323173d1f7619091ee8f6f191c71642038de2080a3d1c359070651dc352477b842a3e0c94447778ec61dae5fb8b0a8ec72df4aa18441084e35d2383c1ef16211bc619786e7837a3a3a35bc1ef03ce008a34acdb31ad51996a5d8356879f0db4ac58356879b07343f6424588be56fc60641898d0606220d3ca450a96296a0c4c6850ce61b34a4a845f0042007c1e083cf079a17dc2fe86650c8e118462388db0afe15c42d48aef12a24b0c0c491a5048a1a5490386b7012e1b9c090812d1a7e537c71394c1034d1b9e00982c905fe045c08487e71d42537c8758ee3187a3e4a35bc69d0d0a481c0098c450d6e0bfc08987e729be36c4884843721e91ade09582008d2b311c15095fc8ccb19cc2fe85f70c8e311c46d81e708be0f3400f9497027e1a74117869f08c22bbc332808f2a4e564a332c6730bee191c332893b065e18f44a746659d1e0d8c8b8463d92923e9a0ffc1c1195a098c0ff46358dc6190c380457594b214763958a1c863f0c7c78644a78092010c80943e5882e2eaa199c333084610f46b1423b842a08ec782945a87a33bbc36280b88787133c1f583f310010dd6a7592d7054d0dce309841a867338bc8cb43379b3242ac21290a486673f742188d6085e70dc44fe42c1a66a117a149c915050718c448b4269802e360a10bc157176d082668d8307085635ba0f8ce6d1a4a109473541e99aa63e442158f8c83c739b4692842b1ce1071676e8d35084a3b6a0c7c2932031061614d91d682ff4174253906481173b8476d841f1db9004e04580130cb2311a06fc64f15f6002a045c0130116037ca5e8c4681bf061404586f100260c2c2ba8c468117004c45b8013188e0c2c00980df051e1b4437395550c3246340bf810d0c7a022c182876306e648ac1058e2f0e220dd48e683330d1105fe9bb841b231a063caaa928b05061864373828f0da2388c16182c103d207c42f985eb0be21c4c10589231eca3e541828fdb02b213841e6811702fe376ca698c291b91063e1b381ed06e505fea4884c281bf004c623801302fe0a3c368818f06161b9c30c818526b21c140f182090e26106c0e280df0246047c2b282170106311210bc30b042d071618586e7030a004c0bf81e308360a3c382820906b61c4c0c78619058618f481081170226342c4d1821729a607146e5872b131d085e54584c1012630a450b41e3abee0d9c3328372838b372c4ac4185956a05fe945801281171af4559407b8f6e2982009c0130d0a0612009cbd104d205fc18580132126022c03d86f30d9a0dac62686c7052e284ca3e868328523a9a0bfcbd102fe19040c2c07b0f4505fe31580130202022c8f6807b0de62f44366826906d60c2c3288ab3211a0ddc6da8b571556200c4e58dc70626481c2a884b707b6079c0f785f309924f9ca9e8b85004620842008f4d10660f94824407b8cb2004e5e880130b8e09a433d817f0bee4e140f7909300f61bc4045830b21d200e40c281c515e62fc434284c2838b4e1437885610b2620220c2c91f0ac21f720bfca1300f62f44009864128f901ee5e886b70027284c1348bd101160c2c009909302fe0f4c03d81851556078c10386db0cf60dac2bd83d10816071496188d10b1e200c189859b23b5071655589cb096e0ce4261863522a1061633d836b0b2a4e3c627417f8cf617fc2fb81ef16c901ee56580138c56284c5e882690116004c555820703c61944205908d1396234425b85a51005004e18586e70e0a2f4418586e704d219ec045823100f62fac1058f95066e) (ReplayFast.packedGroup 6 0x4bb205ed205255a507a012c78d0cea16342bf802503ea4b0c34180bd027e3d7c2c0833f12a902f62c680250f1a19d42bf81f5258602f407485f309820ffc049849681d352446ed40bd8b1a00943c686750afe099c0fa92c30d9a4c843419205174202f48dc871d079d02a6366877e804b1a0c2c68675004a1b3499080a902a63b6405ec6471a7902a62c68675004a1b3499080a9161a449c2bf878d1ebe058405e846d00aa51042c686750d9a4c845868f5f02c2299c19780f31df217f41f4841707a616344fa8a6b123a277451d80e90b860a1c575847924b62912074c9f513ba28ec5bd91a6817b00942c686750d9a15fc7af8161235e02f404f80e9029217f41f8809129764f2caa595fc82c305243b240bd8b1a19d42bf8f5f004a1b3499080a9161a449ca2080f3065e299c75f80bd0836058401287f90cea1b340a485fd07e2026c38e871727961994a5d954b036505866af8d531a4a36ac0b1874c817b0094a20858d0cea1b349908b0d14ce023c6a9940f0179052638e9386817b0094893808f1abe163433a94410afe106c6d5874d02c234d401f8561233d02a62c68675004a1b3496194410d16158c16482970152130407481d507da0fc40eb84970292023c04880931a560e1c37685d123161a9459d94df0ac20c242f4810b0d92248c2be81bf017a37746c58d5b1bb236f424e8408817b01340d0826b210241ec8368fbd20ae018425180bc84d712ac131826b219106867bc8fb103423b320ebc025098207541f880e90cea1634366857f0f1a04fc5d0954b052e0e1c37694330cc9075601280e90cea1634961857f0f1a376c6a1813f174208a46b64149a93a16142c08023068a4d0a054c025224e51049158d6d2932510436688710dda4fca012c02503aa16d2031c9c7135a077c4f640258cea16340eb868300c615fc09f845517420d04990878d0ed619d42c681d70d06018c2bf813f08aa2e846b684c10f0e163433a81d70d06018c2bf813f08aa2e841a0932108961e3407883310ac6119c1ec871d06ae199414f8025008e00f441e87e90ede21240a480a91d96110c69941499eee110c6a840a981520524922875700d238a40d08d1e90933b3c7d98f7b1c9234749778ff0907b2c3441e80f3065e24747b78e3d02ca3b0a41ec75f0c561c742d481050ec61bfc0b989f10e6e27b23c3c6750b1a075c34180630afe04fc22a8ba10e3a01cc33241d580c619d42c681d70d0615fc09f8455174235b2031c4c100c5074e3d381ab161505ae185870301e5018e0eb86830cea1e34078858d092e024c352868500c64ffc10581d3182e0e1c376949703aa0d5a031c78d0cea075c34180f10b1a15fc24b809101264d543428d2b09221a94315804307a6018c48f813b0a5e20f4570816b0f0e21249b9416b90fe27240b589d290ff21fc0b589bb0fe628fa43fc9b10fe6284241ec901122a207e48789030fe71b6c5bb452fa052295222cc7150d760d3a1a0c70d0d760d520ebc58d0cea0d0422c852f03ad1e5e079832f0f7633122bfc6d126ad14be1a2857f0e2a1b4409f41d78cea1e341a08459045207640eb84550b1a14bcaa5871d0e2e0d4438686c88a5f0f5409f86b926ad0d0633a87970b1a1c541a28dc309a21afc1a0852e8f7754543928b0a8f2f19d44fc84c10f1a163436586750922024c03986a51cd21b3cab982288f1b19d41ae827f2ad21e3433a8797048e27e23cbc27f06ba19d4850478d8b1a1e5c13f807909821e323cbc35d0cea09fc03c825f0b1a4b0c08794248f1b0d7433a825b04be0f6411094708b1f19dc2c789510d7625ec38e94308ec316a4a05475d9012015a3adc465057d09c61c3829704e11d4604d843e8e9b102c4c444119a8a10423a0d18d188e24ea32acd471345188633d8377a76a53742bc804925b10c8e19183768c3709f433b8363070a1a0c747887f22e116d6342820e8a5714aca7745238e562c2a25fc9d30e4e276a257c9c514d6282ca8a8c3113b9128620c956515ad127e7fd951488db1b1445182f7107111a60b48f2688a3465c2fc434b869608ba05ec88d21ba1eea036c3c7080a468405e93e300da055a05ec3c723423e9c202801d002e02f405d853b1bc656e221fc09907fd0ee60b183b8882346cc29b43b58aba106a1c8c64726ed09965898a6684c308e443b41b3a4024d02055c5230a363b7a029c0ab20c2014c831843320b6109c82e843f0ebe419a029c0ab20c2334c02981b320ce110c21a8d8120b602640478097077e4afc971904b1c963ed420b850b0a4a146c83286910b62066478e804f082209941309059208a0e441a383b4882302ac83084a100b61d04aa4846708d6158c8d9905e876b09845a990448367014c05590610ebe0dcc309850b0a3e29ec7d39065011e025c2348e4b1f6a0ed43a8883d224505fe0b387972615014e05590610822417420f842920b6419c04c904b00a602ac830849f012e3ed40478e4b00b606cc3a890dd20b22bcc04c904b011e392c01e80ab20c2025c7da81b30ea249f4228875b103e127c2d88199097e1a2c0bf445181564184233846b20be0f04a16845f07f2411432a85f3213a3ff20d9c03d076a119c235905f078206cc1fb84fd1da10ed67f881231da105fe01e808f1c96016c04b8fb50132412c0559061093e014c0bf905f0782048c08b8ed11e3a))) (q (ReplayFast.packedGroup 6 0x131c8e185c310521fd20c5c02f0abe1edc285802f0c8e19cc2bd820f0a861b849bb868327fa0c2c095812d024a062c0e186db0666110c481890d12320a1c26385c315d61acc1e987cf0bfe077416844438db606ac4e48a0f14360a1c39c433393c206ac48242d192064c1448441c3943206ac48b418b82ee1a549bb830b005e0f4c04a818b0816275c48b89ef234e28d20c5cfb91ac630cc3508fc30e5609e20bbc333088500be52c861f13b605dc060802f123615d406e8205089227cc143832d116a290c36f862114723adc0c590110a8a131c6fb8821105634e441687cf14be4a649688a65083227dc20585b10a320b440e1820f098641e2224c575040a1fb4504801302ee030430f89db14b222d458087e681bb03740d2857506c62d8c536832d04f60eca06ec5750c3e276c06e830b111a29b43a7818b947215d445a802f02ee187c8c6811f038635e451584c30fe20f6c7ef40dd8aea187c4ed8a5902ee03043918a6d064627cc94c87cd1052154451c90110bdd00be2ba8205005e3c4c504402f94b2147430f89db051200bc515815f02ee030452c80dd14721c8c53688b5065a290c2a29011104e20ac9bb8805102a1f3c31582af07b635e48b2844914ca190c52f81df200211da017c61f13b6170450482890b2a05dc0608a5901ba28e43918a6d031600bc1b2949b0ba622d4534836f148640444108bc30fb63af44e1418b94b2187c4ed81770182170406e8a390e4629b4504943b0316290a3f3ca392876290a2e0c72f224e1b2c52f8a6d0e4a1704a868a1c8f131d7c3c4417782ee18865b18a6d0aa32964395874f143905de0bb820596c629b20bbca390c3e276c52c8893148625cc50e81771236030c80888271056201440a87cf040a282491b830b00264ddc0e1862b145635e426183db252e3bb48b289c307ea188453241c38c3e276c48d8a390186290c52c901110561f3c1028a09104220cc3f38a4f1796270c0e1855114d1081630f89db23de1fb4185929913e5070e52c861f13b6030c808882b0f9e20843ed882710ba1e740e18215246e297c207830b00264ddc96889f30c56299436f82cd04091f9e30f89db14b24a84a11813b141223dc8f78285109d15465218a3914b2187c4ed891b01864044410882d098e15443438a65101a47dc52f85990b361724a058e15149d05de4b98a1d0fce0d944498a43147229642a881b9065a4ddc0bb862b145635e41ed9523104e201440a844900aa47148d4489394b2062e45a851c82ef16540c593f1011e05dc9e4855d2115187e52c80050a391756009861e879f0f3c22f45cf8b9e1752403c631100d2236009948490ff2e4ca52402f80265182014c029005d07960f28d2290932d0c5ac484780262afa40bcefd02b11f5e5028f1a871f0e3c3eb47d58de636da3b2c6cd1d2d0c6e26c831a8e0f1c4c4be46e386ca029228dc36b1b8d125628d84948c8b01243ea428b80920a2a308c0c30992050440b926d0c2118be190910e8bdf22d452145d3865a49522b5c59323c602244cd85ef10010dde32186730c8a25242b583eb06ed15e642386f10cf61e342e9894928824b442bc860f077e1b8a2e9c6f1108e21241978bdd0836174c3788e108ba71bc44238849065e1c743838a89146229542cc8bdd2726150c09688130c5e0f4c36e85d28c5f166440983d30c5e28fa383c6f113a6211c424832f17ba0dbc3b2934d26ea077435e85cb0e02150c2af8a3128161664aa2870714024a143e2882d10fe2d341b88bbe90ff28549b88371167d219e33d91528ecb0f4c1b786f113a6211c424832f17ba19ec54486832726502c51885430b32219c5a68c23177e0a1c36f91c3098e20ac96587cf0b7a4c140ee876490cf28542e986dd050e0dc44a28a0106ba18bc61289830b86529c60e92ca8c5f102c8ed45d3967e18bc2e94849961a4ddc52d48478de2191c6178a5a8de31bc4423864714b5211e33d909305f6027c6b284aa8de31a14378884914aa1b54423891290931bc431589d314aa219c37a82031092210c1b1837d16422dbc0ee8c150f9621845238a25250e3d0a424c36f10860e0c1be8b2114022d1c0ee92808de3424c5af86f50cf61bc48f484aa908f18ac433827d06c6274c9618593178a2ca451881dd070615541eb8a009087312451846458c8a510487886e2907b25d46b848378026219a19ec01301b60cf23fcc387052e510c4388e908f1b004c4f594af13a51e1e2e4801b07e62c24a0f915902dd1dfe1858b8e8e9b1bac3678b250e83559476b4665837a4d5231cc8710c7119263938a008b0b366c37f8da6817f162c8f684cf003e034407f80bf0d82105ca4340e38542038c42185048aff1864518456b8dc64e12255c36304fa454c17d447f89a2162c2c3847f203d128e63d80379a121094680402f805e00dc693446d988e0cba22ac64916b9110e7f58fe3084a35aa204c6e912c10fa677c8056879f00942324357896e11dc986856a857b49fc4ec40b3857a02ca1a2c4d11e610d06289817e866b269c4c6844d12dd0c465868335106e0c4422689d9061a2d6a19fc71f1bde1b22135ce870bf1099e4d38989127226344b78a731295075e7cb88471fa9075604c8b06837f004c3a041b39d3e04ac4a741a18b9617f20b0c1e303d205949d7414996fe35ba074c125021a253c61482ef0026) (q (ReplayFast.packedGroup 6 0x6f401a85ef0d06190c1f680130c5613922e0c01301461704a608ea11ade0c1c0968655884e389a310c281013202743104643898219cc01a86428c731bb4366829729320094a3182e509263a4460b85e90c71191613f84688c8712d4249864304fe0b5a321c6730dda00d436684b50936124c389933505ae0a5c6f6825a8bdf13043428673006a1a0c87883ff082e0a0404c809d0126223c25a83f107da26042f784651d6a2b2c9e383870e3a0564a2c80ed0c430824a61461f9626299c70d891c8bdf135c2d48bdd1629174e3668b571712008c0e493c68b834a9c1d945a399361c522b2c1572379153e36586e115ad151636d86df13dd121e7ce8c0e88070fd41fd804318690f6681a902d083e40fa1dac4cf242e3cea1c7c86504b210e21c6c01d002e473ca2e437784be0da601d8ac486b73b1476684331d950cce24384c2863f1514a7542dd8a8e5332166c0170036117c6f542c79aae3e942158fa0858738141f686791f561d6a15cc54f0e4628fa058c01d01aa02c455142b79c1a294a152ca1b123206ac52b42a380660ee214ac33313d500d6002899d006a00ba148c68f005d078e49881e31acd0a2e8d183751e75078e21d8fde806b311c195803482e718c44df40d391f60572064c48d030500e64c9872b12b900d662386e1000a1b448c6937712a6191c01a84a9019204a4047803901a60a2c01d855f0aba048c0b9841b1c46114c34b8291172a396c49a92c710e2078a145cc47231a03244a9808f26ee04a401a84a90c8e1e84341855f0aba2c8c091841b058e0b0c38986c7052a055414585d307ea160c172428b858e1c4c04784a907b2078e2dd81cf921612dc489410f927a12dc4a140d3851e564201ccc47231a083c01c81231e19032662389530192034c105820f03920a92069c0c9116e311c8c6855d0192034c7ac8c4726ee191c1fa80350952254c8c6841b039e1a7c0f18c29021e0b72064ce9d019200140f4d28f1461078e01a84a9188e254c4a78013041e46342af81cf13ca30a4087c11308b50326623918d12a60ed42718c4726ee191c4a986e1059a043c34f820f019105ce62386e126ee191c0b9869f0d060fd436886f722562e546f68c58821f1b44147856522560c7a064cc4709c61b8400293770c8e0b340b983f50cea0da41ad80350952254c34182b701924e24322831e8193138c1b482b704d20fd416e8105275e311c151812f0712055404890b72a8a07a40f193cb021e100c064828b0456394a15bc4e307ea311c8c685430dc21b442b282b9056e37b441e871524be12341bb81e3046e394a1b4d233188d0d6e62393770c8e0b343708173006a254c8c680050d3e1a0c2ae801309c609a41fa8c47231a150c9bb82dd06b60da40878cbb020a08ac1fd877f008610ac1bb86451a410dde4db89bf101a26f21b4d545188d0d6e0098388859b00d42548c4726ee191c4a9918d000a253c009820f0302157416e845b059a043461f8e2307110b764f689ef0722279a0e7cc4712a64ddc323918d0a8600142ae814386ee284201acc4726ee1a7401a411f931e1cac4ac40ab8f5235fa01acc4712a646340a180ab210600d4009820f26ee191c37080050da2157408f81cf0a560434082801d002e007c14a94a905860d9c96341cf8026116c2f789e0823f311c8c6855d0abe254c0a180ab210600d4009820f0a864ddc37081170252048c0478e23039e0a54148811f02aa0da40c84291988e4634091855d12a6420c9bb86470e260b1c01d87350b561a0c08785a2823f311c8c6812326ee04a40478187060e050c4a980ab210600d400981170abe157410786470c56150c1ec811e839f023c323862b12a61b4481d82c31d261c4c1b3803b07b24b1c2d5857d060e047e0748535039d03a64a0893d127e48944a34035823e00d2055c143188e254c9bb918d01d2004c14780350156047e091894e81d3311c9bb869f0286254c8c68005041e0b741488e230156048c08f80e9030102ae36880ab08350b7662380051c21050e62393770c8e46343708005028605cc22986d100260a3c16e803482e71b441ad82910f42302412986548287311c9bb8647231a1b843688143006a13f409183f50aca36bc23386751eb20adc3d5811f0e2a3e447e8848d1c6639c20a1c013188e4ddc323918d0abe15741fa82691eb2174c0a18113021a1df20a1cc47231a4ddc323855f0aba0fd47ac85d308ce09a44a983d30c56001454a85c1188e4ddc3d081550d3e311c4a9918d002617bc107871d071e05cc08f8091028505ce3e4838d1f8d050e0b9814318021d243a9861f071a0b3482a461f9cf64c5486345ef8e5627aa2e9c3f50246016471185ab19760fea2e0c6f7021e16aa2d1cc47172a19dc34286e10da216ac2b7857326ee09fc1b380050e3a1a74a0b94292a4e45c40478c29142228645068875142915d66a48b968aa304041e68c5b0d91151600e850904d1053e0a7836c8a3b0f7c2d1451986c62dba23bc5910c1911262f48ade888729c401743918a8e20321bbca0f142e203450c418b805e191c565802f0abe1edc32386730a160ddc0c5857b0722191c33985f70d7a1c0c09686c51d2616f42a184430c8e2d443958a0f07b6130450644438e56272450789e1098e2c6a1c8c3d30a160ddc2a1839106561a0c39589c9141e28644f08a1b05a3) (ReplayFast.packedGroup 6 0x17b41978ff7287a0a82070c67d0905034607086eb006a133c367919703f21b3c267806f01a21bac8cb80e101c50b1e2ad86eb006a01bc0b484cf0d9e457ca148483234a11cc7e69527232e0b1c07080d101c6221a163c0990d9e1bac2ad80351c8e012478c85ed1fee0f3416344738ab605a48af848304f611ca241c6eb006a01bc26786cf0e1e19ec7e28f190a0111ce0b4808f0ab61bac01a806f099e1b3c8b8825700e2465c7a980e301fe034409840e38ab6133c367802301c63b54a9c438d82d2130c33b827d22a50d363758157069a007c1c694eb18211176a7285e706a50fbe33b827d22e24dba1e2c1690cee301218dd2b304bd0a6606d8ada844703cc197846f145903ee01086710bae088c22e406f853203ec037816921aa0c6c69784130de6133c3679197284a42c470e431b9a5e1b3c9a3841685330a642ad810100de1bcc0b484cf0d9e3cec280870f14660c6c90088b085330a64697855b020203ec0b492d729d60efc77b88b100461c3c021803d04be0b1e04e81308533156c08084cf0f8212cc1f7806f0de6133c27e853d077e105c26786cf038e2f520cecb35033a10dc70340fb80de4524080855b211101be32c86c501f601bc33d85f7161234bc064865108262e22147c299052e0a3c0b4822f04fe3d4a037c0fb05360a6414b828f00de1bcc0b484cf0d9e156c7238501110e1c3c77440fb81f60a6414d8e35004503ee07d829b05320a5c0378169078a011c0248043094e0b1c3fd870f0ab20ccc0c8885902aa2ba418389a8878b05a4267867d00fe0be40229012858f006c0b484cf1f8a1c3c2538e1c81f70a6407d8169052e01bc6f6809d22e103ee3878ef680df0f1414c829b090601bc01183c71a5d01be23981690d9e01bc27f8ad080df0f1414d86710d8a0b1c23984cf0d9e196407d84db00de17da26dc6f3110d03ee1e286c509060a6414d80230cb211cc8f6855b2092104c89880131eae216434184c301f618b457482fd02424432241c0e108e734bc239801b0d0e105a22ec45d0cd111ce1e282990536008c71a8e46851b0284966406f80de0a32234c2ab13a50f168a481010ab6173a18bc9310882078a163c16921a9075650f891d0356296a0e3c01f003a22c413481c7024a07520e3c4db053600740e341d589b60a6c13490ad2011071e0548c4c8327274c9428a0081f316a455893f48193032437680f900de1a0ca5081930b524fd4a4c8ab08327064c34e80c900de19cc3418193014202540ea82c7013e1a1419486c5078a228c2398f2d038d0b1e01a8049240a307c43e83f683ab1b340b484690422079ca9385f30bda0c5c14b822e832701bc0648685032607540b4827f0422146c1ff8597126622120eac1d521f601bc0ea83ff0192064c02b86471071075634f8093013a0a04064806f03261a0c34283290d8a0f144518473038f00d48e091fd043e165c96190a306d9064e01a86cd009217cc2f683ff16ae09fc43e8e7e80df1a0c24186850b8219cc01a81c700de09fc34f958b278d01be07c80c9038e062431094970b521a142e0819300de120c33980350d9a0ffc2f58b570ba6055c35b8041007620646228ae31a5e165c96181bd06d9071e03784830d0a17040c980f901921bb401a86cd070a0e1c82192c303aa0ffc2f5871d0faa165c26781c7202907561c2806f006a0e1c82192c3019203e4241827f11b6307c27292310c5101be34285c10bde03e4376810127ea032434285c10326120c34184610c4219cc01a86cd0c7a307c31c806f013a024c10f8bc71e622e1409281d480df03e4376810127ea032434285c10326120c34184610c4200d431e8c1f02ba142c1ff85eb0c2e023c0378091058e174a30bc03509061bb434285c101f204049fa86830c7a307c3668643012e185c10f81211709190e34285c103260ffc0db8c448c7b19cc0b4827f17d601d478f4639899e548407392208c43172c82444838ce603e42fe85ff0c8e1884361848316921c7458a4483819203e434285c10ce617f42418621070a1bb401a9043258604049fa86299a5e165a310c6730bfa1b1434285c1278d120e36284828bdf0a5c241c387278d064e0c98483278d13960ae946b02a9120e08080f90dda1a7438e8e2083a31c9454041938d8a1a749ba40f98d0a462c20b85cb26ea1a7401a8685082e008400d86732316172c2fe81f302d2084437686cd05960a5c13f82310416007c064863d0d161a0c1179527011e024403a81552462165c8c5850b05923b9c38e90830a6203dc55d819304c609d43df924f24f203e48f08d4d1e5210cc79240c98d0a19cc01a84c10192462c20b8fa70042006c2e584930bfa01e40f940c989ca024c87d86cd0d0a13940e8807700e600d482192c30192120c2f78629171117be34284c109ca024c366809103a201dc01a904301921704961858d02b2120c047850b278e0b1e38e80130592253c60c8987030208fc174826307360bbc83f930300c20b1a2e0d2071a86082a0e8c6ed052e0e1c9e381d1041513962f784c10ce61b34272847115e217a44c08ef30d060b92272c5ef0c8e130437680350d9a004c34186390c860fb42f489811de6139448e8a511476282c30889dc89cb13042f786470d0618e432183f107da00d436685e916ae03b44c08ef302ae18842f9895f0c8a08aca5c82e50b82))))) (q (q (q (ReplayFast.packedGroup 6 0x134401a84fd1ffe10145a8865108124e0214ecf330b1613442c1908b01323f04097428d81325052145c723106d08f61c39544843b01ec1ef8802842305640ab801708b9078e04880951bb6531a0e0c335043616b202dc05b0e46229a0b6c571027d054616b83ce80c3166c8b684cd0db6102c2a5851480bf3a442b9949880b7016c450872b114d01768738fcf072642f202dc05f02a222bc002936500ba016c45a832d0abe018445f88e511c2131c8f788cb11ae1f7c3f188250f1629fca918e9b11da234c404889680c34d942af832d116a018441d87e502da235c8f781c082db018441a882f104a22f445d84cd0b3629fc4fb816d118107060308835105e209446388c90992166c53f89f7119a05b696888aa80c301740308e4322da237a0a8c05f11e623ac45a88e7099a017403080050ada274c41d87e511ae3c4c500405f80ba016c01a88a703c623140a888cf11ae1f843f1879d102a1e2c0e088991d3605b43d888e3018234fc02f86cf0b16469445c405f87a6018402d805f047a23e4a6483ed11b9070601a88c502a2233c46b87e110c220543ce805b00be070447c823d1cf222e447e80810d06237425d88fe83830d9401a86cd0381054601a83590706227c3e888e9042222640a887b306a606ec33388908423231402e805b0f6254a447180c3291e3a6a0f1c1e3006a22720f1c1e3112a1b8402e805b1e263fb410e88d7118e030c74d91e50421087602e805b0fc61e2c74d88a4842322d419691ef118e0b7446441e38d9600d41b281c18f624d4208ec6f5006a1c8c19e40f78e4603ae61780db006a1bd419e89d31626077c330888301c2039615c80e38a860c8410e40e19626004c37d91d50d4e4a92068c58d1ecd02fe4b78b9103562fba054cea1066a25bc4cb84b7220501c605f80a900e21a0ca3e4071815219c40b48ac72a5203ec13d80d100e20d32068c6cf00de02a406880e30ce205a4a948ac70d0e105c01a827b017e1bac070838d04b6507c341808f1e322a82071c0350e81038607080a902d219c4563952901f6034403780230d0e00d426786cf0e3a572c05b874c81c305a462840d1815205a456380a90ce2553c2ad86cf0dd6133c05480e5232e03442c594cb01d634aa068c0a90dd605a446c871d1c3e10441e840bf815219c40b480d12a9e02fc38e88d8817f05a40548ac70ce254a407d86cf15a201bc2ac86870d0603843c380bf01c503862ac8e0881531bac0b484cf0d9e02a42ac915f04221c3c0709429023a130c0b486eb285204749c9918d01ee18d434440f782d21bac01a864d01ee184c04c809304020dd47e6411da72600d434f864701ef3d5412b40e181520844387855927261d9c315918d061605a48af93650dd601bc267856b0516038479d80c106f2042c16a83530a7a0a1410991770c261a2408e81210d16191c13f869d157603dc0f08263046209d43df879b0382115a0f0c29d126210cc0f141c184620a9414685dd1bbe4eac1f081c1055a0782146ca170356294a070c0a90dd60a2c0b4855927261d9c8af856b04221c3c068862b231a4d9426786cf07a61d7c8cc9469022203fc08a80e106a64e1c153821307860a3443782a50bba0ada145c0a90e3a0342108c16922be084437240d18ab24e4c8c686eb099e1e2429d810b1e7502a60548b0d07560b1a054d1ed01a20eac054827f28f902a61458317015211cc1fc870f0cee0ccc0a5810901450fe62ad828b01a203841a680a90a122a6c23083f9006a05a420944738ab60344070850905162a6c23080a907f200d41a68169099e1404387841383f2097a1fcc0e1069a03fc01186eb02d219ec76a83eb0c42096c7fb853128a902a614580d101c20d342ad85090dd6133c367853d08260efca5d945d07f202a472e4413899e156c375853d01a203842848a9b08c20a2c1d5803500de05a428089570e1e549c209825f0426299c3448473237e1a74111447383ba2a943188ddf28fd0c5e04e828b01a203841a6855b0a122a6c1d58461013e1bac01a81690d9e025c24184730046129c387952704be0c5c88d90b105960802253c55b0dd6133c0a58501020e1f621a6c55b02d2133c00d8fc51c3a1c3ca1c43178dd61c7c04b855b01a203842848a9b0756118404f8035051601bc0b484cf0d9e11742418473069a008c95b887f062e0efc8cc811118362aac18884b7228e455c2178dd6862f11cc01180970ab60c5c33f44838ab61424037832f287a008c1f58222875709ec332428b81a2024c04893550ab6034407084830dd61b3c14583ab003e3f94a2e43ab81c2120c0488095011e00d4037802307d60cbc07981d507550a2e06880e1090611cc14544838036010c70e44738ab6007c18f8e1c8517156c06880e1012a023c011828b077e0c5e209864f08710a7618b8d608517156c06880e1011e142454d8095053a1c3c04886eb00de05a426786cf0a6e0804437886523320f4c27f899f0c561df41458a33042617745eb429d8d9e2544a3e40e18ab61bac2678019003a0084993829d169e477c791858b228903462ad86eb02d2133c36780e1159e0b1c037855b1f9603443758035099e1b3c047847312ae02543ba820088e7156c04786eb006a1b3c96e8043012222c45f240d18ab60384375803500de05a426786cf1f9a096c8cb809901a2391c8d180491e32) (q (ReplayFast.packedGroup 6 0x1284241844f1e824b0c23982788907134c94a4279a3f20774a69827888e7104c339838512921a0c40c82a305020ffc32388490c563d0401a896d089e55044588d4303ba09e2227c4c1238d104e9a983b98ce63d0401a868312921afc35e87190dd6066c2fb841b240a1a7c34e8465238e534c1dc809707620ebc090894c877319cc2fb869d054e0b4e74f894f02563112151c2110a2e0bda13cc28d00a30ae4209402d909200d41c5868b013e0b4c185847314ce29142058a51077200b46e08d291ac6374c6e682a31aa900b62058051004e00b473e40518816113c13c805115710ee68658f0921b23bfc7308d9f21a600b41dc4473857203aa235c0351f31117602b828c889f102c2cd8dd321b209e483e444994a229ac5228a2d16fe1d0c52d4413851603ae7a783d70811038e9028c1f09c1038658980130e4a1c8c0718413006a274c22480c9177a03ac54780711462113c070887303ba146ca60444f8e461c940648bbd01d62a3c0388afe88931c8c589801301c61c945d286d722d61bea209c95b01c72c4c0098f37275a038c7854411802615a2204c723140103de5058a0301ee26ba108c35927a20e0c3e880f102ae24dc10844078fa22bb21fcc6cd18a9016e02d959a8777016c1dd43e180b64f921e8c05b27bd0f1602d873a8787016c3e143ab80b6483a1bbc35d2586017c56c426f813e0ec211ec03513a20f142df837704de00d459b823d0756157454b8287168e1cac58f43ab847a00d41378b37078a18c41e8901d10aa1f3c1d5830b181e27a21d5c3c3083600d41378b370bb607d41e28377147a511c205901b0722175211ed36304de176c01a83ab03ea004c59b83c3078a18c480e88550f9e0aac14283c9250a1bfc80d840b246608f45b843d184de26e21d5c03504de2cdc9bb830b078a18c41e18a990d060eac42a87cf0bb607d41558285079240e42058bdd14790f2637086cb2be10f1652583c38d0a2a621c6c1df254a4c121c0d039208204b42158d7c86ef0cb40de8a9905a60d9454c838d06ee00d41378b370d060e041d5d29314990e4e9b283b1075e1bfc561438d901e2a621c0c03523de29344dc891113a21ee44ff43798abe3a7a1bbc631149509be54c826f0bb60baa1bac6ff129d0bae01a83750d0609fc260863b00f20bac172803b0c450dd613f8677006a0244260868305ca37ec12f86f9134612d2137ca9904de1a1451e8a471446201c5254341811e0dda137ca9904de19dc01a85db00e205a4a708597036e09fc03a8377014509be54c85db04de0aca18cd4291c5e08ba159c3f50d96028404f809b012a1a14159841b2a8a1a7474f937715960494196838912a2165ca939071030d0ace34e8bdc84df2a6434e8a88846f102c87741d78cea423a0d7c2fb09820e3404a92350789067e3938a468267424c11740cf8e46220c3e38334818f1cac500406d8b0a3692035c06b046e08e466e406b998208d4661404f9ca6067c11b900c80670acc8cb8bb4800f059c0cc88f10b89000e0478e770136026404b910d21860c6402c80c702460424001823104724bc481181cb255a46e4a048771019d000e02d8fd51e7e0654027910f0b6e39dc67b800302be075c1bc806d0ac6441c24e846b000e1e4440e92ab272209bc8c8400790161d4c227800700d5000e0ca87ad035e000c019879321ee493cadb92be818f016418c80971faa026404d808f1cee452c77283750b7236543aa876d249e0d0479f8133014e4c2c063850b09c6101a1a0ce771dca36543ab8795221a045c887886b0332444440d843321ed0c66880809b221a0c64213910e8633016404d910d012e3f5404c90c3011e39dc08b81231e7e3b940ca834122220dd418c83930e3a43b21bad0c31cee08c411c92f12046072ca294341832a16c41a04319811e048c73b914b1b723b9217ac31916be00bc9bb82f486a70ccc48e431996be2d8a0fec1fd06310d36522891d1476030ca1d9011162e4cbc415433d8dc200d44ee433593a62abc23443199e1e00bc39086e11e1e0c62199c92f13b90c5e3908fa885bb036cacb42d58c7e299a163d1110c0643fa153c0b7054e0c6415bcb63054f02dc1858035048603ca14ec92b00c10a3648e89c5145a24ac5358e571415090e1409530837f1a7ca9840b7a8160c2c8c680b70aba16aa0a1c3c90026279a05bc0b7037a3ccc146862b04860c2c01a80f3037e150c0a1428d86164ddc01a80f3037a02da121c0b7061600d4a2381bd01e502de1858035053a02dc07981bf26ee1d842a1862b0287090c34186470d0a0a340a189d9139e27341c089d482870c340a1428d861600d407993770c56004c4f389e513da0e044f84243806a301c3c640b7853a004c18583b11e6602dc9bb8561051902de153830b075a0d8c009870d1e66495c12183b11f360a7401a93ff01421a7c1b98093282a0adc2b086fd058e04bc84581050b0e007400b80b71246182c3318688858f1c3400980351f821ccc3c08eb7058e55dc2248b4a858f1c44009830b08b6126c0ce8dfd00c50ade388801306161b0c26f94ef025e02cc3989577055b067422d8062854f0c2c04c83b0853b004c1858035288e03cc7cd83b124ae3ccc1d6871106c60a7414680350616511c079828101423e6c009809901260a9c69f812f25c6422c1048905123a0c3c48142a78b16) (ReplayFast.packedGroup 6 0x2a9a02dc02d0d0a105c34180350292236c00a80c9161a133c05a80f3065e016c79d83b50a6e05d497e80ff00c2027c04b8c1a80c351a43be809b0151016e2ad802c806700b426780b5006a1b348cb8c1f240a07ec70e402d829202d400a86830ce600d4366805b237e00cc2689529011234fc1f9802d1daa1144011403382921a140a786830066015c0d38a6708921b6c52240338ce61a0c02d91b900661a940a4809b012a02d404f814f002a00d43668c1f2b1601841f985ed21324734235862709ea4b0c1b6827108f50186339803300b61a149038035183e053c00a80b50d4a16ac04d8095013e46fc20a86cd0bee1b0c5a4841302ae372c30f94c11bca296c4c4859b1319016e019814f029202d400a86830ce600d4366864101e6106c46d80610906035460f89610d3a481c40c80e7232e073402d8201011e025c0a8808b04e204840ae885b0f32530a045c201011e11bc18285d10212484442d808b015218cc15c8e731249016e279805b011e04b45488151961a088a02dc0f316f2253c60c8181036604641978263130e0bbc9eb82c9032a016c38e839b047d039e01a80f303e6010401d82d281ab19cc3208015083600d4341814911b60184241814f00ae17f46a186c316da035434e80f30416039c0478117025a4f4c11140e7836607544c340d58d86255a030c0150292053c320884d00ae20e2019c69f0066018433980b5011346fc45885cd0bee1fbc2fc40338ce602d48df803301ce035476a83290fde17da019c09d0126061c34180b5029219cc8df845f013a00cc030875902a202249088b9882a3164c26885871a7e05f404c8f5b2351018601a8683002a052433991bf016a117c030858b09a254a42c38d3f005a0db41a183f3264e1d92030c67302921a140a78683002a46fc20a8033161a299c01a8151002601820a8c0a1087e2d72019c099013a19cc8df8685082e02845a881510d0a053c0a480b50066015c533832909f24b0c1f980150d0600d476a802d14b6291414e8a50806713c40194151806a00540a780b51eea04c419782e926a5053e05a86470297157c38040338d9a00cc84c414987da16443398149098212420a4c0351bf60fb400a868302a20db45b684d112d902d600a86830ce600d435f80b507da37ec5b682bf02a20db205ac6e9002a1bac20d86830dda2c3437086bf006a236c05a858b0b0e3464845871b041e0cbc0798a5b16fe3ce41678b2a816b00d4341801511b61ba437586ed0dc2106c19780f3161a24ac5bf90f880c32aac103831100c20c4a028c6e90dc2299c37686eb006a03cc19793f700a61c5c6f082c6805b3b1c0a740158d0619cc01a8f41005a0fb41f58015016a1b0435e85f923720bdc0288c2d183e0552028c673002a02d435e85f91e8200b41f686830d8246e417b81dd0dd61b8436983f3010600d47a088a9051a2c4c02840b5802a00b41f686731e820fcc34180b5029208444cd9333045637c404186cd08d611720a4c683005a005405a83ed0ce63d041f580350d9a1a140a4858b185a4c8422f813b1a1605541dc8d19017616f42f6871d00ae3d447f68a6b13ba271450589df249105269a983830d9a19cc01683f3002a1a0c05a83ed0fd21a149a9838502963d040ac918b010600d4235832900ae16f47f6814904cd052e14086a501360e1427f84fd073a505205ac3ed0ce61b3436186c7099e0d1426a84f50ed213c42fc92c3016a0c043a8814b073e4d4a0a5c13502620e74295871e802b00b41f986830d9a190432385e9109a005435f86c7099e1344a6b822b03b62e2c107401585ae00b42f486410c8e21341f4918b07da19cc7a083f301061a0c01a80150dd63c445ce81590296156c1da8281037a3a8c08a891d1ade346c2178e26802b0b5c3208647005a17a442683e914ce462c1f686731e820fcc04183eb0d0600d4366844f115211cc36493f311aa12840ac8b890746025c0e080150b86291410d826687470e8c38993531f0e0e746a743a38e2a13e49a98def212e0e8c09844a186b20e0ca724473889e19cc7a086830d8211cc9e882f7045200740ab4473805a113c1f68683115217a43208647109a0fa43398f4107e6020c115828c889f00b42f486410c8e21341f4918b07da19cc7a083f301060fac34186cd0b164c8422f858b1bd600741168d8487730fb41f58c2d2b123fca16bc6830ce63d0401683ed0c8e17a4320884d07d21b3427f932107d60fcc04184ff09ee300c11588a905190a8e6f08adc805b19cc7a08683006a1b34016858b1f56134469f93211ffe0b5c8058f21235e04948cb8719048500b61dc802d0546133c33986cd082617f46a185cb1c39104e022846a8547391c016427985423fda016c0350ce609e434e85ff0bee1b0c2e690030a0a157c2098385006a19cc13c869d0bfe0ee43418819054625b4227809f0bee1b0c7a089490136173480185070e26307c08282810b7a4fdc0ee80950d9a128438e8159005a2c4c5ed826684f300d4341896d0ce620641518413089e0a041dc89490d9a0e142508f4102b2083c1ff862b0c8e09e40de8ea308e60484aa08c4488e7252442484830ce611cc2fe8d4300ae1b0c4ab8543089111ce42481dd29a6014453381c10b7600542e1826684f3104c1c289490d0619cc40c82a305020ffc32388490c5600d44b683b90d9a))) (q (ReplayFast.packedGroup 6 0x6c4366895101721af42e487030656014205cc1b10cf617e4a7381ed00a2068423e80b8819306c433d80d7237e03241ae80512a520c542e48fac819306c406b80ad967615e2046c051036204cc02e867b011a09fc12b408d8cf606c4046867b00a206c4099805d04fe096a046c24d012a1a9202ec051036204cc02e9441011a025469d8254811b06c413f8ac280bb02b42f6871d04a21c4c02e8a8b031101760d8867b04961a9405685c72126082c0b486cd011a1af456b80d10bda1b0c38e836b0e26014434585ab0136161c68583091a7a4e4c2bc881303160544179805c815b023436695fd036205a40f79093124216aa046c08d02d206c433d86c50bf2092c561871329ce56fc1b58051015a1b1c14d8deb0b5502b60d890930d8e0a8405d85870b5502360288ded036209fc43383fe810b068c1e240618d161cac02ec18b142101461ae81b101a219ec36680c912a22c3403080510d8616f435e85cb0b8e017438f827f082e0ffc0eb809f012a097c12d86b720e205ac046808511a22a24133832f054502160428596811b01c42a08597015a061a02ec35d0d9a254433d81b121261c7413f85ab07fe075c03880950b2e097c0f78c7c80a3018406880c9161a19ec0d880510c1e1bac9bb816b28da023438e827f07fe075c04f805c811b06c4375867b212609aca73835d0d9a1c7c13f945d07fe094c04a834704b501460688b0d00c2014433d81b104d6539c366895106ba424c3428719011634ec242809504b6446c3648be70119022e0d8867b208d01460d894e70cf617e406886850b561c7c12c805080c31b344a8816d011606cc030408b8d9a254436286bd01164adc2b9871e811706c42e586c30e3a09fc1ea83ff02a61adc76440618d0a06c4a7383d30cf617e40ee80c915de0d74a9480d101fe4e4c370816b0a86018404585330292243a045c68b0116274a07fcb0d021203fa0d9cf3318260d2491841b18c8e06be0688d3c835701bc779859680bb287c495805c834f023c61b40d18cf600d404480d11d1e1fa4323820281a3069c36680d106fa393c01a827d06c619ec1c181b30d061bac0d781b115aa549c1f783a503de079c2f5808f2426154449187d702624fd405d8494834f19ec0d380710382069c03886cd1c9e09f41b1867b0b2e429c03c831b23d21b9a0d3c1ab011200d40d341ab83561a143a780891092146401a86f10d0629142a58448835707343668e4f0b2e1a0c37383830e3206aa0e6c67b038342348be86830362230a0d9c6cd01a206cc727837d03821a0c0d841c184fa41da0d9c6cd01a22bbc1be8e4f04fa19ec17d86830c8e1c6438e856103622b54a9383a503de079c2f5808f12420fe419f8130836308bc91a8e6283570c6485341a78e461bc20d0c67b0b92089461540c981920dda0bec3251f2905d636581691caa0baa069c6470067022406a8b0d006600b4084817d0d06022406a8b0d01a60f4c342802d0d1600d407f86e1272605ac0308151031605d426389d301e2195c0a4417d81aa1a1451f817d0e562ea20bec0d5011200d43418b0d148a4e4c2a186e102d6034c1e9802d13ce273c5178a41136e284414385c3128a197448780f113f905d6345818b0a8a131c4e98aaf14ae196c52a41518d16279c0c589ea8213150c9c994de81ff299c52289f5147629ac16889dc81ab03543a88685005a19cc2bd8e2d0ac203fc04f886481ff1a1433980d50af6034c3a88089005a1a0c01a86cd0ac2219404a80ff0ffe2024a8391c1043e400c06c91ac81ff158443280951a7600d43d1822b0ac2537c1e980ff1c8a481402481d707ed03fe4d689c5135626bc48089b5061e051a06ac0d3006a19cc84d8685005a1a0c36686eb0422094c115828123161a940eb8245012a02348e091fd01f203fc0248057116a0a32069c7510d0a02243418673006a1b342ff85f703ba307c90286c30d7a3b54209804101aa034c1f2841716a2027c0bb8109042205546e588b50a8600d40a7c91d120624144838b1316ce0c3c1eb4109961a183c38181d481a7035433985ff006a17dc60f8ed500821b3436186bd0826022434180f101fe183c06988fb0e06061c4b694fd013e054207fc7ff01cf06ec10f40d581aa1a0c33985f70bfe00d460f8ed50082481426084b481ab1a1401a86730bfe48142fb86bd0832307c76a80410d9a1b0c20981dd0ea20224016868301aa2eac5a88561013e4ddc1968177043e03fa06ac685006a19cc2ff92050bee106460f8ed50d9a1b0c34191b90ea2426c01680d501ce0bdc3ff82cd175602842b0832d0e0d039e06a8683006a19cc2fb86bd0d0a17fc902841903ba1d44044802d1a7a027c380817701ce03fe07f810902931a2c0c589128213150c34582950316018489289d281ff243c50881ab147d039e0bb86730bee1af4380816b0d9a057c70b83891026039c1cb8a1081cf19cc2ff81dd0d16062c4dd8a5713a628040d887a481ab00d433986850bfe481420c875116a102a6096870081132cec044408b8316273a044cf371a790186518868b031628ba02dca3b148a28b45ec8b7f0b4900ce37580350c1e1c0c41c402d8d0619cc01a8015016a052401688db0066162ca94946b125900ce339803300b60fac0d0405b816a00b4267803300c200d400a805b23da22c46a1932709fe410c96140618ab2) (q (ReplayFast.packedGroup 6 0x3647e9400f811600d40018057183e02bc0ae850b017a3d040dc80810d9a07cc23581c91e62038c0c3808f012a024c007830b015e000c02b81dd011a1a1415d80d2811b000c02b85f30616022c0579159006a4814a0f84630dea105c328871d011a261c74f8181047e306408c839b04c60bbc05383d081c7000c0578035017a3d0418580c1011b015c0ee87231626274c5008a310aaa023205ec1b9011602bc0018057006a307c1b2870f0be217d4752815d2a6a023c04a80930766049421c40b58672038c57e40af8006015c05780f10d0e172433686f50f5e022c01a80bd0ca209aa057c00300ae02041c193dd0d9a0d6404586f5006a205c47b93d1237a0a7c341866d0d0e4c842cb81fb1c05020607a80af0006020434186ed0dd21bac369808b006a06a49028c1f22b2507c38c82b70c6e04140818b6f01f61e0404e80990262150c05a4103806a000c37480810d0606a460f86eb0dda041404580f522b24814a0f86370e3219b4057815b0d7e1bd438981bd020654fc3c08131011e026404d849b0be6537c0a241038dda000c37480810d0606a40ee80f50e320adc01a86370da6150c06786fa81f71c6478340f58006020434186e90d8200d41c188f70352307c0fe40b581ea1bea057c0b523de0c2c05740b58006202402b8081011600d48ac9205283d02be39180031012015c0ee80810cda3d04341803513a61bb437586f50e422ff45fd94cf0f9e222c58993ac81031ba437586d30006022c01a8b130572020405a872313a602bc500810307ae03ec0ee875c820700d441b40fb94620ae458986fb10e622044b889912432264a057c003010202d43918a31011619cc37582b916261b4c36091ef05ee0c2c40c86fb07a613a2040c6ed006a2c0c01a808b0dd61ba437682b916261b4c37d88810dea1c8c39091bb0e5a2ff418b8c271eba30e2001c0350102036c0458003010202bc07880fa81fb0634996819081f70d940dd91cb00ee4cb49f840af80060d9404580fb0b2a1ed4337917f0d6a09cc0dd91cb00ee4fc405781250216399c1c194d708b21d2c29e86670d0e02848c595a281f7020401a80db83ca15a2040c0db02960e0c001808b006a020407d81b91c76054c40881031b5a01d437140db80062fe41c1815301b620442d0870f006a000c0a98103011605744cc40db81fa036c001873d1cea2b6a0a8c12116a1052e001814b04f6003a0a5c1bb0005040ea12881081fb12c400140e18f4e064a05cc9a30805000e00180b906c63cac14c40b980060d8c070867705f609f434180b903ae216491a80c88173027c9aa400385ba03f40018385064209ba001c385162602e407080350822040c00183c72316078c24940038026000a081c0e101722c4c009841700070c840018b5c81fb004c01a8569070a022c07e87d3171503f605c80e101161bd43ee822701fa040c35d86c50502006c20b80a100261a2433784ad013211547058b5082070e14a898b8a81fb028405c80e10116056414086890a7e0cec20b8b8b0132040c0e38b50817303f406d80b881fb0e14342868701fa052c6c3942e8297022c07087dd02b203f434383851626004c89c942706420bb420440fda626022c08085aa81c33f8437a86850ca502b601a8f8908c9022e0c4808b10b207740708b1302a216a405680350e3a1a1415c872313a6280454683d70616090a045c0e102a2022c056868302960a0401a8b130b520ae438e81d71e6e06fc06d8b4106161bec44187230f8e03f20a5c67506c6429c91a920a81c3052c872808b01c20a6207eca0115821e9c23440e1831202b401a808b03ca15a465d81510b521bb41c280e10d9e134455b80fd0d9e0c8428488b105f2008c181818481fb134436786ed0d0e226c9f980fd05360c22070c03501ea03820c4c08b0962036c0c4828115b506260a881b90e3a003a0a9c03503c9054698980db0116565a0a5c0db01162b6a05cc68515b502b604583591e560b72045c6f5011602b42b086cd140a1f440a480b90b1a20246f985c71be902e605c805682931baca35923101f256248828c1281731bac36680351f12117c99586871826105c1e693f4815b1b3401a80ad140a1f4470785a9156202e402b932b079a304a05cc809080d02b605686cd01721ffc15c862b011600d4099c72313a628c441b80ff90e6244a07ac88301ea2652030c0350572018207ac8230dea309ca338ead237502b604586f529be2c4c05680eb81a22d8a056c0ad0d9a02e43ff808b006a00cc06bcbfd0e4646ec4ca830f1085034e58980350d5203aa05cc67316c502b6009862e811b49ec1eb408b9642197c2c58f4b09a21b3401a846b183e1c5c38c81fd280d01865818035019e4eb202ec0d30c8e034405c806100ba1af42e482c50e060234192845280bb035c03085c900ba02e404581b1015a51cc099867b1d9217b462992c30916096a06bc6a1011502b606880610b921af406b805d0b2e03d405c808d0159035e03081b10d7a052a05cc0610b9206c405c80d700a101760d880610cf6172402e9529017204cc13f80c9a2a61a9202ec0610d7a1724068836706ba0174056cb3b08a5018606881b10cf617e40f680ad16764e4c9bb860f00c102b60d8867b019202e407f85f903da02b207fc03503621af438180c9017203fa084c6db1c0103fe19285788173) (ReplayFast.packedGroup 6 0x15404386cb0d9e4afc080856101fd015601880e3080a1c2c384805501ea126202ac6a30062015436686cb0d9e0fd42b0843881c700c436586cf021204c4681844101c504c608486cd0d961b4421584311a22194c13f81f5093e332a084c0310d961b3c04381091a1210bc2b08d1482131b3436586a105e1040e6768489191100de02a80fb006d01f636686d1046207d403e4101888a10ec68040ff99fa10f468a40fd894603ee07d93cf18e103ee211843118dd03d6ac6849081c71584682407d80fa08c401886cd0d961b3c36894df093e333203ec6cb0062560a034d515199900c6034807d0062037604c8c7a806300c436686cb153901f636686cb00fa00c2034c0310d9a1b2c034807d85020bc2034c069108e1b3436586d103ca29841ef89dd0a161b3c03e840101420aa452d8be309de209c428880526fa111c4e284bd04fe037203ec0a100f9021e36686cb2af101f603488470d9a1b2c36881e514c20f7c4ee803100aa142c15494510ffa2714a8a859c80d300c413d80310d9a1b2c36881f5011a545466283a107521b3436881f50d9654546598031010e1c2c3868f330d0e024c1088c8301fa056448e8163196100c601880e304fe03d2018c2c90a161b3436880f504fe028404981f5013a0264080807d18ba31946318c6118ea00c43d381d3032a12dcac7806880fb004c07a827f0142027404c810100fa1b3436881f505921b2c07d87bb196503ee36686d103ea024c050850b0d9e03ec6658c831946110421b9599199a331c3b9812507ea1d4c64b84671fe103ee35c80a10d9a1ad436586cf0da254540e980af27f64b8406c81251a1e14f421b923d19f901f636686d103ea1c343678cb719e231b466284370856074c6768cef27f60fd41df807c81eb1b2ca3e4087810e1b2c2fd40878132021a075c6cd0d96193a043c281010d039e36586d101e5021e043827f01c50396023923c81c71b3436586d103ea1e5a043c6cd0d96193c13f86bb01c64f1c59e86cd2436040416486b9010e1c744bb40878d9a1b2c0928afb19b631ec6508cd1195e029c04340e38132082c00c80210d9a1b2c3678afb07f6193c6808c7b082e109468440d786c2026c3fb40d5824604a40478ea081a702f451b80cf01a60c2c52b8727116a00bc52089530722298a069c0bd146e033c91493650a860f7c06989a5116a0cb44c2895307222682069c03513b2051c2998a0703ba110c5f440cf811a29aa05ec88914ad02d633b836b12f1022e045808d80062c32045c33d0dc2296c393808b0dc228ea045c02f011a1b843748a6701161bb437586d30d7e02d434181af006618ac4fa828714b629144e28a6b00b6282c26385c31e8e13b4418844b14a21664a9d40b58dda1b844fa808d016a1a0c019862b0dc21ba453386eb050e296c5228a6b00b6170c01284ed14a102d637081ae811b02343708a60811b1b843748a6701161bac36980350b7e023414380b5028628ec263950a816b0a1c37086e914ce16fc04586ed0dd61b4c35a8a5b148a28ec26380b5069a282c08492cb0f8a0f8c1558a2d23021ab205ac6e114761bac5228a5b050e022c35a8035016a28b43978353287d02d637086e914ce16fc3698bde811b1b8437689f481171bac37094de81031b1cac495652a3101861ba8b50809f394c02781b51cbd015e39387a68083393412f400f811e0264a934003800603ac007401589f21582007c003006a003c0308015070a19e41908b26802b000c00a80410d3a0352020c003001e202403081ad0119005601a8003001e018402b8af91626022c04086cd015a471c33c80151bb6124c24880b501aa1a7c0fb804100e63a8c1d782850d560c2c38e80bd015e066c37d81dd019d02d601a8003001e2c4c40480d68083022c04080030d9a015c57c80ad001e19e400a84910926376c01a8061162620248e3868501aa1a7c0fb80731d460ebc185871d015e010437d88830f8e02d405e819b03ba0aac7a740bd8d9a1b0c2e58ed5233a153205ac6cd0d8e1b14235819a802b00d4001800f00ae2be458988090116020436680ad238e0054185872313a6210c48940af8e4615545184015806a000c007880915f2015c04580810d9a02b48e383f1037a02bc2a18015011e0b9410c40af806a0a2c02b80810006003c4048af901161b3405691c70e462c4c01a89d301fe28c2046c0351626035a030c003001e202403091af006a2c4c15c813280c32be4001800f01021b340308da3082613cc161406183ba015c589800301021b3404580af00c202342f580d4815f022c5c5405795f2000c007880901021b34045835907064f7440b93d080831b6436a8b39159231244a34015a33e2a7a007c00300ae003ca69808b015e05640ee86cd0dea00d490280150b2e1e045b186730d0a022406a85f3082e01041538557029e3e1c2dd809b1b9501063918b1300ae077401a89d314620cd43e688291086262c43d8966802b02bc0018057006a077404086cd002a010405a8b0301a502d601a8c1f0a860ae42679197082607ec28240418006015c05781dd00260394069400f8962022c0018057015e456401a9205283e307c04086cd001e1b0c76a84130082039a007c08b015e000c02b80810d9a02f47a0808d001e3abc5b1408d806a307c05a400f837200d40018057183e02bc045815d001e)))) (q (q (ReplayFast.packedGroup 6 0x10dc023804d087a007a026c6cb0d9e147c2b04047800e00ac0188fc92c12343a01bc6cd0d961b3c02380e50d9a1b3c1fa803700561a7407a404781ba1304015401f9a2a1a74015400780561ad436586cf0d72037400f8047000e14dca6f8d0508621a7430e400781ba011c00f802b000e1a7408080fe800f011c026801f01ba00c4366870d0d9e0fd424483bf1696268c05c8055010e324464f8007013e32f202acccd0a92325a023c6cf0d9a015402386b90d6a1b2c06e802b07ea3bc41df89a3091211e48c58681247a0064018870d017209a438585810d7604ac0928191042e08b4035801f18661584285811908ce013403d819925be21dc3a38c7f0002492c71c407b90ee320202ac01f00560374023804d00aa10f4095807b00f903967db852c80fb1a7465f407b808e049400f802b01ba013402a843d0e161c34384807b0d3a284a03dc04d03321b2c36785610a16011c08c801f0056037402a843d0b8a1d1c9258e390d3a32ba02ac12b1972066436586cf0ac204642858125194e025464e8c8b0b6605fa026c01f01ba00ac03e803119d21b343678431087a341c67f958d077e0fd464989a308ce0472023c04d00aa007c06e802b008e1b3436586cf0ac2149467784252aba33b2023c047009a007c36686cf19e610ec2178ced19de039409c404781ba007c02a804d0062337c36686cf022633cc21d842f088a33b4677804707ea374423381070205013602a803101ce013418e81b902261b3436586cf0da2079448e8be30666327a02ac03100aa01ec08481bd0639042636686cb0d9e1b4410e407b81ba007c02a843d00561a7467b405580f64fac00f80310d9a1b3c02a8cdf19da56341df83f513463224233810784c2331202ac02b01ba007c03d93eb00aa00c40838ce10026329c0d192bd02123352083c02b00f64fac342918a80ab00c436686cf19d20154233810719fe56341df89a3192604761308cce820f10f403ec69d1a2d015667a80310d9a1b3c1fa809f00aa33fa03dc07b00fa5614689407d80f633d400f807d1a0e4afc21d8cfe80fb1444083407b803e01ec03e811d085e32a208ed2bf0876329a03ec07b2b0a32aa03dc01f0062068c03e850f0a2601ec009958519ce341495e886d19b101f636586cf29be01f2083c6cb0da2050a03ec6cb0da2050c03dc6cb0d9e29d200fc6b50d961b3c35c801f00f631dc29d94de80f701ecac24055863a015203dc01f18f203749f5850b18c201f403d809f18c501ee636803118d61b3436586cf0da206941cc831d025e283c03d83df01ca31ba03ec1a30056049462f8e390ef21cfc90a869d006231ac015868b00fa1804340862518ce098cab5926504ea31946348231237101f663d86cd0d962bea00fc01f0d961b3c08c810b18ee01f462f401f98f2037436586d118da047463b801f0a16154c62f804d020e318c2d78aaa803f0374636801318f2007c3998c5e803f047463b8c6d002603042a981350a1a007c20a8c70823b31b4018810d02260c7436886cb0d9a01ec367880300622f8462f870b0e1a04741ef8ae718de559c0c840fd863a03ca07accf919f610ac63740eb802631b206ec02b0d0a00c401580eb1f9101f6ace8552809b00c40858107063900ae01886cd0d960814015940d01b900ae365820500561b34026807d01ea50343298d1081eb1b34365865315ed01f636686cb040a00ac03e40dd8ca633aa062c08d06650136365820500561b34026807d98ea1a4407a404d8d9601f4102802b0d9a013466b86910ca6336a026c0c50d96081407e860100561b34ab5879f0ea6503406e86531a22013421b958d1a0103f60158c65199610ac3488cc90c263342071c6cd0d961b4424f40c5805600c436686cb0c9618b46758d110d26081203ec0310d9a1c3436587090da20314325862d245601f46688257093d01f601886cd0e1a1c2436881c900f9037601586cd0d96194ca2840c58c4a0314015861528a1036e12f849e818b031401880db00561a3467240db8056036c06286910c4a10c468140db805631d4348802e818b1b2c102402b81ba00aa035c03100d6321c641823319090136668803119d61b3438686cb0e121b4412f8c9528fa545406d8467262900ae02686cd0d9600ac3298c7b19a2345402380e28057013436686cb013e03f43298cd1005604c401b80c5258a18040188ceb0e8e48e4ab5862519b503160188ceb0836420c20b8fa70a4a345c0108d0d018a082c25283bb19b504c60188ceb0d9a1b3c1fa848908ce098464a41098c4a4a7c86d40fd8d9a1b2c07ac65318f5038e01886cd0d9e10ec2178cf919c60fd4244846704c23232043c6cf015e149a023c70b0e1a1c2408092bf2abe142c023855314250136043804c80fb3d4c0fa404d90be03f403e885f00621b3435a870d0e121b4406e8c7b19d6013408080ff03ea1be41188417082a180428f85251a2e32bc0d1862519b6038c2528d0d012a096c18d866728060d2c38f40e384c61b441e183ab05920e2c30740dd8d9a1b2c1784087809200c4366870d0d9e1c2436881f50df235dc1fe8489063501f636686cb00fa021c3298cf6810f00c41488cde80fb1b3436881f50d9603cc32982f480ab1b3436586cf0da201ec40183e3139500c6018807d0d9a1b2c178827f16262712018c0310d460372018c0e30062) (q (ReplayFast.packedGroup 6 0x4b45a840c78d06016c370805d0d0a00d408d822b1bda08bc26f84dd09a2135c33b854f0032072c063940b0ade552c3c1851b257203b412494e307fa068405b81af012e16ec485846f025a06220d7c0611d3d068628d823100ba1a1404f869d013614d46e582931d09031e341805b045608bc0e580c70711041e6e5890f121a246448a8b73122d031e9b281bd186e025443c40c583be4a143e5886124fd02b606380ac80b70664341803503821a1416a80cf0b86016c0168afb03ee07b4952821080b71a1416a85c300b600d404581d903a6277c03382150e5606fc0838dcf018a068438e82a70ef506867c0871e820f16541b2810681e716a4001405b839a1a1407980350d0606bc019862b005a033c0ec81b500b6546c00188db034103ce01a80f30332127a079c1f70d0a0b5407987cb10a22bec80e40f383ee03cc34180ce81e700d40fc821103a6277c942830b01e60a9c848836f00ce3af410a85e484231a1416a85bf006a178c42587db03a6277c94280f3054e07ec1b78ebd00cd07e601a81c083d340147208235201d078e1408d3c811b00d404640c78db6077c14481b5098e18c4803407f818e078a024c35d00a20094a1286f90aca0f3c011807f0092124a046c1e909920f7c5d18e8d011a51ea0ccc1fb1a79011612381f9008a0662103c737089a21fa09ac4d50269081600c801b0fd6012425a4203819e01440fb90691bbd07f633b8b04834f4c3c16a40d1800a0d8c06886770076069a0fdc27d01a219dc65a86e70d06034433b83830d0a193c255923518150236046956283ef023453041d5811a075202dc08d00b502fe04680be83e702344cf41ef811a12ba0f6c08d1089079e0468b0e83cb02345a241e3811a2da20edc08d15a507660468a5a83a7023450541cd811a28b20e4c08d14ed071e0468938838302344ee41bf811a287a0dac08d1475019603283dd06ad017e3768387292e1a1414b803506ba4adc028808710e2017c09a81568077023c04c803b256906ce3578002835b19f404781ad11ea023c04c8184835b24d4047809906d106ae08e8002835301dc5ba41a58aba504401a867700e205a4023827f02ea0d041598b328347310402e8c4a83431a14016808b0112067e07c814f829e105a0cdd01f1a7d066612d834b030d065630a813083270c1c32a8d6e832306440c981950466409c217902c832b427c21783368327064421d8425066e08cc81a4191832606441198d990842364a0c9cd73046636420c6c575031a064c6b982391a4d064e0c882391a5a108469441919aea10846bd418d831a10ec2128e8b20690636158842f204e08e473e418b87b2062c81584212065062e2138433204d0626486890f12fe242a008c011031241cc21090788313109c219906e830b1c3c78040ada3fe2eba000c0010159060e00081aa829300040a4417f800206ca0b3c0011f11058e0008e5482bb000418c415b800241aa0a9c0011e31053e0008774829700043fc414580020cfa0a1c00123a104e600082c0826b00040c2413380024fca098c00113f5047600087fe82370004a14410980020c9a083c0010305040e00093348203000456b40ff80024d4207ec0011c9d03ee0008a2081eb000423a40eb80022f1a073c0011bfd039600085a681c7000478a40dd80024b7206dc0011fdd02e6000811a815f000497a40878002254203ec001074d01ee000932080d7000416540698002094a02ac001232d013600086c8808f000438a40378032006c2ec403180024602015c0010e5d000e0018a99005601745dc823d0055000e54c802b00ba000c11e8bb28057000c0158bb10e462eea015c72b0e4a30ea001c00314a2067c015805d149d00ae11e8a48800f00043768683070e525c34282970cea00941db84c105ca44ec0398ddb07ce16ac000829717fe2c7413881d90045000600380310e1a1c240158001011e097a015d57b000d0006003808f000e00ac0908115025a00dc046870b0e1a1b2c3678191008e00040718cb3190633340b388690aa500060188c97193208e40004047800e1b3435a86cb0d9e1b4435c8abd155220fc1ef8c9f193a151c01e923d0a7a2ab201bc02b024e001a015c6cb006e001c01586d1006204a407e40378056001c01886cd0e1a1b2c36787090da2023cabd81e504be2f8c034402b800e1c2c36686cf0e1200dc67b809b19e2011c677875f0c2600ac1b98ced1f4e33cc28f8491025233d400485b1196d011e6788047083e33b2023c0070e161b343678709007a0fd41fd83c1077900de36580070e161b3438686cf0e1200dc677842d084610a46798ced19e2048c2b08129022e0fd42d1850b196e32942338103261636847f84037800e00dc6768435013633c201bc0070d9a1b3cab0402b8ebe10cc676401f8c060992003c0070d9e1b2c0578be2800f00ac00f8c77008e31c40038c6f01f6107c63d869d18e9001e00f8c77000e1b343678269006e31842908105023203aa01bc01f006e1b343658afb0c9e31ea01bc6cd0d9e007c36880372aea00c4366870d0d961c2436880db18c900de30086cd0d9e0fd40188c6b00561b44244804309023f2463a83fb18e6185424e86f918ce31941f081950122318a00fc0310d9a1b3c01b801f008e339c67e83f52b1a0efc2338c91134609846664047809a001a00fc007006e) (ReplayFast.packedGroup 6 0x125c04c82970d0a0c249548039a5ae2d42008c6ed070e002c341949901e2052c5618099052e1a1410585d10612046417e400b8d0a002c00880390dda02241c382970d0652645d380f1001e15f4099403b808e0d542bb800e807316d40054011802219dc1ae800b0d0a1a0c02f86a122de4fdc12b401180161a14903851a800f1a1416a81f70c62009400185c3006a1784a3d8a79011a21543f980070f9e28445c681e480171a1401a84c1007e1a0c008823100a2021c350809f012a026c6c6818504260774022800b05aa033c0fb86311bbd002e0ee86850dc21c04381940b2106002c01c80430ae6003a005c6e10e021a14a0590830e060c2c2a183310d1603ec6ae954502ee204c290804b015600eca0d800a8097065c13b4045810e19dc04a818503ba3634109835d0636026c04f803500a21a1438c8387033241c41a387010e060f240218045007300e408f82831bbd010e02183f5024a372a021c4fb09f2372a01fc1bd0d424d52008c09b0982025404f8011007e03c422b403f80ba1b843818701006a03c4342804b0006016c0fa8043151214d41fa803f1ae5016e20d84171f4e0f2c0bf404b8dc200d42b181f50086003c092876e801f055c8ba80bb001d010e01a876a802303c426084a90d0a0b54067803303ee29e4a61837f10fd002e79a84311e5d000602d800b0002004201fc03f08621094817403fa04e10f481c403b80da36742118d9e8003016c01d86e100ba1a1401a8bdd0aba48cc0a780010a7a04540888e9f01ba0fec0218c44800300fc02d805d006a1b84342855d0002114c0a78bdd0c5648cc01d800b000613643c186830096049c0478187091e1e6402ac90d123224545d189128097016c37086850aba000402e803508a6053c0d286830456136426281f517ba1a7c315803b00960fec021805503ea3914690842f0ed607a201fc05b0dc21a142ae800100ba00d4229814f034a2f7434f862b246600ec090810b1bf214f4341815b006a07d4115803f01b202e4025c4c50a5215d40c88054807f07d401f8eb72aee105c29e818d098a015201dc05b0dc2017434280350076156442084cf08ee1a0c0258f3b0216053c29e404b806a0c7c0a992d7006e09e201dc05b00160046aa283890003016c9b2855f00b61b84008803b0d3a4d9437f86750016017401a868300021a7c27394e3092201cc06e83fa807738b402d401180b64d941408011007604b4025403b80b61b84304800b00b61b840ac801101a2017401a81bd26ca1a140a7869d004707d404783f5024616ec9fd8535039e40aa008c28100b601741fa81bd0d0a1b841079365001600d4008859701fa1a0c30486ff0aba1a7420d807d0762041438e94ef239e0512008c28100b60cb4025400fa39e0132005c05b0dc2002c380936527fe1c14342868300760204057841b001e031c02e80b30d3a008c0318b330d3e0042031d3251165004601a81f5011e016408a815301ae062c008806316160b641b885670b3e2a12011c05b0dc2002c380869d001e017401a81f527fe1a14341803b010202bc20d80c709be137426893431666016401140b380b6002c9b2838880fb07d4156404b86ca1032005c05b0abe1a1402d86e10d0600ec04080af0836003c063805d006a0fd410781f501661c0c03e8125025a0cb4095811901420254025838911de14d440980b501ce057c0748d21001602dc218806303d103a67428173137902de690859f001610c416c906e816b061c6e58901122a207c48b40b3801e016c02e80350d0a1b84341803b010202bc0fa820f07ea106c063869d0d3e1bfc059819d00c2018c153845b0e3a53bc84585888167083c370808f00b223bc059871d016e013c23789b28167114c2738580815f00d40cf40818dc200d40b3845e80fb016c37087030e02017401d83f50d0a2f7403bc41b01d900ee260803a80ab26d44e089bb16aa26f201dc58d0cea003c063868300b61b8402e8685006a00ec10781f500aa047403b809100e60e4c477871d01ce160a03bc6750076016c370858d00aa1a949b286ff0d0a04746f98cbb001e017401a81f5041e031c3418a8b0f0a01dc07385830e3a090a03bd4ef11de01645b54055806a058c007836d00b6017433a86e10b1a1a0c2298af100ee0374a71954b036e4c945a58d3080771a7c02d858d0cea1b8404e8163001e1a1401a87010e06053c096807d16a20db4049812529c634c4229400f801e016c2c68e89006a1b8433b80c70d06017413f845300f2538c54582552a96509402a9470801f016c3708685006a053c007803b018e1a0c02d86e100ba1a1401a83f50142027c04d8095016a549c12a8df30d3a3a7c3818125284a0554083400f8076016c3708685006a053c007403b8d06016c370805d0d0a00d446884d10b16039c99480811fe5003e02d805d07ea19dc06386830dc200d40c486f9284a068422f80f901d200ec00780af01660dac3c184ca81d32d440da869f016a0552059c05b00ba00d4a1286f907ea1a1410786770dc2025c01d80d1015e0dac1c480b329de41a405b85bb1216159c237812d01ae004416c810f01d106d65a881af0d3e0a9ca938e2a8343016c33b80c70126023c128820122e206bc43c81a08313016c02e83f5018e2b540c4808f040201840d0c389054d062602d86e104aa1a7c380870301db))) (q (ReplayFast.packedGroup 6 0xd404380190b2e05b4342820f06ba002c0d88677013a45c4110801f03320dec1a3834b013e025c37c94252b2a3db41e4810924622ccc0828c1903022de42b786ff05de098c11f845b014e0e6c042401f8cee0044000835d010e00642cb809d22e2084c00581b10d0a00d479982a70d3a02441a0825f03ba1be4aca8203083a06ba00ec3830dcd0066005869f001619dc008800106ba54a403881990d0a106c04381b1006a0d04aa2837925ae00641a38f52803313d403485d91ff100460cc805f0026002c0d886850022106c30c8325231a150c00e83f50032000c0ac869d02621184030808f022e0354237830512ca25ac4b3896912c60a142cd93788033002c0088619036200741fa8325231a1a1420d8013003202540478060803309fc005805f002218640d8801d07ea006401a83250d0a106c00982c9003e027c04d87bd03e200849039235284a3db40298c5702aa0714750802922d100860f887bd04aa063ca1381ff00a5007e13f800b0c3206c41fa8325231a017c00986770d0a00d40308117179a1c7474a845f00421be43f5401d8032017c30c800b036219dc34e801d04fe32ec03c8205096a42bc05c401d80161a74a70807905c9006602f8011064a463430c86850016106c00981b10cee00d438980190d3a058c0ae801d035a018200ec713091a55d412e4019806a002c0d8871300be004c33b83f504fe0d04030809500810046005805f036219dc037816929c20a3c0ba859703064cac0a4400b8016000437689270d06002c0008013019e00740fb801f0022006403f80c514f100660058001003243ea008c00b000200d4008947b002b0e145134011806a007c005868303ce076c000822b003a004400180130d0a05640e38141002a3e1200fc00b0002186c69e401d8016007200cc00b00021bb449381e2802b07dc0f580f7028207ba008c00b00021bb40098685006a00542c58683003a006413686a1050209fc072836d00220c9437680351f16134424f8db51d52106c57d8380803b022400040198016000400a81d7003a01bc00c8f32803b002c00080150d061bb4342813503ae162c268801d0cee186c46886a51bd612a404f809b0836112c22f83c102ee186405f81a703e5007600f800b00021bb401a80151f161344341811b0d0a007200fc00b00021bb400a84d10d0a04cc0eb80190d06162c352801f08fe066c2c38501021a2c640a882fe803f002c00086ed006a1a0c009813b003e0c9409d81ee803f1c0c0f74019801600043768035002a1a0c2c580130e3a501c68c845f115a040c0bc817105c2011c34c8018803b0254493801e802b0054339866b003a033c33b871103ee00d4005800100263cac03f8a79018a51ea00ec00b1596000200ac00b0002022400a8033003a002c00086ed0d0605a426b86a102360322019c0150016000437686830d0a00d4115801d1e661a84260809503ea007c381814905c204e200fc0df00cd007600a800b00021bb434284c10136106c1fa8e9f124e158200ac0150b521a940058001208e1a0c01a8281011209b4342801d05aa033c0fb81d9093e007c0ed823b0391007e395807f015a29e200ec0350016000400986ed0d061a94136904701120c94008401983ea1c0c0ec849f1bd10056352800b00021bb48238089006a1a0c136801300220c940058001262634f2008c70301ee033c24f81c10f4a019a005c00b209a002c00886bf0116007c0198019002a048c283870f00390066008808b0d0600d400c40338022022c375800b0d061a1401a841b16a2005400cc7170569005600886e1003e1bac00a83d30d0a0b54045802d03ee18c434180cf006a1b040788003006601eca3d8a79000e0062019c7110cea4b5ca758216803f0044375800b0d0a0e3c00f801101161afc38785030e22004404586c10d0603c401a87170e320ad41a880b102ad007e005801d81321a9200cc1df040d00463428011001600cc00c8675003a34f401a87010e0600fc3078076803b1c3c0de80f48033002c352809900161a0c078801100321a9400f801d013a024c01a816b00660a7c1428b5107a600ec012800302ae0b946fd91d92aee1c7401c860f05c6082448a890f27f602f42cd85df13a500ee01f8d3c803f002c14086a4803b00d401981f502d6027400e849f08da07547d7401d8d0a00d4381860f08350066008800b0d061a1401a801904520bdc019801d0d4a026404e801f020201ac30785d9009a038c9988136803f002c341801904520bdc00e86a50132024c01a803303ea05ac0088685041a03c45a88069079e1764026803b0e26538c01f849f08da406c811801f00a500fe54483f4803b1a6c388801900161a0c34280f100662edc0078229069e19d438782f7006a1c74021813f1a56040402c80f1007e4bf45a8401980420064008800b0d0a00d4019801d27ba00e4236860f0e02157c1fd80768087002c341801101e219d434d8083007e00e4054846c807f028c69e870102561c0a00ec71d0d0603c401f8711003900fe0108019069e036ca6d401d80161a9401a803300221a0c01083cf0e260d64049809929c6007430780398e0634f200ec685020200e2008c00b0d0603c434286ed01120e1c14b949902961c443898ac30022007401f9401174e04cc2be8270807f002c37683870d0652640498021079e) (q (ReplayFast.packedGroup 6 0x4d942a18005116a28fc26384eb10421f6c2078213002627ac543813b0dbe4ee42de82891bee077400486e125a205bc09e866d083629547c781bd07f2086a004c00906c62cc2004c9bb000e4ddc00191ef1402002452992d114ae00448f78a010032000c51882150512295448985c301860e543bd836f054d002600c862b0022034c4dd821503be377a001c1b900020024261800700360d941d98009012602640008017002622d4017800d002a46a400393650dfa22d40028011019a0434007920503ea03ac2f880030355003e00380132412057c118824f0482504c0bd800f200238947288e131f76396200bc00706ca0ecc0048093013200040af9365071600bc0068daf1fa239c401393cd1e7a005c086801d129d005e1b283b30126026400b401d8196061c3f6909480370d941d9827b06ca0ecc04c800700120d941d9800102be00449b2838b0126028400e83f523de00bc29a800d00360434065401d86ca0ecc049801d002f002400f8011002e0fdc8f78007000a1b8406e401f86ca3aca00ec00725a20d941d980a1003a004c4a788b508350076003816f25a20d941d98093000e0d941d980010012028445a841b01e20204017872714aa289451f84b908162b9200dcdc51fbe3d24303902a802f001c00b8365116a036409780a50fda0412004c36505ce0d940188001075a11c400480c1239604ec015836f0032001401789df0036015c157401b8f8a1f6c8d586488033000400284be802b4ddc00340118e9e001a007cd971b12352c7dd8d58801b12f43c7400b81e606ca004c36503764722003c0010bf5000e2b184e08003001c0018009036e0002004c00700ea0032000c007000600046f3801100ba00342c786830dc21a140a680090036036401b8417030e0694270954506920132004c007000600041af803500220174006827f03f9000e00880090afe1cac00140098022017400180070d0a1a2c005803109c60fd4009872b0012003c0d183250cb2106c11b8c20801f295432c8391147d002e009800b00220174001862b006a003c39589d314021e9c28e8a5280230744001c003037e001c0fd87af002a0002001c0070022000c8be83230001000e0088677000e0dac07f800311a200c4005862b141e0064341801d170e38c45e0401d89922d5450d401980ba285a008c00d1e6e017450b800d001e3cdc02e86830022002c01a8b0b0c564074425885700322b3415e8a6e8033002c006800f006a004c02e862b1e6e2c2c0088683203a21543e780e110a620a40038a1b250a0aac39b8a830d62112c3f98a7f16c2283c0d4880080231a1450c400f8f5e001a006c0070f5e0002003c007006a003c9354007801a00640008007004a0074008801f00ba285c4d88909142a0194506401f803a06fa007c033001a00640008007004a0044005805d001e24144d689ed13d601944f1400f8c562cbc2df838d1cc9003600c8001000e009400e8011001618ac342803505aa017451489bf13de297450c89d707ba0c342434007803a1a14297800b00661a1400c86e1000e0dbc00e862b0d061a7438e800d08021d7c20d83c9050a1574382949f061603bc088811503c20a9414a85c30dba0b7c3a28604801b1a1401986e100ba006400080070d06003c01a871d027e002c34f869d002207d4001801d0c56003437f801f0abe48cc1349577020a00840478097007a02e41a380290f1a0154291876e804304bc02a809102c21e34291872b1422285c36d86ee803f07d43b5819d0abe023c09484930045003601986e1003200d4382868500ba00040038683001e1c7409f800b0d3a00440fa801f011e025c0908115032614e448793fb08163a647208f73206640dc0069030803f00cc01a800b0d3a004402e81f5003a1dda003c003002200d400e80190002002c315801f0d061c7ca05813f245a022c067869d0d2e00b40fb800707a63d8c24f8206800f004401681f7003a0064000800b0c5638dc003887e803f004400c8001004200e434185ab23b200cc389800b0d2e1a7400f8003002218ac34280350dfe18340fa803b007e062c8d884171bb6006c75b8055010614d41ad8e3f02ca3dc201fd18b07ea0b6c1de87628077007c00880350f4e007429140398b5648cc019c01d1a79008600e86850d061c5c007805d1a79007e00e801900ba11b200ec0191e22000200cc00b0d0a022434e869f00320e1432793650726044c00e4019801600640a1801101121a1401a836d0c9e526414b838700161a0c04486ed0d0a007c37f85d1174e21c4099401980161a7c34e80110dda1a0c38980210d0a022432786ff10c608ac00c841b002600d430c803302c60fd40308117003a1c74014857701cd00ce00586850022022432786190d3e1a7437686830e26008437f8863045600d40fa80190836004c2cb819502b205f42d58029035e20f4246957702c24fea014c1f5011e04a406a804f12524fec6f440218d0a0224005801f8dda4d84327401d80161a1437f8bcc80331a140448ec10015004634180110dc20662008c03500160044000835d003219dc34e80492415006600f80110002007404380190b2e0d7400581b10cee1a1401a819904fe0d0402d83f500522ccc2ae802080531a740054021801606c43428035035e261c60c878d0732070c50b8a11100e283200fc0110002) (ReplayFast.packedGroup 2 0x401787270e522854003832d000200bc3938007001200448f78a010032000c51886e126ca150c48980c3000a18440a392370f9a20a427584c7147e002c1ed8a24800b001c004937700024b4c0038019054e0dbc00891ef140228c400189130186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40376 : (runProg 6 (evenMask 217) (s40376,get4 s40376 0) p40376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h36 h64 h72 h76 h84 h100 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u12 := (R u76 Z546 76)
  have u55 := (R u119 Z2825 119)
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
  have good : Claims4 f s40376 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7495,(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5108 u20 20) u84 84) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨Z2613,Z6897,Z2613,Z2613⟩⟩,⟨⟨Z293,Z3858,Z7619,Z293⟩,⟨(R u72 Z1228 72),Z5220,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨(R u119 Z2852 119),Z7011,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4904 u20 20) u84 84),Z7752,(R u76 Z529 76)⟩,⟨Z1389,(R Z5399 u112 112),Z1389,Z1389⟩,⟨Z2183,Z6622,Z2183,Z2183⟩,⟨(R Z3118 u128 128),Z7178,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z689,Z5021,Z689,Z689⟩,⟨Z1580,Z5598,Z1580,Z1580⟩,⟨(R Z2342 u125 125),Z6808,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z7328,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,Z7528,(R u65 Z33 65)⟩,⟨Z1054,(R (R Z5138 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u36 Z1820 36),(R Z5796 u112 112),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u119 Z2656 119),Z6925,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4139 u20 20) u84 84),Z7661,(R u72 (R u71 Z370 71) 72)⟩,⟨Z1282,(R Z5270 u112 112),Z1282,Z1282⟩,⟨(R u7 Z1986 7),Z6162,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2914 119),Z7058,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u76 Z586 76),Z4923,Z7778,(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),(R Z5436 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2222,Z6719,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7221,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z5047,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z5615,Z1637,Z1637⟩,⟨Z2423,Z6833,Z2423,Z2423⟩,⟨Z3501,Z7377,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7559,(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5161 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u36 Z1836 36),(R Z5838 u112 112),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2693,Z6952,Z2693,Z2693⟩⟩,⟨⟨Z440,Z4291,Z7693,Z440⟩,⟨Z1337,Z5314,Z1337,Z1337⟩,⟨(R u72 Z2072 72),Z6354,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u121 Z2957 121),Z7078,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4957,Z7810,Z609⟩,⟨Z1478,Z5475,Z1478,Z1478⟩,⟨Z2241,Z6749,Z2241,Z2241⟩,⟨Z3328,Z7258,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5069 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5634 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,Z7428,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,Z7592,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5962,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u119 Z2748 119),Z6985,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u76 Z481 76),Z4559,Z7723,(R u76 Z481 76)⟩,⟨Z1368,Z5347,Z1368,Z1368⟩,⟨Z2131,Z6502,Z2131,Z2131⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7132,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z653,Z4989,Z7844,Z653⟩,⟨(R u126 Z1539 126),Z5512,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6785,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3385,Z7297,Z3385,Z3385⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5089 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1728 36),(R Z5718 u112 112),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6876,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3594,Z7464,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7508,(R u1 Z12 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5112 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u36 Z1771 36),(R Z5771 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2639 u55 55),Z6905,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u7 Z315 7),Z3863,Z7633,(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z5236,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨(R u119 (R (R Z2874 u87 87) u103 103) 119),Z7017,(R u119 (R (R Z2874 u87 87) u103 103) 119),(R u119 (R (R Z2874 u87 87) u103 103) 119)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4908 u20 20) u84 84),Z7759,(R u76 Z574 76)⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨Z2188,Z6646,Z2188,Z2188⟩,⟨(R u126 Z3204 126),Z7191,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z700,Z5027,Z700,Z700⟩,⟨(R (R Z1600 u79 79) u87 87),Z5602,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R Z2347 u125 125),Z6813,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,Z7347,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7540,(R u1 Z37 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5143 u20 20) u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u36 Z1824 36),(R Z5800 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2663,Z6932,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4167 u20 20) u84 84),Z7668,(R u1 Z392 1)⟩,⟨Z1302,Z5275,Z1302,Z1302⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4930 u112 112),Z7784,(R u76 Z590 76)⟩,⟨Z1433,Z5440,Z1433,Z1433⟩,⟨Z2226,Z6724,Z2226,Z2226⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7233,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z762,Z5054,Z762,Z762⟩,⟨Z1649,Z5620,Z1649,Z1649⟩,⟨(R u127 Z2439 127),Z6840,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3519,Z7385,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7572,(R u65 Z71 65)⟩,⟨Z1110,(R (R Z5166 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u36 Z1844 36),(R Z5843 u112 112),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2713 u100 100),Z6957,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z464 u12 12),Z4387,Z7701,(R Z464 u12 12)⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7089,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z624,Z4962,Z7819,Z624⟩,⟨Z1485,Z5486,Z1485,Z1485⟩,⟨Z2245,Z6758,Z2245,Z2245⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5075 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5639,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z6860,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,Z7441,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3809,Z7598,(R Z269 u8 8)⟩,⟨(R u7 Z1143 7),(R (R Z5187 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5982,Z1925,Z1925⟩,⟨(R Z2770 u125 125),Z6990,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z485,Z4615,Z7736,Z485⟩,⟨Z1373,(R Z5366 u112 112),Z1373,Z1373⟩,⟨(R (R Z2157 u46 46) u58 58),Z6522,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7145,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5006,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5519,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6789,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7301,Z3412,Z3412⟩⟩,⟨⟨Z899,(R (R Z5094 u20 20) u84 84),Z899,Z899⟩,⟨Z1744,(R Z5733 u112 112),Z1744,Z1744⟩,⟨Z2589,Z6885,Z2589,Z2589⟩,⟨Z3608,Z7470,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,Z7516,(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5118 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1791,Z5776,Z1791,Z1791⟩,⟨(R u119 Z2644 119),Z6911,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z3875,Z7644,(R u72 (R u71 Z362 71) 72)⟩,⟨(R u121 Z1268 121),Z5241,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1971,Z6086,Z1971,Z1971⟩,⟨Z2897,Z7024,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4913 u20 20) u84 84),Z7766,(R u76 Z578 76)⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨(R u126 Z3208 126),Z7202,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z704,(R Z5037 u112 112),Z704,Z704⟩,⟨(R u64 Z1613 64),Z5606,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u126 Z2391 126),Z6821,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,Z7357,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7546,(R u1 Z41 1)⟩,⟨Z1076,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1076,Z1076⟩,⟨(R u36 Z1828 36),Z5812,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2669 36),Z6938,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u65 Z421 65),Z4211,Z7675,(R u65 Z421 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5290,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u36 Z2035 36),Z6238,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4939,Z7798,(R u76 Z594 76)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨Z2233,Z6733,Z2233,Z2233⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨(R Z782 u8 8),(R (R Z5060 u20 20) u84 84),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1657 u128 128),(R Z5625 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2463,Z6844,Z2463,Z2463⟩,⟨Z3527,Z7407,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,Z7581,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5170 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1894,(R Z5848 u112 112),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u100 100),Z6966,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4441 u112 112),Z7708,(R u76 Z470 76)⟩,⟨Z1349,Z5335,Z1349,Z1349⟩,⟨(R u121 Z2115 121),Z6394,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7097,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z635,Z4980,Z7825,Z635⟩,⟨(R Z1496 u125 125),(R Z5491 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u36 Z2253 36),Z6765,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5080 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5644,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z6865,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7448,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3830,Z7606,(R u72 Z285 72)⟩,⟨Z1197,(R Z5201 u112 112),Z1197,Z1197⟩,⟨(R (R Z1945 u46 46) u54 54),Z6002,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6996,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z509,(R Z4659 u112 112),Z7742,Z509⟩,⟨Z1378,Z5378,Z1378,Z1378⟩,⟨Z2164,Z6550,Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z7153,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,Z5012,Z679,Z679⟩,⟨Z1554,Z5551,Z1554,Z1554⟩,⟨Z2323,Z6796,Z2323,Z2323⟩,⟨Z3422,Z7312,Z3422,Z3422⟩⟩,⟨⟨Z910,(R (R Z5098 u20 20) u84 84),Z910,Z910⟩,⟨Z1757,Z5740,Z1757,Z1757⟩,⟨Z2599,Z6889,Z2599,Z2599⟩,⟨Z3613,Z7476,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,Z7523,(R u65 Z22 65)⟩,⟨Z1044,(R (R Z5122 u20 20) u84 84),Z1044,Z1044⟩,⟨(R (R Z1815 u67 67) u100 100),Z5784,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2649,Z6919,Z2649,Z2649⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z4115,Z7648,(R u72 (R u71 Z366 71) 72)⟩,⟨(R u121 Z1276 121),Z5245,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u119 Z2907 119),Z7039,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4917 u20 20) u84 84),Z7772,(R u76 Z582 76)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5432,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2213,Z6713,Z2213,Z2213⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7206,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z5042,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1623,Z5611,Z1623,Z1623⟩,⟨Z2401,Z6825,Z2401,Z2401⟩,⟨Z3489,Z7364,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7550,(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5154 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u36 Z1832 36),(R Z5820 u112 112),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z428 65),Z4247,Z7689,(R u65 Z428 65)⟩,⟨Z1322,(R Z5296 u112 112),Z1322,Z1322⟩,⟨(R u36 Z2042 36),Z6318,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2952 121),Z7074,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4950,Z7803,(R u76 Z598 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5468,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2237,Z6741,Z2237,Z2237⟩,⟨Z3323,Z7250,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5065 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),Z5629,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2473 64),Z6850,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3534,Z7416,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3786,Z7588,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1125,(R (R (R Z5175 u20 20) u84 84) u112 112),Z1125,Z1125⟩,⟨Z1905,Z5860,Z1905,Z1905⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6977,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),Z4539,Z7715,(R u76 Z477 76)⟩,⟨Z1358,Z5343,Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z6434,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z7122,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4985,Z7834,(R (R Z649 u69 69) u79 79)⟩,⟨(R u126 Z1530 126),Z5501,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2271,Z6774,Z2271,Z2271⟩,⟨Z3378,Z7285,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5084 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,Z5650,Z1720,Z1720⟩,⟨Z2556,Z6870,Z2556,Z2556⟩,⟨Z3585,Z7456,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3839,Z7613,(R u72 Z289 72)⟩,⟨(R (R Z1207 u8 8) u20 20),Z5212,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z1951,Z6018,Z1951,Z1951⟩,⟨(R u126 Z2815 126),Z7003,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4687,Z7748,(R Z518 u12 12)⟩,⟨Z1385,(R Z5390 u112 112),Z1385,Z1385⟩,⟨Z2173,Z6602,Z2173,Z2173⟩,⟨(R u64 Z3090 64),Z7160,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z684,Z5016,Z684,Z684⟩,⟨(R Z1576 u63 63),(R Z5569 u112 112),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2330,Z6801,Z2330,Z2330⟩,⟨Z3428,Z7316,Z3428,Z3428⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5104 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1761 u100 100),(R Z5754 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2608,Z6893,Z2608,Z2608⟩,⟨Z3644,Z7484,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,Z7502,(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R Z5109 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1766 36),(R Z5768 u112 112),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2623,Z6898,Z2623,Z2623⟩⟩,⟨⟨(R Z298 u69 69),Z3859,Z7621,(R Z298 u69 69)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5222,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7012,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z535,(R (R Z4905 u20 20) u84 84),Z7754,Z535⟩,⟨Z1390,(R Z5400 u112 112),Z1390,Z1390⟩,⟨Z2185,Z6634,Z2185,Z2185⟩,⟨(R Z3119 u128 128),Z7179,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z695,(R Z5022 u112 112),Z695,Z695⟩,⟨(R u127 Z1583 127),Z5599,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2344 u125 125),Z6810,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,Z7337,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3708,Z7529,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1056,(R (R Z5140 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u36 Z1821 36),(R Z5797 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u119 Z2657 119),Z6926,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4147 u20 20) u84 84),Z7662,(R u72 Z386 72)⟩,⟨Z1288,Z5271,Z1288,Z1288⟩,⟨(R u7 Z1990 7),Z6178,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2923,Z7059,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z587 76),Z4924,Z7780,(R u76 Z587 76)⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨Z2223,Z6720,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7227,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z5049,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5617,Z1638,Z1638⟩,⟨(R Z2424 u63 63),Z6834,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3503,Z7378,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,Z7562,(R u65 Z68 65)⟩,⟨Z1104,(R (R Z5162 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u36 Z1837 36),(R Z5839 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2694,Z6953,Z2694,Z2694⟩⟩,⟨⟨Z459,Z4305,Z7695,Z459⟩,⟨Z1338,Z5316,Z1338,Z1338⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z6358,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨(R u121 Z2961 121),Z7085,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,(R Z4959 u112 112),Z7813,Z615⟩,⟨Z1479,Z5476,Z1479,Z1479⟩,⟨Z2242,Z6752,Z2242,Z2242⟩,⟨Z3333,Z7259,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5070 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5635 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6857,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7437,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z247,Z3805,Z7593,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u69 69),Z5970,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u119 Z2757 119),Z6986,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u76 Z482 76),Z4583,Z7728,(R u76 Z482 76)⟩,⟨Z1369,Z5348,Z1369,Z1369⟩,⟨Z2136,Z6506,Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z7133,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z5002,Z7846,Z654⟩,⟨(R u126 Z1541 126),(R Z5514 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,Z6786,Z2295,Z2295⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5091 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6879,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3595,Z7466,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,Z7510,(R u1 Z13 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5113 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u36 Z1773 36),(R Z5772 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u119 Z2640 119),Z6906,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z316 7),Z3864,Z7637,(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5237,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1965,Z6070,Z1965,Z1965⟩,⟨Z2878,Z7018,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4910 u20 20) u84 84),Z7760,(R u76 Z575 76)⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u126 Z3205 126),Z7193,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z701,(R Z5029 u112 112),Z701,Z701⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z6814,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7350,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z7541,(R u1 Z38 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5145 u20 20) u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u36 Z1825 36),Z5804,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2666,Z6933,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4171 u20 20) u84 84),Z7669,(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5278 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u36 Z2031 36),Z6218,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4932,Z7785,(R u76 Z591 76)⟩,⟨(R u76 Z1436 76),Z5441,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7238,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z774,(R (R Z5057 u20 20) u84 84),Z774,Z774⟩,⟨(R Z1654 u128 128),Z5621,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6841,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3521,Z7386,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3775,Z7578,Z87⟩,⟨Z1113,(R (R Z5167 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1871,(R Z5844 u112 112),Z1871,Z1871⟩,⟨(R Z2714 u84 84),Z6961,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z466 u12 12),Z4391,Z7705,(R Z466 u12 12)⟩,⟨Z1343,Z5325,Z1343,Z1343⟩,⟨(R u57 Z2091 57),Z6382,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7090,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z625,Z4964,Z7820,Z625⟩,⟨Z1487,(R Z5488 u112 112),Z1487,Z1487⟩,⟨(R u36 Z2247 36),Z6759,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3353,Z7268,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5077 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5640,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6861,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z7445,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3823,Z7599,(R Z270 u8 8)⟩,⟨(R u7 Z1146 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R u126 Z2800 126),Z6993,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z486,(R Z4623 u112 112),Z7737,Z486⟩,⟨Z1375,Z5369,Z1375,Z1375⟩,⟨(R (R Z2159 u46 46) u58 58),Z6526,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7146,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5007,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5539,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6791,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩,⟨⟨Z907,(R (R (R Z5095 u20 20) u84 84) u112 112),Z907,Z907⟩,⟨Z1746,(R Z5734 u112 112),Z1746,Z1746⟩,⟨Z2590,Z6886,Z2590,Z2590⟩,⟨Z3609,Z7472,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,Z7518,(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5119 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1805,Z5777,Z1805,Z1805⟩,⟨(R u119 Z2645 119),Z6912,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z3881,Z7645,(R u72 (R u71 Z363 71) 72)⟩,⟨(R u121 Z1270 121),Z5242,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1972,Z6090,Z1972,Z1972⟩,⟨(R u64 Z2898 64),Z7025,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4914 u20 20) u84 84) u112 112),Z7769,(R u76 Z579 76)⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨Z2207,Z6690,Z2207,Z2207⟩,⟨(R u126 Z3209 126),Z7203,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5038 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5608,Z1614,Z1614⟩,⟨(R u126 Z2393 126),Z6822,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,Z7358,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7547,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5151 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u36 Z1829 36),Z5814,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2671,Z6939,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z422 65),(R Z4227 u112 112),Z7676,(R u65 Z422 65)⟩,⟨Z1316,(R Z5292 u112 112),Z1316,Z1316⟩,⟨(R u36 Z2036 36),Z6294,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7069,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z595 76),Z4942,Z7799,(R u76 Z595 76)⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨Z2234,Z6734,Z2234,Z2234⟩,⟨Z3320,Z7243,Z3320,Z3320⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R Z5062 u20 20) u84 84),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R Z1658 u128 128),Z5626,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u64 Z2464 64),Z6846,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3530,Z7409,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,Z7582,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1121,Z1121⟩,⟨Z1897,(R Z5850 u112 112),Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u100 100),Z6972,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z472,Z4523,Z7712,Z472⟩,⟨Z1350,Z5338,Z1350,Z1350⟩,⟨(R u121 Z2117 121),Z6410,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨Z644,Z4981,Z7828,Z644⟩,⟨(R Z1497 u125 125),(R Z5492 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2254,Z6769,Z2254,Z2254⟩,⟨Z3373,Z7279,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7450,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u72 Z286 72),Z3833,Z7607,(R u72 Z286 72)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5204,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6006,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6997,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4667 u112 112),Z7743,(R Z514 u12 12)⟩,⟨Z1379,Z5380,Z1379,Z1379⟩,⟨Z2166,Z6554,Z2166,Z2166⟩,⟨(R u121 Z3060 121),Z7154,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨Z1565,(R Z5552 u112 112),Z1565,Z1565⟩,⟨Z2325,Z6798,Z2325,Z2325⟩,⟨Z3424,Z7313,Z3424,Z3424⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5099 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1758,Z5741,Z1758,Z1758⟩,⟨Z2602,Z6890,Z2602,Z2602⟩,⟨Z3620,Z7477,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7524,(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5123 u20 20) u84 84),Z1046,Z1046⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5786,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u119 Z2651 119),Z6922,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4123 u20 20) u84 84),Z7650,(R u72 (R u71 Z367 71) 72)⟩,⟨(R u121 Z1277 121),(R Z5261 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R u119 Z2908 119),Z7047,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4918 u20 20) u84 84),Z7774,(R u76 Z583 76)⟩,⟨Z1421,Z5433,Z1421,Z1421⟩,⟨Z2217,Z6715,Z2217,Z2217⟩,⟨(R u127 Z3256 127),Z7209,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z716 7),Z5043,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1626 64),Z5612,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2402,Z6829,Z2402,Z2402⟩,⟨Z3491,Z7366,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7552,(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5155 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u36 Z1833 36),(R Z5821 u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2678 36),Z6944,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u65 Z430 65),Z4275,Z7690,(R u65 Z430 65)⟩,⟨Z1328,Z5300,Z1328,Z1328⟩,⟨Z2044,Z6330,Z2044,Z2044⟩,⟨(R u121 Z2953 121),Z7075,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,Z4953,Z7804,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5469,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨Z3324,Z7251,Z3324,Z3324⟩⟩,⟨⟨(R u72 Z798 72),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2476 u46 46),Z6851,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,Z7589,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1126,Z1126⟩,⟨Z1914,Z5869,Z1914,Z1914⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6978,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z478 76),Z4543,Z7718,(R u76 Z478 76)⟩,⟨Z1359,Z5344,Z1359,Z1359⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z7129,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4986,Z7835,(R Z650 u69 69)⟩,⟨(R u126 Z1533 126),Z5504,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u76 Z2272 76),Z6775,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3380,Z7288,Z3380,Z3380⟩⟩,⟨⟨Z859,(R (R Z5085 u20 20) u84 84),Z859,Z859⟩,⟨(R u36 Z1723 36),(R Z5710 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2560,Z6871,Z2560,Z2560⟩,⟨Z3589,Z7459,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z290,Z3840,Z7614,Z290⟩,⟨(R u72 Z1222 72),Z5213,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z1952,Z6022,Z1952,Z1952⟩,⟨(R u126 Z2816 126),Z7004,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,Z4711,Z7749,Z519⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨Z2175,Z6610,Z2175,Z2175⟩,⟨(R Z3095 u58 58),Z7168,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z685,Z5017,Z685,Z685⟩,⟨(R Z1577 u63 63),(R Z5570 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,Z6802,Z2332,Z2332⟩,⟨Z3441,Z7318,Z3441,Z3441⟩⟩,⟨⟨Z915,(R (R Z5105 u20 20) u84 84),Z915,Z915⟩,⟨(R Z1762 u100 100),Z5758,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2610,Z6894,Z2610,Z2610⟩,⟨Z3645,Z7486,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,Z7505,(R u1 Z6 1)⟩,⟨Z943,(R (R Z5110 u20 20) u84 84),Z943,Z943⟩,⟨(R u36 Z1768 36),(R Z5769 u112 112),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2634 u55 55),Z6899,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 Z308 7),Z3861,Z7623,(R u7 Z308 7)⟩,⟨Z1235,Z5224,Z1235,Z1235⟩,⟨Z1961,Z6054,Z1961,Z1961⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7014,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4906 u20 20) u84 84),Z7755,(R (R Z545 u67 67) u79 79)⟩,⟨Z1391,(R Z5401 u112 112),Z1391,Z1391⟩,⟨Z2186,Z6638,Z2186,Z2186⟩,⟨(R Z3120 u128 128),Z7182,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z696,Z5025,Z696,Z696⟩,⟨(R u127 Z1586 127),Z5600,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2345 u125 125),Z6811,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,Z7341,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7533,Z35⟩,⟨Z1058,(R (R (R Z5141 u20 20) u84 84) u112 112),Z1058,Z1058⟩,⟨(R u36 Z1822 36),(R Z5798 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u119 Z2658 119),Z6927,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z387,(R (R Z4151 u20 20) u84 84),Z7663,Z387⟩,⟨Z1291,Z5272,Z1291,Z1291⟩,⟨(R u7 Z1992 7),Z6194,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2930 u128 128),Z7060,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4926,Z7782,(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),Z5438,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2224,Z6721,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7230,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z758,Z5051,Z758,Z758⟩,⟨Z1640,(R Z5618 u112 112),Z1640,Z1640⟩,⟨(R Z2426 u63 63),Z6835,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3505,Z7383,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7568,(R u65 Z69 65)⟩,⟨Z1107,(R (R Z5163 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u36 Z1838 36),(R Z5840 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2697,Z6955,Z2697,Z2697⟩⟩,⟨⟨(R Z461 u12 12),Z4307,Z7699,(R Z461 u12 12)⟩,⟨Z1339,Z5319,Z1339,Z1339⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7087,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,Z4960,Z7815,Z620⟩,⟨Z1481,Z5479,Z1481,Z1481⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5071 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5636 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6858,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,Z7438,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z267,Z3806,Z7594,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5184 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5974,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u119 Z2758 119),Z6987,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z483,Z4591,Z7734,Z483⟩,⟨Z1370,Z5349,Z1370,Z1370⟩,⟨Z2138,Z6514,Z2138,Z2138⟩,⟨(R u121 Z3047 121),Z7135,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,Z5003,Z657,Z657⟩,⟨(R u126 Z1542 126),Z5517,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨Z3388,Z7299,Z3388,Z3388⟩⟩,⟨⟨Z895,(R (R Z5092 u20 20) u84 84),Z895,Z895⟩,⟨Z1732,(R Z5725 u112 112),Z1732,Z1732⟩,⟨(R (R Z2585 u54 54) u58 58),Z6881,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3596,Z7468,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,Z7512,(R u1 Z14 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5116 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1777,Z5774,Z1777,Z1777⟩,⟨Z2642,Z6907,Z2642,Z2642⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3866,Z7639,(R (R u7 Z317 7) u8 8)⟩,⟨(R u57 Z1250 57),Z5238,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨(R u64 Z2895 64),Z7022,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4911 u20 20) u84 84),Z7761,(R u76 Z576 76)⟩,⟨Z1395,Z5410,Z1395,Z1395⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z7196,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z702,Z5034,Z702,Z702⟩,⟨Z1611,Z5604,Z1611,Z1611⟩,⟨(R u126 Z2382 126),Z6818,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7355,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7542,(R u1 Z39 1)⟩,⟨(R Z1074 u69 69),(R (R Z5146 u20 20) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z1826 36),Z5805,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2667,Z6936,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4179 u20 20) u84 84),Z7673,(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5283,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2032,Z6222,Z2032,Z2032⟩,⟨(R u57 Z2945 57),Z7064,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4933,Z7787,(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),(R Z5457 u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2230,Z6727,Z2230,Z2230⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5058 u20 20) u84 84),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1655 u128 128),Z5622,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u64 Z2460 64),Z6842,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3522,Z7393,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,Z7579,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5168 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1879,(R Z5845 u112 112),Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u100 100),Z6964,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z467 76),Z4399,Z7706,(R u76 Z467 76)⟩,⟨Z1346,Z5327,Z1346,Z1346⟩,⟨(R u57 Z2095 57),Z6386,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7091,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z631,Z4966,Z7823,Z631⟩,⟨Z1490,(R Z5489 u112 112),Z1490,Z1490⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,⟨Z3355,Z7272,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5078 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6863,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z7446,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z3827,Z7601,(R Z271 u8 8)⟩,⟨Z1182,(R (R Z5190 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6994,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z491,Z4627,Z7739,Z491⟩,⟨Z1376,Z5371,Z1376,Z1376⟩,⟨(R (R Z2161 u46 46) u58 58),Z6538,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7147,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5008,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1547,(R Z5544 u112 112),Z1547,Z1547⟩,⟨(R (R Z2320 u46 46) u61 61),Z6794,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,Z7303,Z3415,Z3415⟩⟩,⟨⟨Z908,(R (R Z5096 u20 20) u84 84),Z908,Z908⟩,⟨Z1755,(R Z5735 u112 112),Z1755,Z1755⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,⟨Z3610,Z7474,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7520,(R u1 Z18 1)⟩,⟨Z1032,(R (R (R Z5120 u20 20) u84 84) u112 112),Z1032,Z1032⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5779,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u119 Z2646 119),Z6915,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z4051 u20 20) u84 84),Z7646,(R u72 (R u71 Z364 71) 72)⟩,⟨(R u121 Z1271 121),Z5243,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R (R Z2901 u54 54) u55 55),Z7029,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4915 u20 20) u84 84),Z7770,(R u76 Z580 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5424 u112 112),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2210,Z6694,Z2210,Z2210⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7204,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5039 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1615 64),Z5609,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2394 126),Z6823,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,Z7359,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7548,(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5152 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u36 Z1830 36),(R Z5817 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2672 36),Z6940,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4239,Z7683,(R u65 Z424 65)⟩,⟨Z1319,(R Z5294 u112 112),Z1319,Z1319⟩,⟨Z2038,Z6306,Z2038,Z2038⟩,⟨(R u121 Z2949 121),Z7072,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4945 u112 112),Z7800,(R u76 Z596 76)⟩,⟨Z1464,(R Z5466 u112 112),Z1464,Z1464⟩,⟨Z2235,Z6738,Z2235,Z2235⟩,⟨Z3321,Z7246,Z3321,Z3321⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5063 u20 20) u84 84),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1659,Z5627,Z1659,Z1659⟩,⟨(R u64 Z2471 64),Z6848,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3531,Z7413,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z7583,Z141⟩,⟨Z1123,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1123,Z1123⟩,⟨Z1902,Z5855,Z1902,Z1902⟩,⟨Z2719,Z6975,Z2719,Z2719⟩⟩,⟨⟨Z473,(R Z4527 u112 112),Z7713,Z473⟩,⟨Z1352,Z5341,Z1352,Z1352⟩,⟨(R u121 Z2119 121),Z6418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7112,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4982,Z7830,(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1498 u125 125),Z5494,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u36 Z2256 36),Z6772,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3375,Z7281,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5082 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1713 36),Z5647,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u121 Z2550 121),Z6867,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3581,Z7451,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3835,Z7608,(R u72 Z287 72)⟩,⟨(R (R Z1205 u8 8) u20 20),Z5205,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6010,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6998,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4679,Z7744,(R Z515 u12 12)⟩,⟨Z1381,(R Z5383 u112 112),Z1381,Z1381⟩,⟨Z2167,Z6558,Z2167,Z2167⟩,⟨Z3071,Z7158,Z3071,Z3071⟩⟩,⟨⟨Z682,(R Z5014 u112 112),Z682,Z682⟩,⟨Z1574,(R Z5566 u112 112),Z1574,Z1574⟩,⟨Z2326,Z6799,Z2326,Z2326⟩,⟨Z3425,Z7314,Z3425,Z3425⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5100 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1759 u100 100),Z5748,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2605,Z6891,Z2605,Z2605⟩,⟨Z3627,Z7479,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,Z7525,(R u65 Z31 65)⟩,⟨Z1047,(R (R Z5124 u20 20) u84 84),Z1047,Z1047⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5789 u112 112),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u119 Z2652 119),Z6923,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4127 u20 20) u84 84),Z7654,(R u72 (R u71 Z368 71) 72)⟩,⟨(R u121 Z1279 121),Z5265,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1981 7),Z6138,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2910 119),Z7054,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4919 u20 20) u84 84),Z7776,(R u76 Z584 76)⟩,⟨(R u76 Z1423 76),Z5434,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2219,Z6716,Z2219,Z2219⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7217,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z5044,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z5613,Z1633,Z1633⟩,⟨Z2403,Z6831,Z2403,Z2403⟩,⟨Z3498,Z7371,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,Z7553,(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5157 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u36 Z1834 36),Z5826,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2680 36),Z6949,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u65 Z431 65),Z4279,Z7691,(R u65 Z431 65)⟩,⟨Z1331,Z5301,Z1331,Z1331⟩,⟨(R u36 Z2047 36),Z6334,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2955 121),Z7076,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,Z4955,Z7808,Z602⟩,⟨Z1475,Z5471,Z1475,Z1475⟩,⟨Z2239,Z6743,Z2239,Z2239⟩,⟨Z3325,Z7252,Z3325,Z3325⟩⟩,⟨⟨(R u76 (R u72 Z801 72) 76),(R (R Z5067 u20 20) u84 84),(R u76 (R u72 Z801 72) 76),(R u76 (R u72 Z801 72) 76)⟩,⟨Z1680,(R Z5632 u112 112),Z1680,Z1680⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,⟨Z3546,Z7419,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,Z7590,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R Z5178 u20 20) u84 84),Z1127,Z1127⟩,⟨(R (R Z1919 u69 69) u103 103),Z5954,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6980,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4547,Z7719,(R u76 Z479 76)⟩,⟨Z1361,(R Z5345 u112 112),Z1361,Z1361⟩,⟨(R u121 Z2126 121),Z6450,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7130,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4987,Z7837,(R (R Z651 u69 69) u79 79)⟩,⟨(R u126 Z1535 126),Z5506,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u76 Z2278 76),Z6780,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3382,Z7293,Z3382,Z3382⟩⟩,⟨⟨Z864,(R (R Z5086 u20 20) u84 84),Z864,Z864⟩,⟨(R u36 Z1724 36),Z5713,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2563,Z6874,Z2563,Z2563⟩,⟨Z3591,Z7461,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z291,Z3841,Z7615,Z291⟩,⟨Z1223,(R Z5215 u112 112),Z1223,Z1223⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨(R u126 Z2818 126),Z7009,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4715,Z7750,(R u76 Z522 76)⟩,⟨Z1387,(R Z5397 u112 112),Z1387,Z1387⟩,⟨Z2177,Z6614,Z2177,Z2177⟩,⟨Z3105,Z7173,Z3105,Z3105⟩⟩,⟨⟨Z686,Z5018,Z686,Z686⟩,⟨(R Z1578 u63 63),Z5574,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2334,Z6804,Z2334,Z2334⟩,⟨Z3443,Z7322,Z3443,Z3443⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5106 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1763,Z5759,Z1763,Z1763⟩,⟨Z2611,Z6895,Z2611,Z2611⟩,⟨Z3647,Z7491,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,Z7506,(R u1 Z7 1)⟩,⟨Z958,(R (R Z5111 u20 20) u84 84),Z958,Z958⟩,⟨(R u36 Z1770 36),(R Z5770 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2638 u55 55),Z6903,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u7 Z314 7),Z3862,Z7628,(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z5232,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7016,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4907 u20 20) u84 84),Z7757,(R u76 Z573 76)⟩,⟨Z1392,Z5404,Z1392,Z1392⟩,⟨Z2187,Z6642,Z2187,Z2187⟩,⟨Z3121,Z7184,Z3121,Z3121⟩⟩,⟨⟨Z699,Z5026,Z699,Z699⟩,⟨(R u127 Z1592 127),(R Z5601 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2346 u125 125),Z6812,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,Z7346,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7539,(R u1 Z36 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5142 u20 20) u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u36 Z1823 36),(R Z5799 u112 112),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2659,Z6928,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4163 u20 20) u84 84) u112 112),Z7667,(R u1 Z389 1)⟩,⟨Z1296,Z5273,Z1296,Z1296⟩,⟨(R u7 Z1995 7),Z6202,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4927,Z7783,(R u76 Z589 76)⟩,⟨(R u76 Z1432 76),Z5439,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2225,Z6723,Z2225,Z2225⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7232,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z761,Z5052,Z761,Z761⟩,⟨Z1643,Z5619,Z1643,Z1643⟩,⟨(R Z2427 u63 63),Z6837,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3517,Z7384,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7571,(R u65 Z70 65)⟩,⟨Z1108,(R (R (R Z5165 u20 20) u84 84) u112 112),Z1108,Z1108⟩,⟨(R u36 Z1839 36),(R Z5841 u112 112),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2703,Z6956,Z2703,Z2703⟩⟩,⟨⟨(R Z462 u12 12),Z4383,Z7700,(R Z462 u12 12)⟩,⟨Z1340,(R Z5320 u112 112),Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7088,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,Z4961,Z7818,Z621⟩,⟨Z1484,(R Z5481 u112 112),Z1484,Z1484⟩,⟨(R u36 Z2244 36),Z6757,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5073 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6859,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,Z7439,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3808,Z7595,(R Z268 u8 8)⟩,⟨(R u7 Z1141 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u119 Z2761 119),Z6988,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z484,(R Z4595 u112 112),Z7735,Z484⟩,⟨Z1372,Z5350,Z1372,Z1372⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z7139,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R Z5005 u112 112),Z663,Z663⟩,⟨(R u126 Z1544 126),Z5518,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2313,Z6788,Z2313,Z2313⟩,⟨Z3390,Z7300,Z3390,Z3390⟩⟩,⟨⟨Z897,(R (R Z5093 u20 20) u84 84),Z897,Z897⟩,⟨Z1743,(R Z5732 u112 112),Z1743,Z1743⟩,⟨(R (R Z2586 u54 54) u58 58),Z6884,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3606,Z7469,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z7515,(R u1 Z15 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5117 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1782,Z5775,Z1782,Z1782⟩,⟨Z2643,Z6909,Z2643,Z2643⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z3868,Z7641,(R u72 (R u71 Z361 71) 72)⟩,⟨(R u121 Z1265 121),(R Z5240 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨(R u64 Z2896 64),Z7023,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4912 u20 20) u84 84),Z7764,(R u76 Z577 76)⟩,⟨Z1398,Z5413,Z1398,Z1398⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7200,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z703,(R Z5036 u112 112),Z703,Z703⟩,⟨Z1612,Z5605,Z1612,Z1612⟩,⟨(R u126 Z2384 126),Z6819,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7356,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7544,(R u1 Z40 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5148 u20 20) u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u36 Z1827 36),Z5809,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2668,Z6937,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4183 u20 20) u84 84),Z7674,(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5285 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2033,Z6226,Z2033,Z2033⟩,⟨(R u57 Z2946 57),Z7066,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4935,Z7792,(R u76 Z593 76)⟩,⟨(R Z1442 u84 84),Z5458,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2232,Z6732,Z2232,Z2232⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5059 u20 20) u84 84),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R Z1656 u128 128),Z5623,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2461,Z6843,Z2461,Z2461⟩,⟨Z3524,Z7401,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,Z7580,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5169 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1893,(R Z5847 u112 112),Z1893,Z1893⟩,⟨(R (R Z2716 u84 84) u100 100),Z6965,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z469 76),Z4415,Z7707,(R u76 Z469 76)⟩,⟨Z1347,(R Z5333 u112 112),Z1347,Z1347⟩,⟨(R u121 Z2112 121),Z6390,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7093,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z632,(R Z4972 u112 112),Z7824,Z632⟩,⟨(R Z1495 u125 125),(R Z5490 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u36 Z2250 36),Z6764,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5079 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5643,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6864,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z7447,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3828,Z7605,(R u72 Z284 72)⟩,⟨Z1191,Z5195,Z1191,Z1191⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u126 Z2806 126),Z6995,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,(R Z4651 u112 112),Z7741,Z493⟩,⟨Z1377,(R Z5375 u112 112),Z1377,Z1377⟩,⟨(R (R Z2162 u46 46) u58 58),Z6542,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7152,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5010,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨Z2322,Z6795,Z2322,Z2322⟩,⟨Z3417,Z7310,Z3417,Z3417⟩⟩,⟨⟨Z909,(R (R Z5097 u20 20) u84 84),Z909,Z909⟩,⟨Z1756,(R Z5736 u112 112),Z1756,Z1756⟩,⟨Z2598,Z6888,Z2598,Z2598⟩,⟨Z3611,Z7475,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7522,(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5121 u20 20) u84 84),Z1038,Z1038⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5781,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2647,Z6918,Z2647,Z2647⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z4091,Z7647,(R u72 (R u71 Z365 71) 72)⟩,⟨(R u121 Z1274 121),Z5244,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u119 Z2905 119),Z7032,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4916 u20 20) u84 84),Z7771,(R u76 Z581 76)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5429,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2212,Z6702,Z2212,Z2212⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7205,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5040 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1616 64),(R Z5610 u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2396 u112 112),Z6824,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3473,Z7360,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7549,(R u1 Z44 1)⟩,⟨Z1082,(R (R Z5153 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u36 Z1831 36),(R Z5819 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2674 36),Z6941,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u65 Z427 65),Z4243,Z7688,(R u65 Z427 65)⟩,⟨Z1320,(R Z5295 u112 112),Z1320,Z1320⟩,⟨(R u36 Z2041 36),Z6310,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2951 121),Z7073,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4948,Z7801,(R u76 Z597 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5467,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2236,Z6740,Z2236,Z2236⟩,⟨Z3322,Z7248,Z3322,Z3322⟩⟩,⟨⟨(R u76 (R u72 Z795 72) 76),(R (R Z5064 u20 20) u84 84),(R u76 (R u72 Z795 72) 76),(R u76 (R u72 Z795 72) 76)⟩,⟨(R u1 Z1663 1),Z5628,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6849,Z2472,Z2472⟩,⟨Z3533,Z7414,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3784,Z7584,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1124,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1124,Z1124⟩,⟨Z1903,Z5858,Z1903,Z1903⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6976,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z476,Z4531,Z7714,Z476⟩,⟨Z1355,Z5342,Z1355,Z1355⟩,⟨(R u121 Z2121 121),Z6430,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z7121,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4984 u112 112),Z7833,(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1499 u125 125),Z5497,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u36 Z2259 36),Z6773,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3376,Z7283,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5083 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,Z5648,Z1717,Z1717⟩,⟨(R u121 Z2551 121),Z6869,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3583,Z7455,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),Z3837,Z7612,(R u72 Z288 72)⟩,⟨(R Z1206 u8 8),Z5206,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6014,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6999,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4683,Z7746,(R Z517 u12 12)⟩,⟨Z1384,Z5388,Z1384,Z1384⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨(R u64 Z3088 64),Z7159,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨(R Z1575 u63 63),(R Z5568 u112 112),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2328,Z6800,Z2328,Z2328⟩,⟨Z3427,Z7315,Z3427,Z3427⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5102 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u100 100),Z5750,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩,⟨Z3642,Z7481,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,Z7526,(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5125 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u36 Z1819 36),Z5794,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2655,Z6924,Z2655,Z2655⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4131 u20 20) u84 84),Z7660,(R u72 (R u71 Z369 71) 72)⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1984 7),Z6154,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2911 119),Z7055,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u76 Z585 76),Z4922,Z7777,(R u76 Z585 76)⟩,⟨Z1424,Z5435,Z1424,Z1424⟩,⟨Z2220,Z6717,Z2220,Z2220⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7220,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z5045,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z5614,Z1635,Z1635⟩,⟨Z2412,Z6832,Z2412,Z2412⟩,⟨Z3500,Z7372,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,Z7557,(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5158 u20 20) u84 84) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u36 Z1835 36),Z5835,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2683 36),Z6951,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z436,Z4283,Z7692,Z436⟩,⟨Z1336,Z5308,Z1336,Z1336⟩,⟨(R Z2054 u8 8),Z6342,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2956 121),Z7077,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z605,Z4956,Z7809,Z605⟩,⟨Z1476,(R Z5474 u112 112),Z1476,Z1476⟩,⟨Z2240,Z6748,Z2240,Z2240⟩,⟨Z3326,Z7255,Z3326,Z3326⟩⟩,⟨⟨Z811,(R (R Z5068 u20 20) u84 84),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5633 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6854,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3792,Z7591,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R Z5180 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R Z1920 u69 69) u103 103),Z5958,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6982,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),Z4555,Z7720,(R u76 Z480 76)⟩,⟨Z1364,Z5346,Z1364,Z1364⟩,⟨(R u121 Z2128 121),Z6494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7131,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4988,Z7838,Z652⟩,⟨(R u126 Z1536 126),Z5511,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u76 Z2284 76),Z6783,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨Z882,(R (R Z5088 u20 20) u84 84),Z882,Z882⟩,⟨(R u36 Z1726 36),Z5715,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2576,Z6875,Z2576,Z2576⟩,⟨Z3593,Z7463,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z292,Z3854,Z7618,Z292⟩,⟨(R u72 Z1224 72),Z5216,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨Z2821,Z7010,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z523 76),Z4723,Z7751,(R u76 Z523 76)⟩,⟨Z1388,(R Z5398 u112 112),Z1388,Z1388⟩,⟨Z2180,Z6618,Z2180,Z2180⟩,⟨Z3117,Z7177,Z3117,Z3117⟩⟩,⟨⟨Z687,Z5019,Z687,Z687⟩,⟨(R Z1579 u63 63),Z5584,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,Z6807,Z2336,Z2336⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5107 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1764 u100 100),(R Z5761 u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2612,Z6896,Z2612,Z2612⟩,⟨Z3649,Z7492,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40376 ok40376)
