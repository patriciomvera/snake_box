import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s12078 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 34088551858214) (lf 3178761) (lf 1161964990027153412)) (node (lf 10134659219) (lf 119311039013063) (lf 112162400469046) (lf 10134659219)) (node (lf 837756402579759250) (lf 729173) (lf 972878684514615316) (lf 837756402579759250)) (node (lf 3288653861) (lf 9076870067985174806694) (lf 127557845844056) (lf 3288653861))) (node (node (lf 10000375941) (lf 105015911211163) (lf 3211553) (lf 10000375941)) (node (lf 86321931657349) (lf 1679437) (lf 125358956118106) (lf 86321931657349)) (node (lf 2214846491) (lf 423388398255423514) (lf 8191327234213792120864) (lf 2214846491)) (node (lf 1053937981860438178) (lf 130857655943338) (lf 8781650087062056714310) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 860289795624386718) (lf 94568200896536) (lf 95118293049477)) (node (lf 1253401) (lf 14966972619) (lf 116561655005256) (lf 1253401)) (node (lf 1318945) (lf 778331) (lf 999900283486847014) (lf 1318945)) (node (lf 96768634470540) (lf 16040943791) (lf 96768634470540) (lf 96768634470540))) (node (node (lf 3288473613) (lf 55531042054213) (lf 125355869110316) (lf 3288473613)) (node (lf 119309428072601) (lf 14295916691) (lf 127555697967112) (lf 119309428072601)) (node (lf 15235113123) (lf 15772442787) (lf 1044953872617635888) (lf 15235113123)) (node (lf 401453) (lf 2023651) (lf 401453) (lf 401453)))) (node (node (node (lf 1335443) (lf 7010591510958326464662) (lf 3244301) (lf 1335443)) (node (lf 10403111059) (lf 113813212455107) (lf 116560715481146) (lf 10403111059)) (node (lf 18143888236565) (lf 5973385241) (lf 828759098526138390) (lf 18143888236565)) (node (lf 1400875) (lf 15638241481) (lf 127556100063294) (lf 1400875))) (node (node (lf 9740205143287027277828) (lf 102816283967642) (lf 3350935) (lf 9740205143287027277828)) (node (lf 702645114753925252) (lf 13960323274) (lf 1917034) (lf 702645114753925252)) (node (lf 6375596059) (lf 122060489244874) (lf 828759099465662500) (lf 6375596059)) (node (lf 1417261) (lf 7315742765) (lf 1417261) (lf 1417261))) (node (node (lf 774704907479523460) (lf 393248) (lf 8633977029991542095896) (lf 774704907479523460)) (node (lf 48930482233365) (lf 8781650092566125297862) (lf 125358016593996) (lf 48930482233365)) (node (lf 88521223381137) (lf 14966964382) (lf 8781623047872106397734) (lf 88521223381137)) (node (lf 3154468903) (lf 1958121) (lf 3154468903) (lf 3154468903))) (node (node (lf 3288604689) (lf 127007083520195) (lf 102266124582956) (lf 3288604689)) (node (lf 7969822190145161560200) (lf 1744981) (lf 1044949471886704648) (lf 7969822190145161560200)) (node (lf 125905692565667) (lf 128108474425509) (lf 127556101013566) (lf 125905692565667)) (node (lf 11879686289) (lf 1859763) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 872488965) (lf 9076653868811560468630) (lf 3211535) (lf 872488965)) (node (lf 14161240211) (lf 129207314784459) (lf 128655343566906) (lf 14161240211)) (node (lf 88521223397517) (lf 14564360344) (lf 1071957876451164182) (lf 88521223397517)) (node (lf 129204361732267) (lf 495455339820105802) (lf 8191327250706466537534) (lf 129204361732267))) (node (node (lf 109961364447364) (lf 516151) (lf 3178845) (lf 109961364447364)) (node (lf 10256632915856673923090) (lf 1695823) (lf 102266795671606) (lf 10256632915856673923090)) (node (lf 12819112095) (lf 6241869909) (lf 999900283352629284) (lf 12819112095)) (node (lf 59926672416781) (lf 1957999) (lf 59926672416781) (lf 59926672416781))) (node (node (lf 1433745) (lf 14161600707) (lf 125354795368476) (lf 1433745)) (node (lf 119307817394327) (lf 14027432081) (lf 828744803935240200) (lf 119307817394327)) (node (lf 88521156264080) (lf 15504023779) (lf 1071957877793341482) (lf 88521156264080)) (node (lf 12819243183) (lf 1958065) (lf 12819243183) (lf 12819243183))) (node (node (lf 11879456909) (lf 126457663258823) (lf 116559775957036) (lf 11879456909)) (node (lf 10404368998033204142098) (lf 414377900465750036) (lf 972878683977744396) (lf 10404368998033204142098)) (node (lf 125355399856260) (lf 15571132580) (lf 130854232637508) (lf 125355399856260)) (node (lf 3959840803) (lf 16577773750) (lf 3959840803) (lf 3959840803)))) (node (node (node (lf 4630814725) (lf 34638576050203) (lf 3227927) (lf 4630814725)) (node (lf 10182728842672787832836) (lf 1053955576194228418) (lf 1736788) (lf 10182728842672787832836)) (node (lf 87971467575444) (lf 52233044189259) (lf 972878685319921696) (lf 87971467575444)) (node (lf 102816082649251) (lf 131407411765419) (lf 127557845057604) (lf 102816082649251))) (node (node (lf 112709673787525) (lf 105015844192430) (lf 3342703) (lf 112709673787525)) (node (lf 86871620378770) (lf 14027448523) (lf 119859250413626) (lf 86871620378770)) (node (lf 14966579355) (lf 6241820701) (lf 8781623046772594769956) (lf 14966579355)) (node (lf 97318390292621) (lf 7449927727) (lf 97318390292621) (lf 97318390292621))) (node (node (lf 1695919) (lf 1017928978064261315) (lf 102266124582956) (lf 1695919)) (node (lf 101715631349909) (lf 6107603027) (lf 1044926382142177288) (lf 101715631349909)) (node (lf 12013838499) (lf 15772475619) (lf 127555698294832) (lf 12013838499)) (node (lf 12819226791) (lf 1712305) (lf 12819226791) (lf 12819226791))) (node (node (lf 11879587985) (lf 48933166964745) (lf 125355869110316) (lf 11879587985)) (node (lf 120407060603027) (lf 14295908500) (lf 1044953870201716748) (lf 120407060603027)) (node (lf 127005875298467) (lf 9076870068535266394278) (lf 127556906319946) (lf 127005875298467)) (node (lf 12282388627) (lf 901214) (lf 12282388627) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 34088551858198) (lf 3211529) (lf 1204357)) (node (lf 10403094675) (lf 128107668971721) (lf 1490998) (lf 10403094675)) (node (lf 981871590655615122) (lf 729161) (lf 1044953870738587668) (lf 981871590655615122)) (node (lf 2617548809) (lf 15638257893) (lf 1071975470918910040) (lf 2617548809))) (node (node (lf 11074117765) (lf 104466155454634) (lf 3195179) (lf 11074117765)) (node (lf 117108525703317) (lf 44535388872717) (lf 128657491050586) (lf 117108525703317)) (node (lf 6375612447) (lf 122610245066907) (lf 8781623044573571514400) (lf 6375612447)) (node (lf 1053944579064430763) (lf 129207784521898) (lf 8191327260602071187536) (lf 1053944579064430763))) (node (node (lf 112710479093893) (lf 4228259873) (lf 102264782405656) (lf 112710479093893)) (node (lf 13745439023113) (lf 16040714443) (lf 8634031099575349706824) (lf 13745439023113)) (node (lf 2214830105) (lf 14967062734) (lf 127555698212902) (lf 2214830105)) (node (lf 95119165653132) (lf 16040911055) (lf 95119165653132) (lf 95119165653132))) (node (node (lf 5435957261) (lf 55531042086981) (lf 126455380754476) (lf 5435957261)) (node (lf 6789122479188201341064) (lf 14698569923) (lf 1071957875511640072) (lf 6789122479188201341064)) (node (lf 8338730055520019054755) (lf 1876069) (lf 8781623053369664536624) (lf 8338730055520019054755)) (node (lf 3288702993) (lf 2023635) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 1597587) (lf 9076653869361651925158) (lf 3293453) (lf 1597587)) (node (lf 12013723795) (lf 120410416455883) (lf 1523770) (lf 12013723795)) (node (lf 51129505521691) (lf 5973286937) (lf 972878684648833046) (lf 51129505521691)) (node (lf 58827831877675) (lf 128108541542600) (lf 7969885257028256448574) (lf 58827831877675))) (node (node (lf 83572548509828) (lf 1564735) (lf 3162439) (lf 83572548509828)) (node (lf 954846693886673028) (lf 114362968260748) (lf 128658162139236) (lf 954846693886673028)) (node (lf 6375596055) (lf 122060489244826) (lf 1044931881579446308) (lf 6375596055)) (node (lf 26941055131685) (lf 7315693645) (lf 26941055131685) (lf 26941055131685))) (node (node (lf 918828891648401540) (lf 1597507) (lf 8634031073187070640152) (lf 918828891648401540)) (node (lf 101715094462613) (lf 1513254010252525584) (lf 128656551526476) (lf 101715094462613)) (node (lf 88521290514584) (lf 6913040483) (lf 972878685991010346) (lf 88521290514584)) (node (lf 7449468971) (lf 16040927441) (lf 7449468971) (lf 7449468971))) (node (node (lf 5436219409) (lf 113263121064130) (lf 8486340038001930223660) (lf 5436219409)) (node (lf 1269787) (lf 51132995625029) (lf 8191327221019652587528) (lf 1269787)) (node (lf 125905692565637) (lf 15571132642) (lf 1071961177267748926) (lf 125905692565637)) (node (lf 97318457409680) (lf 1728691) (lf 97318457409680) (lf 97318457409680)))) (node (node (node (lf 4630585349) (lf 1515702) (lf 3260687) (lf 4630585349)) (node (lf 7748434236364146507923) (lf 129207314800843) (lf 1638472) (lf 7748434236364146507923)) (node (lf 86322065875085) (lf 14564262040) (lf 972878684917268506) (lf 86322065875085)) (node (lf 102815948431523) (lf 495455339820105770) (lf 8781623061066245931070) (lf 102815948431523))) (node (node (lf 42334217805837) (lf 4228341815) (lf 3318163) (lf 42334217805837)) (node (lf 100615582834835) (lf 7449747535) (lf 8486340043499488362550) (lf 100615582834835)) (node (lf 14966595743) (lf 6241869901) (lf 127555698196516) (lf 14966595743)) (node (lf 486415151055323172) (lf 7449960551) (lf 486415151055323172) (lf 486415151055323172))) (node (node (lf 1695889) (lf 15235342531) (lf 128653330300956) (lf 1695889)) (node (lf 101715094462601) (lf 941365585509941392) (lf 828752500516749320) (lf 101715094462601)) (node (lf 2886000675) (lf 15772459235) (lf 7969849217236121141290) (lf 2886000675)) (node (lf 11745452199) (lf 1908945) (lf 11745452199) (lf 11745452199))) (node (node (lf 14026940557) (lf 40136939708425) (lf 119858310889516) (lf 14026940557)) (node (lf 102815008792731) (lf 119311307530389) (lf 127555697999884) (lf 102815008792731)) (node (lf 1026915284114751620) (lf 61029808136231) (lf 972886383511928902) (lf 1026915284114751620)) (node (lf 3959840787) (lf 893021) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 9463472261) (lf 34088820293674) (lf 3162395) (lf 9463472261)) (node (lf 86321931657363) (lf 1053962173398221003) (lf 125358553464916) (lf 86321931657363)) (node (lf 87971467575436) (lf 52233044189211) (lf 127555698163744) (lf 87971467575436)) (node (lf 129205167055019) (lf 129207851638955) (lf 1071975465952673860) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 105015844192414) (lf 3252619) (lf 95118293082253)) (node (lf 100065759912082) (lf 14027448519) (lf 125356808634426) (lf 100065759912082)) (node (lf 12819095703) (lf 6241755165) (lf 828759099599880230) (lf 12819095703)) (node (lf 95119232770189) (lf 13503516619794991923246) (lf 95119232770189) (lf 95119232770189))) (node (node (lf 113261375897744) (lf 55531042021443) (lf 112161729380396) (lf 113261375897744)) (node (lf 119307280490633) (lf 745555) (lf 828759097586614280) (lf 119307280490633)) (node (lf 15235063971) (lf 15504007363) (lf 7969849220534656024624) (lf 15235063971)) (node (lf 16040583343) (lf 130857454665904) (lf 16040583343) (lf 16040583343))) (node (node (lf 14027202705) (lf 44535120437257) (lf 126455380754476) (lf 14027202705)) (node (lf 120409073885339) (lf 14497259668) (lf 8781623033578455236620) (lf 120409073885339)) (node (lf 100067236438178) (lf 8781695141208057757862) (lf 972891881070067792) (lf 100067236438178)) (node (lf 12550824099) (lf 901182) (lf 12550824099) (lf 12550824099))))) (node (node (node (node (lf 1335429) (lf 105015777091735) (lf 3227913) (lf 1335429)) (node (lf 12013707411) (lf 128107668906121) (lf 109963645616186) (lf 12013707411)) (node (lf 981886983952621714) (lf 729113) (lf 828750302432985110) (lf 981886983952621714)) (node (lf 3288653833) (lf 128108608659657) (lf 130857454469230) (lf 3288653833))) (node (node (lf 11074183301) (lf 104466155454618) (lf 3309867) (lf 11074183301)) (node (lf 117108257235077) (lf 3984911095072614334532) (lf 1867876) (lf 117108257235077)) (node (lf 2080595991) (lf 122610245001371) (lf 828753601907441700) (lf 2080595991)) (node (lf 1053944578930204834) (lf 7315742821) (lf 1044953874765119568) (lf 1053944578930204834))) (node (node (lf 112711552835717) (lf 507952) (lf 1245208) (lf 112711552835717)) (node (lf 18143619768329) (lf 16040714439) (lf 116561923440716) (lf 18143619768329)) (node (lf 10625473221738958618640) (lf 14967062686) (lf 1071957877524906022) (lf 10625473221738958618640)) (node (lf 96768634421388) (lf 16040911023) (lf 96768634421388) (lf 96768634421388))) (node (node (lf 3288473609) (lf 6912811079) (lf 128654404042796) (lf 3288473609)) (node (lf 7969714099905612644488) (lf 14698569875) (lf 7969849198544423469064) (lf 7969714099905612644488)) (node (lf 1351717) (lf 59380406698052) (lf 972881985465417790) (lf 1351717)) (node (lf 401425) (lf 2023603) (lf 401425) (lf 401425)))) (node (node (node (lf 1597603) (lf 9076626847213796245654) (lf 3326221) (lf 1597603)) (node (lf 14161207443) (lf 120410282221763) (lf 125356808634426) (lf 14161207443)) (node (lf 15944730714125) (lf 119311307448473) (lf 999900282413105174) (lf 15944730714125)) (node (lf 10994736874783114616866) (lf 1925227) (lf 7969903271426765963326) (lf 10994736874783114616866))) (node (node (lf 900803498022609028) (lf 4228341815) (lf 3178833) (lf 900803498022609028)) (node (lf 954848892909928580) (lf 13758972044) (lf 128658296356966) (lf 954848892909928580)) (node (lf 10805829787) (lf 122060489179290) (lf 855785095276511268) (lf 10805829787)) (node (lf 26941055131661) (lf 7315693613) (lf 26941055131661) (lf 26941055131661))) (node (node (lf 1216014783430770704) (lf 4765294659) (lf 119856968712216) (lf 1216014783430770704)) (node (lf 88520954929289) (lf 14027448525) (lf 119860995244116) (lf 88520954929289)) (node (lf 88521290514576) (lf 7181475939) (lf 999900283755282474) (lf 88521290514576)) (node (lf 11879702699) (lf 16040927409) (lf 11879702699) (lf 11879702699))) (node (node (lf 9731940489) (lf 1035941177416278210) (lf 8633913990591875072044) (lf 9731940489)) (node (lf 50031738724379) (lf 414379549934633028) (lf 1044953869933281288) (lf 50031738724379)) (node (lf 94569074278532) (lf 127558718603428) (lf 118759604551748) (lf 94569074278532)) (node (lf 1466419) (lf 135255098540210) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1409392645) (lf 12416630936) (lf 3293455) (lf 1409392645)) (node (lf 1220629) (lf 129207314768067) (lf 128656283091016) (lf 1220629)) (node (lf 88521223348365) (lf 119311240331416) (lf 999900282681540634) (lf 88521223348365)) (node (lf 129204227498147) (lf 486447590205374506) (lf 127556636950596) (lf 129204227498147))) (node (node (lf 9887652997286160605188) (lf 105015911309487) (lf 3285391) (lf 9887652997286160605188)) (node (lf 100615985504407) (lf 7449731143) (lf 8043681238323460374586) (lf 100615985504407)) (node (lf 10671579287) (lf 6241869853) (lf 7969849213937586257956) (lf 10671579287)) (node (lf 486415151055273996) (lf 7449960495) (lf 486415151055273996) (lf 486415151055273996))) (node (node (lf 1433759) (lf 14161633475) (lf 112160655638556) (lf 1433759)) (node (lf 119309428007063) (lf 1728595) (lf 1044925282630533128) (lf 119309428007063)) (node (lf 11208532131) (lf 15369789635) (lf 1044953872214982698) (lf 11208532131)) (node (lf 12819226795) (lf 1908913) (lf 12819226795) (lf 12819226795))) (node (node (lf 10805715081) (lf 48933703852103) (lf 8486484153190006341676) (lf 10805715081)) (node (lf 120407194837147) (lf 14497259730) (lf 7969849200743446724620) (lf 120407194837147)) (node (lf 125355869642884) (lf 131407277777063) (lf 1071965575314260038) (lf 125355869642884)) (node (lf 12550856883) (lf 884828) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 10000343173) (lf 34088820293658) (lf 3244315) (lf 10000343173)) (node (lf 117108257235091) (lf 1053962173263995074) (lf 128657088397396) (lf 117108257235091)) (node (lf 86321998758028) (lf 423388948615282762) (lf 7969849211738563002400) (lf 86321998758028)) (node (lf 129205167022243) (lf 130857656139978) (lf 1044949476047454278) (lf 129205167022243))) (node (node (lf 112710479126669) (lf 105015844126878) (lf 3187075) (lf 112710479126669)) (node (lf 100066162573463) (lf 14966989007) (lf 126456320278586) (lf 100066162573463)) (node (lf 14966579351) (lf 12839352759550854397980) (lf 1044931881713664038) (lf 14966579351)) (node (lf 97318390243469) (lf 16040943847) (lf 97318390243469) (lf 97318390243469))) (node (node (lf 1140957193) (lf 46734412161093) (lf 116559775957036) (lf 1140957193)) (node (lf 119309428007061) (lf 14698586323) (lf 1044931879700398088) (lf 119309428007061)) (node (lf 11476983971) (lf 15504007331) (lf 972874282441408560) (lf 11476983971)) (node (lf 8781505959783715651750) (lf 679987) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 1812111379) (lf 48933166948361) (lf 128654404042796) (lf 1812111379)) (node (lf 120409073901723) (lf 51682952757318) (lf 828744804740546580) (lf 120409073901723)) (node (lf 126455515504802) (lf 9076843046387410583718) (lf 127557308973136) (lf 126455515504802)) (node (lf 12550824083) (lf 770110) (lf 12550824083) (lf 12550824083))))) (node (node (node (node (lf 1597573) (lf 135802505339063) (lf 3195149) (lf 1597573)) (node (lf 14161191059) (lf 1663051) (lf 112162668904506) (lf 14161191059)) (node (lf 1286173) (lf 5973385289) (lf 828752501456273430) (lf 1286173)) (node (lf 3288637449) (lf 15638257865) (lf 972881979022803006) (lf 3288637449))) (node (node (lf 738671712145571973) (lf 104466155389082) (lf 3326251) (lf 738671712145571973)) (node (lf 117108525670533) (lf 3984911093423145517068) (lf 1884262) (lf 117108525670533)) (node (lf 4228112411) (lf 120410684874907) (lf 1044926384021225508) (lf 4228112411)) (node (lf 1053944579064422562) (lf 7315742797) (lf 8781623070961850581072) (lf 1053944579064422562))) (node (node (lf 112711552966797) (lf 507936) (lf 109961363914776) (lf 112711552966797)) (node (lf 18143619751945) (lf 16040845519) (lf 119860458373196) (lf 18143619751945)) (node (lf 88521357631641) (lf 122610177917086) (lf 7969849215037097885734) (lf 88521357631641)) (node (lf 3288719403) (lf 1076488969238724782) (lf 3288719403) (lf 3288719403))) (node (node (lf 5435957257) (lf 12027736546106405347394) (lf 8043600165833586163756) (lf 5435957257)) (node (lf 7969822186296669536392) (lf 981901281160872082) (lf 1044943974328483848) (lf 7969822186296669536392)) (node (lf 6778363941) (lf 59380406698020) (lf 999903583229689918) (lf 6778363941)) (node (lf 11879702701) (lf 1859795) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 106663500726404) (lf 9076653869361651826838) (lf 3162383) (lf 106663500726404)) (node (lf 12013756563) (lf 129206375243971) (lf 126456320278586) (lf 12013756563)) (node (lf 18143888187405) (lf 14564360392) (lf 127555698081814) (lf 18143888187405)) (node (lf 102816082665643) (lf 61030076604459) (lf 7969930293024530235454) (lf 102816082665643))) (node (node (lf 109960827576452) (lf 516155) (lf 3342673) (lf 109960827576452)) (node (lf 3691192343) (lf 13960323212) (lf 7379535399074901999670) (lf 3691192343)) (node (lf 10805829783) (lf 120410617757850) (lf 972878685588357156) (lf 10805829783)) (node (lf 26941055082509) (lf 7315497005) (lf 26941055082509) (lf 26941055082509))) (node (node (lf 1302673) (lf 13624729795) (lf 1277980) (lf 1302673)) (node (lf 101715631349911) (lf 14027432137) (lf 126458467762266) (lf 101715631349911)) (node (lf 88521290481808) (lf 7181492323) (lf 127555698245674) (lf 88521290481808)) (node (lf 11879702695) (lf 1958097) (lf 11879702695) (lf 11879702695))) (node (node (lf 10805715085) (lf 126457260597442) (lf 112161729380396) (lf 10805715085)) (node (lf 10404224882845128286226) (lf 414379549934632980) (lf 8781623031379431981064) (lf 10404224882845128286226)) (node (lf 125355869642914) (lf 15369781412) (lf 15570763844) (lf 125355869642914)) (node (lf 3959873587) (lf 16577781943) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 4630618117) (lf 1515672) (lf 3227925) (lf 4630618117)) (node (lf 46731190542357) (lf 981897982156300482) (lf 1671244) (lf 46731190542357)) (node (lf 720662262378037388) (lf 1794139) (lf 1071957876719599642) (lf 720662262378037388)) (node (lf 129205167038635) (lf 131407411962059) (lf 999917870841004100) (lf 129205167038635))) (node (node (lf 9887797112474236461060) (lf 105015911309471) (lf 3309935) (lf 9887797112474236461060)) (node (lf 819742003801809042) (lf 7449862223) (lf 112162668904506) (lf 819742003801809042)) (node (lf 12819095707) (lf 6241820749) (lf 1044953871812329508) (lf 12819095707)) (node (lf 97318390292645) (lf 7449927759) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 1695903) (lf 15235375299) (lf 116558702215196) (lf 1695903)) (node (lf 88520954912905) (lf 696403) (lf 828753600028393480) (lf 88520954912905)) (node (lf 11476967587) (lf 15369789603) (lf 972878686393663536) (lf 11476967587)) (node (lf 16040452267) (lf 15638077617) (lf 16040452267) (lf 16040452267))) (node (node (lf 11879456905) (lf 44535120453641) (lf 8634058105779951190060) (lf 11879456905)) (node (lf 102814874558611) (lf 118761551708308) (lf 8191327223218675843084) (lf 102814874558611)) (node (lf 6912663591) (lf 9076870068535266394310) (lf 972888582535184458) (lf 6912663591)) (node (lf 12282388643) (lf 7449862207) (lf 12282388643) (lf 12282388643)))) (node (node (node (lf 11074084997) (lf 34088820228122) (lf 3277083) (lf 11074084997)) (node (lf 117108525670547) (lf 1053962173398212802) (lf 1785946) (lf 117108525670547)) (node (lf 87971467526284) (lf 414381199000682522) (lf 972865486348386336) (lf 87971467526284)) (node (lf 837765199746654370) (lf 130857656139946) (lf 1044953874094030918) (lf 837765199746654370))) (node (node (lf 112711552868493) (lf 105015575691422) (lf 3219847) (lf 112711552868493)) (node (lf 100066162565266) (lf 13893198023) (lf 128655343566906) (lf 100066162565266)) (node (lf 14966841503) (lf 1826911) (lf 972878685722574886) (lf 14966841503)) (node (lf 96768634470564) (lf 16040943823) (lf 96768634470564) (lf 96768634470564))) (node (node (lf 2214731789) (lf 55530505183301) (lf 1409068) (lf 2214731789)) (node (lf 101715631349897) (lf 14295916739) (lf 972878683709308936) (lf 101715631349897)) (node (lf 12013887651) (lf 15772442819) (lf 8191327243009885143088) (lf 12013887651)) (node (lf 1450033) (lf 6577340466) (lf 1450033) (lf 1450033))) (node (node (lf 1812127763) (lf 48933703852041) (lf 109963377180726) (lf 1812127763)) (node (lf 120409073868947) (lf 1777753) (lf 828750302298767380) (lf 120409073868947)) (node (lf 126456052375714) (lf 9076870068535266164902) (lf 999917876880851032) (lf 126456052375714)) (node (lf 34638307581975) (lf 3195139) (lf 34638307581975) (lf 34638307581975))))))
set_option maxRecDepth 524288 in
private def p12078 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17f61b585f186de06ec21645c7850e09822c4c3d9055d12561b5842d87a60aba1cdc5f109bd025e22780e3093e111404b85c68507001c0b8426183121272043c0870505073601281c4810f011c145828d03120a1c1cd808701f203d413085cd034e003c0e681c502d609e2043c39b008e047408d832b010e1254002842d0142069c255c055029d125600780ab028e1732130c28d05160e6c0238189050e03e407a85cd034e003c0ea81cd038a05ac12d82cf07a609840e384a484c3124424a84ab045e09842c445cd82ae04940e2439b808e03ec08d832b07d60e6c2fe822485070a0c19582e507ce0a340c48287093a173400785e982ae0dba2e6c16b06dd0e6e01f842c850703ac1cd8283091606242f245bd894e10de1a8838306d50a0e145843685030a0c140837a8b4b001400181a700aa0402056c083015910de24d842d85a20aba1cdc32701d60a2c0c48287037600fc21b849b085a12741b783e907c20e6c0e982110b4916b61d984bc8b4b122c1198482893b12940e384a88937063c07e805a886f075409b805a84f3126c24e81c7874a10da0c6c1c7031909ce13982788b3f0e94300443180c610c2190c2db064100b6031802c802300442e642678272099a017c23107f9006e00d802e864704e4191459d83a616b22ccc0fb0659165607d858586560fac114457981f614a20bfc15502fd13a62bc8585071e153a061c0c309bd09fe1f7835106ed09de11481b70b69035e13b84e901ae13b213bc27704fd14a616e832a89ff04e42f444fd86ba003a26ec15d0b790e6e0af83ed0736069a133c2c104cd01e603c814e86cb065c0df410f87560d9202fc01500be043a18dc16d06dd051618d80f0821f043c0a244d987ce0be220ec3d306d509f60c585a884f3165413e859e84e709cc13c859884ef09e413b85a481df03bc20e427f8b3a09fc2cf4429869a0e941b3437f885213621bdc37f07c20dea1cec2910739099e192834684b7011c157424d845e0ff20bac25b02e9031612682668187030c06280c709f9030e27f80c30a0910a60c084dc884f06140c1852887ff0e641cd8376824f049c12343bb83ea0892162c2c504d9078e02b805301a2053a036c25707d900be036802e831b0dcc1c7815303c6063421384290775078e0f183ff07750e5e161839704ae0a6212fc3ab04bd180613085ff869a0d9212fc25f06c917f609884028aeb0a44156438586a20e122b8c0470381138e1188246882b15c427182730ae905de0bb8542870b0e141b543ff87fe10522fdc34d06cd17e60e9815d02f9073e0e785f482bf057c0b083ec8bef07ec1f68161045117d60aa817c8be701c40dc804a8be315b413d857a8bdf07340db8157033d17b601280aa8807075402d40018002100a15fc35b07de0fb205fc135011202fa127c2bf049d17ae0fa82228bd3020c08045e785ba0bd2127c24f04d90c861a083208bcb08bc10f45e387120daa2f0c2dd05f1177e1f3836a8bbb03ec2edc291065d17661a9839c8baf0a4419445d581f60caa2e9c0f9001d16ae05382f8887f0d5c1aa800e887b0b74194412583ce049218fc331063d10ee0cb839e81bb037408c4439832e088a21bc34d07290c7e16c831e8483075411082408867000c0b6440186b20e72133c01304e6099c2008028885b04d4044810086470c8c2d5442183a207aa0b9c3ed02b6003c1aa8172882f0d842164409857a0d22129c5d3022d0946129825107d900de15d826c805b004413d82a3005200b401b440786a60daa107c23f03ea08a204cc13f013105461df805a828b051401b8407084102660ed8150806b00d404c841708110176008805d041d10c61518036881704ec05e420f806a102c0c64081810202e2104c20907ca083a06bc27f01ad105e21d841681df10f40774429885210e21ffc433086d000621f8000867b10c419e400187fe00022e9c06d003600aa2d9c24f0b6501de00f8076885b0d7c007441d885a0b2a20dc1330691106616782a8882710f420d44118166024a207c1d7078d033600f802e809b104c0264075819a02e4001807488031044200421984ea0e02092c1e900b503be207804c816301fc092821903fe03bc0588419083905d6000804d02ea0ffa2e8c0230376173e0ab816c81b3036410b45cd80ba00d4014802d805a1022058c07f016110be0f08248884b08bc122440d885e10a4206440b884a10cc20545cb839e05ea2e4c0810175171e16c830906620bba11dc1cf0475105620a804c848304dc120423383de08cc10e407580ea0334015442380da171a202c18d009a05d4211402d8876101200ec01d0059101e21f84068b8f006c02444198876106221ac3b308c510ae134838706ed107e21a841e882310f42154175887e10420b7c16f000a05d22e2c1d9047705540bd42398476015411c45c383be091217ec26505f9170609f823d00b20d222dfc225044e07ec0d045bd83a606822ddc291055116e616b82ec8b6f05640ab82288b6b0894114815709cf07540d04345849e0d1213ac2bf049e0a7a06bc27509cd00b603a80d70059056e0ac815b07d916ce15f826a8b630b0414f4151858e016a0a5c151009e052a03bc077005d0d1615f829686870d1402b83428b5f075c0d145ad82ba067a048c087012204622d5c09102050b8616f82e1001d16a60f7822d0435) (ReplayFast.packedGroup 6 0x16841564289866611ba13cc2dd0af203ec19782c1041e0d2213ac0a3061a0bea12bc3f50632124211dc2a904760f4c309423b85520ab41e9804306d60dc41f383e10b6a03dc0b9420f80aa04fc2df41d98282046203dc07b095107360b58169001d058617c814d81460c4a056c3ef06ba0fb2054c4970666127a03dc07b01520a7412a8007001a0a6c16182b904ea021c143814d0c3609e417c80a3063a129c3038313070e02b41ed414d80f602a414d82c3057209d42528627050e186206dc437094902a603d80a90012003414f805900ae0b3406d819304b6083a06dc07b0152003414f82cd010e118406d84a5050e10dc30740db801a0a7c161805700b207ec13a82af01b60f8c1f38161094e0e040a684dd099d0586143831c829b0f9c1f185f081b7003414f805700b20a1c17c8113063a16fc2fb823f07de129a054c08700f607642d282e10152011c13c85cd055d02a6043807b03b20cd40b08605015102b62e5837a815312942d282e104ea10dc17a82f9015a0a24109829f0016095c05481cd06d6036c1e484a707660fec115814c815b07d4056808304510766043807b08c2076420e85c683b3107425284a10c5a185c250834d07e60a1c18e84a70b5609d414382af05f2027c089800f04ae07641d8839083b3139c1f28381047613740ec82268c2f07d425084e70c2e18b6170862b80860aba30bc2af02260be2273c22909ce0892250c2b90bd20a7c12a85cc883b107422b84a10c2e0abc14f81f500860a2230bc41d08ae128415782290086132607b800e89470164251446180f6132423083f5066b113c19a849e8c130d741f785f08943115c25084528be305e41c045c387d2088a264c41d08ae0abc14f805900a6015c22980490006083a03dc4c900f610dc1f982870c2d01ee1fa862b0992170c04382dd0af20cac145828d01fa182403d85f08c5713243138629850e16142de4627874e125a2fec5b306f5132626485fd07e6129422f82d9869a0b622fec4c90b8f11841fa44c98992021c16e832b01fa171c2fe462583ea08d411145fd851617f2311c3f7048d188618682f68c3f0b0c1ed44c9810e15e4264833b892e0cec22745ff85ba009417c445388a6068220ec2b9053e095c20e44cf847e088a144c05900ae0a24007823f03fa088a22ac3a50bfd0c761d28584810f021c24c427f875a0fd211dc17b0701021e04384a882070f6412d408788aa040c043827508ae0a7c161829d059a08ec143827f07e60cc42c284ce84ff0a1c18e847304fe133a2f5c22b0bd5183e22f827f094d12461d983f8810f1154043861d0c1d0b660b383668207040c22a8287093e0b6423084a5069a0e541ef818903da1242081c455010e040a30ec331093d040e08184c786620cdc2634103894a125c24f82d90602098c17640ad83ea08a4056810289231244114461b850e0a6c14e805900ae002c0e38189041f040c10746198476185e2c284a6863b0b6418e45c38752117a107c20f044d16561a784a686970d2c1b34461874a0ea4230449d8456170a22ac499093a165422a844f0c2b03ec19583e707d616d41b7461387d20daa2cac59509520ea4308c33907e9165622a845e893b12a43088287094a113c24e85948c2312a419c86018c0a12920a1c14308890d461d984a680db0954036427f8752161211dc38306a20dec1ed827f0475115e006800708ad16161a783b30721116e1d483a708b5115e12b831a88ab18042c2861108aa115c19d84c488ab0cdc19c84548c2312a4043860f892e0e9c1fa44c987ea0e9c1d284c88c1b0fdc122460b87aa0dc21a8c35107060db2304c2e501fe0caa303c1f5057d161607d832b0b0a0b9412a81930532014c02b800f0082047408d80a1029d083e081820e8c0b0e941fa4603825a04c411340ad83ea08dc11140878c02021c056822303ea120c24f82310c051806043828d0516161407f80fd0c0217c609285f102d206fa300c0870516161425480fd0bfb12941a683a5024a06fc0b283668be304940078045038117a615c82f505be0b7414f45cd85f2028c167831284f30b8417a4261876609820b0c1610b8e064c2d282e105f20bd42e68313013a09e22e6c2cf07120abc0dd8370863b0d0418e40a981520be22d2c007008a168614f82cd055d128e02b823e84f3003c12b85fc82c30b74146828b065601ec02380f901ea16ac2e6800e80f70b74195807b01060be203dc2dd065601ec2d2828d0312003c0b0815706de09e224dc22d048d01ee145828d00f5073617a82f9061a02a203dc0ff03260b7424d800f007e0abc17c807b0399128602c829e88a304dc11e40978282091a043c08708a2025a24ec189038d1246075831e891b08c41fd447f828e016a228c5c7008e096c21682b908a1105612b829e84f30a1c24e4097812e021c13c841508fe016414f82570be111fe0d3845382c217a220ac415034e0164228c29f04ae0daa20ac16102ae0db213cc189050e09e422981c7091a128420a845088a712442518453082b03b418f4261868209942d0414d882a15ac118847e812f021c30082c305120b3402b8053012e06e4157409783260a1c1ed814d055e06ec022800f04c20dbc1c1838907c217e400d8499012e02b61158603093d025e0fe8225015a02241088213012d180e1a083fc8c03021c14f82570b8e)) (q (ReplayFast.packedGroup 6 0xc3c1a480910a2e0fdc15b851d0ab6162c2a98547031a1632035c437006e04ac010800700360dbc1b883e706ae025401e8043011e0a2c00780f9065601ac1f380f906560fa4187834900aa04f40be80930636026c10b409587ce006c292832906560a641cb80f500b208f40be85ad061e0e42035c1eb00aa0d22010c1d10042008c0958007006e10dc0b6835706d6008c0b68155001200f400d83d30552093c14f85b100b2015c15882c303d608f408280ab0982030418780950b1e156c2a385870b26162c03584e4812b02541fb847f0b4e13bc13d859a83a30084011812b006e10dc00d804b00a2013c029806f00e211941a385f509820c3c048824307ee039a010c36f06e204ac01b8021007a0b14095837106de0fa41f08273008600dc1ab8007086e0f4c0d283e107d20aa420a805900ae003c0be823d0292084c260830f086a1452010c437006e04ac1b881d1086e00dc095836f06e20d5c1e4825d0456025c232804b00420b9c228811885ab04fc1a380590479097616a84c10282069418785ad098609740dc83f708da11aa16ac4c105ce05f429282d485cf014402a804b00060084082811885ab006c1878391012107460ef8071079a07ac0e884c1061e16b4261860d04bb164c12e859a848716b41fd830f0986097428f82430ab90b161eb81eb0552016420a4273879601b4154412b86a60dbc095836a837308bc1234181846212c2095c5d107920e7a003c037000d039e2a3855b030a139206bc2950bb102562af81e103f1024629085910486157a047c3d3055100de260808f025610dc00d809106d206f401b830f09da09cc2494037806e0b141ed40918256023c1a9835707c20fa421b837101220f540df4091808206e42fc81a703aa003c187814904260602047c4c106de06ec18481690256010421b808f012a09bc04840c38aca15fc1fb8582816b0b9407c848908a60cba04ac5ad067e1224172800e812306f40dd809505ce011c19982d50a6a16b426180910b9a050412e8246812b011c14e83ed07e2011c199801b061e16b4261835107ba1734177825d012a0fec12383b1028202d408c80b30112085c061844c811f0dbc0dd830902d204ac020843707d6006c1b9830f0912003c0e58085011e022c10980e701ad12262e9832a86e707b41a8c5350b5a0b5c261412b898204aa0ecc1d9048d04ae21b835506de06ec0de836b0612122417183c9061e16b419f832b022203141a884a8818b148c2b1824307f502d61a1830f07ba0ccc2d684c30b9a0bbc12e809507f60adc12381410232041402a8135016a05f4095406b80d60dcc0624489808e122212ec47f045e097425b453587be16542544525867e16b2244c4c1066616b424984c30912097424b451789b60fea269c2f7013e03dc049811901a215e225ac3ef03960fb2257c22f095d11fe11784b4884f11fc26984270a4911b62ad85350356154a046c20d011a0fb2232c051009e08f221ac5570a5e06ac2a541498292084410b8089019d0ad62f2846883f311b41fc41cb83ee07e2077c43508c901962b9857f0a26152c26f85570af6160c15a81290396019407745158472160c2b2822f08d511b6126846b88d60ecc23640b3816603921c8c51507ee0e4429a45158a7213bc0c18548890f0f242ec447f890e11fa0fcc1f9001d14361e383da831b048c0c640b18a9a150428685150162159a288c5170aa215142b580b10a21035e06b831c8303155c29f81810a5d16b61fc83fd045e135e2d684be891316e42614487830e060426b42fd89c215640c2854285b70b6c1a082fc85ef0b84007809f05ed02d610b8213016a0392242c489090e0974242453b808e0aaa26dc22f091512d61a084b4899b15942ab82430a31086e117821a89870d04266444d8682113223fc53b084e136a225c05300ae053a0a4c1f9041504ce0a4847e81af04cc08c4011861e130406b84ed002213e2224c2e506550c2e1a9819706130e7c1e4836a860f0c2c183830908910c2e261830b0895097e1a6825e8b0b06242c2460f81f60cba303c3e305e9161614383948a1702bc28544c787de0de2206c23104890b2e20682ca8333131c0cc84a489fb0d6c27e44c789520a6c22f42d98442084214dc3a505b1071e14381c68157053c05541b383c206ca067c0cb019e0462036c2c300da0a7a055c11902360084055426180ae0b4a12bc2c10535083e12b858481c3169419740dd81c203720ccc20f04c203ec30a819907d60cbc22b845385820a620ccc1990451098610782610bee0cce26383328333139c0cc84528667131419984cc8bef0fd422dc45b09960ebc23e45f1860e0c2422345cd87ba0bb22e5c35702d9171e012811c84770784122420f8476185407d820f069216fe15e828b055116d60fd822289830c0418184c0863714fc26f81850aad04ae2bf85830a1615cc29f85570a9615dc095818c84770d0c11d4007801a001c1aa831a84770984043823a84f3058417a426184f209822d2c2c10691168618284448af30c7411281310231098613084cf87120dac250c3e706ae0d5417c809f014e003a130c43709420c4c13082f4894310dc05182f904c30f9c16f836b079209bc1a1849f094e12a4130849288c307ec112441d860a0c0c22341fb83f607f400743918a8e060c272431d82320474037814e8633) (ReplayFast.packedGroup 6 0x12541aa83530ba61052016c53b07b602dc1cc840e804f00440008588803f001c000830b061e130401e816b02d2009c0e085f9003a00dc264401d823a046c00f801d0635009e1ec8027005a14ea01ec007002e0dc2016c08704ce007a00bc3d304b5004600380010022017c0b58169061e130400b8407005a07040f381cf004e084c00f845106d60fa41f083550292003a016c5ef034e014402c81d700c1005e00080070022017c0b480c1020e005c01683d5038100b6260830f0bf217bc0d3805100aa01640ea81d707a603341a4802c802f13041878001000e004402f8369061206440c485ef079200f427880170aad00f62ec801f01d6114413384c1061e00f42f2848480c30b4c1ed401180020c3c260801109e2009c2ab8581002f018408383d3079215ec2b685830566005c15182cb0861009e1ea85808023001c0008213003e03dc008836b06aa009a008c001000e007c0d480c106160c3c26080a102d605a407d8091068600440e082210bf2063c10981f5020e0da41e983c900d601dc1388053019a00b60588067007a0fdc27a858f005a1392058c56309de06142a4407784b20b241f181330422032c08f4011820e0f541ec807706d60d5413780108143182c0e2409b848208fc098811a812707ec00780f704ed024612b808680d7003c07b846080bf070c0e2836f03ce0d5c1a981a6804f07340fa81c306de064c2fc83e707c2009c00780f701361042013c1f50142009c06f80d305b2045a01bc3550929001e00382ff09820bec051841c80430b7c17c4007886e001a009c3bd073d001e00380010026008415682af08ae17a418c82dd02c100860098199000e008401b805708b612fc25c820f097900de234822f07f600dc14485f680270d4c0008495000e0004009835306de0dac1e4839f0b9e029c08f8141085d004e1a9836b06de004c1e4839f0312173c053805e80270d4c1b7836b07920e7c2ec85f90b9e0a1c05385ff05f2047408f82fb00260f8c1f580eb044205040f18211064202ca02fc11d01d60ad202bc22f047500f60588586804b04fc1124007886e001c0cc803d01260004012833f00d607e2012c057007a00942ef8328804b001c0cc803d0126000403580070332015c04a803d01220dc430982a1000207e41b582af07ce0f841688173019a0094187846909f213b428181b9018e048c02f4091807a001c04980c30155015e01e80070126000406282ad00ad01ae187856109f206bc0d6853700e2155202bc03d000e0664049800100d6015402b80910a1901ae1b8836b00d60d5c08285c702d9031622b829d053e02de166861e807b001c1c1809307920c3c0cc85ad007a03141fb80b68187066416185ad007a02dc1fb830f018902de1fd823b01dd00f60a0803c803f046c06c811c800f101c00380010859001e243800700260d4c000810707920f4c1cf836f0b9e007c0ab8025023e04740a0812d04ce03ec0cf8051029e03041878067007b188c28b4007850e0efc14982c106660d4c000836f007a009408f811d028203ac1878007048e09241fa81b109f60fdc27b40b389c6119a055c29906aa0daa049c0930332077c05540b18b2e0fdc2cd40ab89b6091204bc3d90555025607c844881270d4c1ea836a8123013c130408f826a02e201ec5cf007901c60ab81a480df04d404480b680d70024219406789ee13ac2cb802d0b4501961a9836e807b0d4c1cf83a3077e004e22b82968003004c000803d008201940b4802880270004032801307d609e2032c4a106dd012e1a98308802700040098169004600a6170827880370b8417c4013804600040b6800902aa0084014801b0222044c08282f905f604dc09a83e30626004c07140298002008c0b68021086e00341ab836b0792174400d802908ca012c11582d508ca09bc032831301460762032c2a105f6028c1e98421042e10740324029804605b401083c902aa1744083834300520c4c06080a301ba04640a080d10a22188c058402985f6028c10b841d0185008616e827880270084109400788e60c7c23840018982001c01e806f00d60c3c01e806f07aa0f4c0888115003601c42b684df0af60e6c2ab801300ce00040c3852e8003045428081110a2601f40208169037608a411386030a9607f40fa831d0b8a030429f800f0052054c125800080e3010410b8213019e07d411481bb03260dbc1f383550126003a037c04106d60dc41f4835506ae06ec264822880d70f4c003803d086e01ac1b783e906aa0d5c1878041003601bc1cd8071022608a41ea85f9084d01c628c807109bd01be00d8217042601bc04d800e80df02cc007406b800e00f421b830f0376006c037806b09be14641cd807181d21404063844680df006c0de81bb022608a40fa821302fe0c6a035c217042603940fa8205044500f60958198806f11dc1d98474804303541084007898204ac0108007006e10dc035802302da0d5c1b5806f007a023c14583d5004605b40aa81590ba2006c038809107c60c9c18780950456039c04b80aa81cf076c1e340ab861e08ec07780c4812b02541e481dd00b6051c10b80c2812b133410b8213019e0842048c1550036056c19580f500b60f240ee83f1040e0c3c18d407182aa0cfc18785c101ce08bc26b83f880df008c0b681550ba2012c027805300de01c4232829904da))) (q (q (ReplayFast.packedGroup 6 0xe7c1d0835f052d01f6007829501e501ce1d683ab08dd015602a81a1016d014e20482a8809303841954029877a021409a801280230ef400840218afa15bc15184f2803700a401083190046006c050804900a601cc0a7405b857e13f425a40178906005c254403b824a00ec02d4075866e11ba038c0010bc60b3c0b883570c56096c0b64017802e10dc0b184a6802f005c03881470c0101c62528017074a0fd40ad80c70332122c0f7827d02d2117200bc017094a007e1d2834d01360d9a00bc4a5003e01c4302833b066a0a8418b82e9002e122c03e833f005d01c625280c704ea022a033c33b0c09007e2d084a90906007c033814b042a050c098406780ce0e2400f82150296050c28d401f80ce007c0cc80a5025a066410a8071062601d2038c07107120e142a7817f02ee021a052c06702e2000200fc067003e0854000838902cd007e000838902e2029400f816b026d019e03384a48117124c12f849680cf019c10a814b0286126c2228143015e141405d80bf0816022c112848a80eb085407a80bd017e172403a825280cf10a40b2821500ce111405780f50a1e0c4c14283d50239031e1d280c6825f0cdc1fa40c788520d340b2801c817b03d405e85c9025e031a0a1c143089d05c61c48370824f0d7409340678b92019a096c44104fa110a00ec12d0b0a00720b4c34d08aa0bac1ef416786221602041c35b04d20b8c0414163876612320b0c2810c0e0de20afc0fd02be0cb41f5802482bf03f4197415d8c56172c2f1415b89320cdc24b415988e20cc42394147828e1262063c4df0a02031c28c409385ba024a0abc2dd07d9055607c82f882a30b8425a414f853e0aa20a4c235046e016a09cc343069204e4197403985560ca401c8034822f06fc08b81c081cf0aec07341478672113a0a2c13f00b504ee1f585ab039500ce1d78032826f027c00d411b808e046a09ac06b0bf901fe03f84008267057c0d241318626146208ec5090a0e061c268403180620472037c5fb0951019e0378066821f0f9c1f5810e80ff16cc1c0401783de08cc1168203002e091c03f810b01e2104c19e401186b20042096c047038504ae2ed80fd052216ec16880c901be066c1d040998bb603fc2eb8291044203cc1d0809905a204a601c82aa823f065c2e180ce806300c408f412782f2131a090c047038904661ce83e70bad032616682d100b500d617282e3001d005600a80c90069045e0118170821b0d840ca839e80fb01ec21e403580fa043401a40a58712029208ac19700b904461f283e906f1043e0738380820f0c342f341058312087a052c36b087e05ac1b8409d813a0294007400b851a002a081c129028902b60fb80ac82030c942d840f9814e027c27e403d85ba00f207bc17902c503d6182850a806700cc0da40d786a6035a03cc0ed00f1032e06583e70bb503ce20b83a281df0b7414880e981260be2028c353019601942ba8157004606ec02840e784a209aa072c3610195038e0428013068a0ffa025c3bd0095037e1e0815081bb098c08740d98682127a06bc5e3000103561c2800081a7098c19b82ec81a3175430780250b49033e0cb83a281970a441d140518092014403985bb0341031615482ad00e60122021c0430559030e1638348818304fc1a44075825e01d205cc231045e12ca02fc3bd00bd02de1148137044502d61178180816708c4257407785ae0c04177400b80160b8c1978077065102c605581930b6902ae00780ff08c102861ab816906dd026e252816708bd02562a1850f03fe15a201dc03b03890236105820d0276023405c4093865e13fc1944091832608a2047c2910b31009609c8024811302241bf84d4811302240c281830a55022629381870a79021e231848f031612b2009c359002502161de840081070a3412c407983de087203bc139020101ae0ae81d302f5019e18e812f02310186044808e80bf0d641bc405d86a60e7a025c359087500f60518620806f07bc1168200805b07d421c402989b20dba013c43b032e170a00ec0470559005e090812680230e7c2ce8380800f0fbc1be4001800e000400b805f02d200440b58028802f00440038017003a07d400f837106d605ac1aa82e109a6003a00fc35702d20db200ec017000e0c2c0008371003a0dac0b5816903820d54035818f0135005e000800700220f540e081c502d6064c0144011886e001c0008011004e005c02f805d02d2040c0e0801f0095005e0038001002e028402e8037038200b4168814f01e604c408e8225010a17b201bc1b70c0601e2013c011042e001c000803700be05a402e844b004e070401e804b834e0144255403d802200dc1a9836b0002001c02f816b00ba112c0b483c90bb200f406b800f0836025201ec05d052e002c2f6811d006304b40824027800e05ac01881a90002041c0db81cf07aa0f4402580ab004d00de0088217000e0004083830b014205ac0b48031007a07042fc803701f604742f6800b0169017608f811b010617b201bc333006d00f60b58031035206dc0e783d507a2009c04382c10155009e18a802709d20c1a01bc315042e0c6c18385f107ea0e9c26240278a9615dc29f84f109be160c0e48153071e017200fc353092900760b4816b07aa0dac1aa80928023001c0008011003e017c0b58169004e07042fc82ad055e0ae418784c1003a) (ReplayFast.packedGroup 6 0x640c4821b043e07cc085810280330014086805d022d004600281f5022a1294052834a801f0d3c1d98393001a0fec0c485eb09150026002822b005a136a002c45f001e001425283ad07ea000419d83350006002400c4005801e006c22f8021095200141d4801107e9008622784a706a601942f1816509260784019849700a2127c05082da801f117c010801b094e0fd4000801f001e1292010c3ad0752129406b84a8803710dc04d845f094a0eb414d84a9004a004a00cc45f09520ea41fa8001066a1294254834d08be122c0c583a905ba0e5414380e8800b117c254848b031600140008335003212942f081c70125006622f800500020cd419d84a90752006c31480928023066419d80030669001600284a8801f026c1a5400985ba17842ba80ef0226176a002c3a907e9000e001800f0022005c00281f509ce00240078011000a000c00b81f500aa016c15482ad07a60f6406484230046189426e8088801f0a44007815f00a50046001805b018a01ec148828b051a04040608460801f0a44007811902be06741e7803901bd003e14880cb01ca0e8401080fd0782037c064812880130c9403d400380060064014800f008e011400483230271003e2df802880130cbc1f580910069000e1458029064a0a440018125027e0eec00b400380060a340148325001216dc0e6800f008a17fc08b82af031e0b3c1e982d100220eec260830f04261602004c1c5037e01140c9800e800700a4146828b0012000c06080aa8053026403d82a906520b8c00c8045016200fc04c82cd0292005a00cc15f0556025c01480c8801b08bc1fd40018186056c00681a9028e006400082cf02ba05c200cc019094a051c0ad800d0352016c245822f049a0fec212833f0762077c24c811907b612a4167859f092500660a3802b02b600340d4805b007a00ec00c403d828e00ac0ad8291010a03841c54019801a015c00c403b801a0a6c02b84ba80570e240004025831206ca00cc147001a06a40cc84be801b056c01580b5003200ec01581f5007a065c0a380470082059409081e9012e01ec00680250582100a020c3f300dd00f60a3822901f6030a01dc48b0032051c018c1b9045e050408d824503be03ac08285708057051c03884a48033051c0ac807500b611a4117802b067e0fec1d882b7048e0464091847d08e20ed41d9824508f6079406a847902d2115421481f303e200640ba402b828e056403a805b049a11a2014c18f0381008607f807c803f133c0004011857a0512006c2250872099c03d40078022005c1f7800d0bc2004400380a907ea0e941d584ca801b004400b800d05ea0b7c05180a7042e01840bc82f6801b027c0538011002e0bcc00680ad01f2003c215814c801b004400b80a7013e0bcc02080a3042e0f0c1e282f306c6007c00680bf034e0084027846500760204104837507a2153c29985590ad206ac11784588043028c053802b07a209e41c384e10a66061c2ac401f85e6029c07c84b4800f004400382dd0b56005c00f84b5010609e200fc00701f21782003c00707ce0552003c007003e0b3c13c401f86c6004412d801f0951001e008836307d6001c31580b505c205e40148419004100a60368218804318ac170853b033201640b780b2800f0b7c1f58011059e039c166829f00860b8405a860902f20f2c003401186b2004c01083ef002206740fa83ed02ae0b8401480af059e18aa014c013002206741ac802107de07d41f682e1032e055c04283bd0b660ddc1e9862b015201cc1fa401180420214018801104aa0a540578278802300c41f78359002204ec0ab80ae802300f41f783bd05ba00a4008403186b20ef40428013073a0a3c01880290b3a00f41c3807e807b16ac05d402986b204340144031810a0a3c1ac83bd073a0234093802980620542010c359018e004c1de802900d602d402f811102c2022c1f183db017a00f406880490be6085411c809500421202063c387077a004c035827900ff0f8c03f40af870e038c1f7808a80c30f8c030408f82a60724202408d87de004c2ce805e80c30f9c1f5808c80930184057804880eb01d4238404985ba012202dc08f033101060fa805a802300440424031808200c205ac079016a031c16782d107a60f640908571019a01ac10982fc818f01e412d80b5816a01e400b808f06c605bc109834301b2026c29840b586c608e4109816f013602d4296408f8bba0f9c04740c38c3a1262047c291073a023c0af80c2817f003414140bd814e1782052c165017d01e60678363014a02f424f80b50906113c03c848a817b005c0cb8483091a10341d881df018d029606780bd002e026414880a5087a0cfc05a83fc814b005c05e80a501c30b3c2dd40a5817a005c0678291010a026400584c1061e09bc10980a4819f02f4067801708be09fc19a82dd025603ba067c45f075a051c1fa40998522033c08f83e70131031e0868116816f02dc25280bd817a125a05fc439093a0d9205ec3ab017102ee1ac84b481670d7405940118b66004205bc1710002019405b80b8813b179c2f0809d062502e619d83f4816f189c25440318006029c01840b383ee03da02cc3ef09ba068c2d7813300b2043a057c13d0a51029611c85650ae602cc13280b881430c0c249408b877a004c042806b068a0dea03fc35900fd006e2f0801a810f)) (q (ReplayFast.packedGroup 4 0x600484a701b6001400484a70006012c2458013031200042d484828003125c1d5800101520fd2000c009094e0fbc00280030002012c245801303120d640ab81ed0435000624b8009094e000424c8437094a098c1d580050012129c001804b091602141438013031206a426d82a5054e087c10d806307ba034c1788015048d000e2548003092e0e9c003812f0931001e2548003092e0e9c00384a5003e02e2003c00309520024253800700cd000e00b800d09520024253800f002210dc25283a507ea0cd4001800b05ba02b404e4011892612642cf80da801f124c03884a5000e167c24c400d800a002425384a9001a12941d2834d06ce05940078497003a113c30883f509320cd40838003028606e4245400f8542037405b8007093100362de8009800a06a40048483002e1234017838d07620edc19f800d091606e421285a9006e048c034808e801b001400b8197022a009c21d84a509460f9c03c80b50baa021a004c00f001212a41d98491074e003424b848b00060362004c00f07e6001400483fb07fa091c12283b1076e0ee40ef80690032065c245833f0312086c10f81f301d6004408480ed093e14a403b84988023048c026841f068203c2007c00f095200241fd83fd07620edc1dc8011091606e421283f50246077c034804d083e) (ReplayFast.packedGroup 1 0x9094e000c0008359077a0e7424f801303120014025848b09b600c422780ed043d))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12078 : (runProg 5 (evenMask 217) (s12078,get4 s12078 0) p12078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h84 h90 h98 h107 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u3 := (R (R (R (R Z4285 u26 26) u48 48) u90 90) u112 112)
  have u67 := (R (R (R (R Z4286 u26 26) u48 48) u90 90) u112 112)
  have u5 := (R (R (R (R Z4287 u26 26) u48 48) u90 90) u112 112)
  have u69 := (R (R (R (R Z4288 u26 26) u48 48) u90 90) u112 112)
  have u20 := (R (R (R (R (R Z5081 u26 26) u48 48) u84 84) u90 90) u112 112)
  have u32 := (R (R (R (R (R Z5345 u26 26) u48 48) u90 90) u96 96) u112 112)
  have u43 := (R (R (R (R (R Z5383 u26 26) u48 48) u90 90) u107 107) u112 112)
  have u60 := (R (R (R (R (R Z5401 u26 26) u48 48) u90 90) u112 112) u124 124)
  have u63 := (R (R (R (R (R Z5402 u26 26) u48 48) u90 90) u112 112) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u188 := (R (R u60 (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s12078 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z3351,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z415 65),Z1849,(R (R Z5316 u26 26) u90 90),(R u65 Z415 65)⟩,⟨(R Z646 u69 69),(R u60 (R u43 Z2245 43) 60),(R Z7133 u28 28),(R Z646 u69 69)⟩,⟨(R u20 Z971 20),Z2665,(R (R Z7764 u28 28) u52 52),(R u20 Z971 20)⟩⟩,⟨⟨(R u65 Z66 65),Z1487,Z3470,(R u65 Z66 65)⟩,⟨Z477,Z1924,(R (R Z5391 u26 26) u90 90),Z477⟩,⟨(R u7 Z707 7),(R (R Z2321 u61 61) u173 173),Z7483,(R u7 Z707 7)⟩,⟨(R Z1072 u69 69),(R (R Z2769 u118 118) u125 125),Z7831,(R Z1072 u69 69)⟩⟩,⟨⟨Z290,(R Z1605 u127 127),(R (R Z4768 u26 26) u90 90),Z290⟩,⟨Z546,(R u71 Z2018 71),(R (R Z5665 u48 48) u112 112),Z546⟩,⟨Z758,(R u63 (R u43 Z2413 43) 63),(R Z7594 u28 28),Z758⟩,⟨(R (R Z1126 u94 94) u118 118),(R u120 Z2855 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z1726,(R (R Z5202 u26 26) u90 90),(R u7 Z337 7)⟩,⟨Z591,(R u121 Z2119 121),(R (R Z6846 u28 28) u52 52),Z591⟩,⟨(R u65 Z856 65),(R u121 Z2551 121),(R Z7728 u52 52),(R u65 Z856 65)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u121 Z2955 121),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1388,Z3375,(R u65 Z31 65)⟩,⟨(R u65 Z424 65),Z1898,(R (R Z5330 u26 26) u90 90),(R u65 Z424 65)⟩,⟨Z653,(R u60 Z2258 60),(R Z7238 u28 28),Z653⟩,⟨Z1023,(R u120 Z2704 120),(R (R Z7774 u52 52) u98 98),Z1023⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1498 u94 94) u125 125),Z3613,(R Z163 u3 3)⟩,⟨(R Z487 u90 90),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R (R Z5399 u26 26) u48 48) u90 90) u112 112),(R Z487 u90 90)⟩,⟨(R u7 Z720 7),(R (R Z2342 u110 110) u125 125),(R Z7512 u28 28),(R u7 Z720 7)⟩,⟨Z1076,(R u62 Z2781 62),Z1076,Z1076⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z4845,(R Z294 u69 69)⟩,⟨Z559,Z2024,(R (R Z5732 u48 48) u112 112),Z559⟩,⟨Z795,(R (R (R Z2452 u107 107) u112 112) u127 127),Z7629,Z795⟩,⟨(R u7 Z1141 7),(R u128 (R u120 Z2909 120) 128),(R u7 Z1141 7),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1794,(R (R Z5228 u48 48) u112 112),(R u7 Z342 7)⟩,⟨Z598,Z2136,(R Z6876 u52 52),Z598⟩,⟨Z897,Z2590,(R (R Z7739 u28 28) u52 52),Z897⟩,⟨(R u120 Z1224 120),(R u121 Z2962 121),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1393,Z3384,(R u1 Z36 1)⟩,⟨(R u65 Z431 65),Z1905,(R (R Z5336 u26 26) u90 90),(R u65 Z431 65)⟩,⟨Z680,(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7256 u28 28),Z680⟩,⟨Z1053,(R (R Z2740 u61 61) u181 181),Z7791,Z1053⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),(R u63 (R u32 Z1560 32) 63),Z3742,(R (R Z191 u67 67) u84 84)⟩,⟨(R Z514 u3 3),Z1977,(R (R Z5424 u48 48) u112 112),(R Z514 u3 3)⟩,⟨(R u71 Z739 71),(R u62 Z2354 62),(R Z7528 u28 28),(R u71 Z739 71)⟩,⟨Z1092,Z2825,Z1092,Z1092⟩⟩,⟨⟨(R u71 Z321 71),(R u65 Z1700 65),(R (R Z4946 u26 26) u90 90),(R u71 Z321 71)⟩,⟨Z579,(R u120 Z2072 120),(R Z6754 u28 28),Z579⟩,⟨(R (R Z810 u96 96) u112 112),(R u121 Z2535 121),(R Z7651 u28 28),(R (R Z810 u96 96) u112 112)⟩,⟨(R u71 Z1163 71),(R u128 (R u120 Z2913 120) 128),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1816 u67 67) u107 107),(R (R Z5270 u48 48) u112 112),(R u71 Z363 71)⟩,⟨(R Z621 u5 5),(R (R Z2161 u58 58) u170 170),(R Z6997 u28 28),(R Z621 u5 5)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z7747 u28 28) u98 98),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z1253 57),(R (R (R Z3069 u107 107) u124 124) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1461,Z3425,(R u1 Z45 1)⟩,⟨(R Z461 u26 26),(R Z1920 u69 69),(R (R (R (R Z5375 u26 26) u48 48) u90 90) u112 112),(R Z461 u26 26)⟩,⟨(R (R Z701 u94 94) u110 110),Z2297,(R Z7449 u28 28),(R (R Z701 u94 94) u110 110)⟩,⟨Z1060,Z2761,(R (R Z7813 u52 52) u98 98),Z1060⟩⟩,⟨⟨Z286,(R (R Z1601 u96 96) u127 127),Z3825,Z286⟩,⟨(R (R Z541 u67 67) u107 107),(R u71 Z2007 71),(R (R Z5559 u48 48) u112 112),(R (R Z541 u67 67) u107 107)⟩,⟨(R u71 Z746 71),(R u62 Z2367 62),Z7563,(R u71 Z746 71)⟩,⟨Z1105,(R u63 Z2843 63),Z1105,Z1105⟩⟩,⟨⟨(R u71 Z332 71),(R Z1706 u98 98),(R (R Z5194 u26 26) u90 90),(R u71 Z332 71)⟩,⟨Z584,(R u57 Z2089 57),(R Z6816 u52 52),Z584⟩,⟨(R u65 Z845 65),(R u121 Z2544 121),(R (R Z7695 u28 28) u52 52),(R u65 Z845 65)⟩,⟨(R u71 Z1172 71),(R u128 (R u120 Z2924 120) 128),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1827,(R (R Z5292 u48 48) u112 112),(R u71 Z368 71)⟩,⟨Z632,(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7032 u52 52),Z632⟩,⟨Z958,Z2661,(R (R Z7757 u28 28) u52 52),Z958⟩,⟨(R u121 Z1277 121),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z3352,(R u65 Z21 65)⟩,⟨(R u65 Z418 65),Z1861,(R (R (R (R Z5320 u26 26) u48 48) u90 90) u112 112),(R u65 Z418 65)⟩,⟨(R Z647 u69 69),(R u60 (R u43 Z2250 43) 60),(R Z7168 u52 52),(R Z647 u69 69)⟩,⟨(R u20 Z973 20),(R u120 Z2693 120),(R Z7765 u28 28),(R u20 Z973 20)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1495 u94 94) u125 125),Z3519,(R u65 Z67 65)⟩,⟨Z479,Z1937,(R (R Z5393 u26 26) u90 90),Z479⟩,⟨(R u7 Z714 7),Z2334,Z7485,(R u7 Z714 7)⟩,⟨(R Z1073 u69 69),(R (R Z2770 u118 118) u125 125),Z7843,(R Z1073 u69 69)⟩⟩,⟨⟨Z291,(R u32 Z1614 32),(R (R Z4785 u26 26) u90 90),Z291⟩,⟨Z548,(R u71 Z2019 71),Z5668,Z548⟩,⟨(R u32 Z770 32),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7595 u28 28) u52 52),(R u32 Z770 32)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u120 Z2857 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z1729,(R (R Z5203 u26 26) u90 90),(R u7 Z338 7)⟩,⟨Z593,(R u121 Z2126 121),(R Z6847 u28 28),Z593⟩,⟨Z859,Z2560,Z7729,Z859⟩,⟨(R u20 Z1194 20),(R u121 Z2956 121),(R u20 Z1194 20),(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1389,Z3378,(R u65 Z32 65)⟩,⟨(R u65 Z427 65),Z1899,(R (R (R (R Z5333 u26 26) u48 48) u90 90) u112 112),(R u65 Z427 65)⟩,⟨Z656,(R u60 Z2262 60),(R Z7253 u28 28),Z656⟩,⟨Z1032,(R (R Z2716 u84 84) u124 124),Z7778,Z1032⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1553,Z3642,(R (R Z188 u67 67) u84 84)⟩,⟨(R Z490 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z5404 u26 26) u90 90),(R Z490 u90 90)⟩,⟨(R u7 Z723 7),(R (R Z2344 u110 110) u125 125),(R Z7520 u52 52),(R u7 Z723 7)⟩,⟨Z1077,(R u62 Z2789 62),Z1077,Z1077⟩⟩,⟨⟨(R Z296 u69 69),Z1659,Z4864,(R Z296 u69 69)⟩,⟨Z575,(R (R Z2054 u48 48) u56 56),(R (R Z5734 u48 48) u112 112),Z575⟩,⟨(R (R Z807 u96 96) u112 112),(R u57 Z2509 57),(R Z7648 u28 28),(R (R Z807 u96 96) u112 112)⟩,⟨(R u7 Z1145 7),(R u120 Z2910 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1813 u67 67) u107 107),Z5230,(R u7 Z344 7)⟩,⟨Z599,Z2141,Z6878,Z599⟩,⟨Z909,(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7740 u28 28),Z909⟩,⟨(R (R Z1229 u84 84) u96 96),(R u121 Z2963 121),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z3386,(R u1 Z39 1)⟩,⟨Z436,Z1911,(R (R (R (R Z5356 u26 26) u48 48) u90 90) u112 112),Z436⟩,⟨Z683,(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7358 u28 28),Z683⟩,⟨Z1054,(R (R Z2741 u61 61) u181 181),Z7793,Z1054⟩⟩,⟨⟨Z267,(R u63 Z1566 63),Z3756,Z267⟩,⟨Z522,(R u7 Z1987 7),Z5426,Z522⟩,⟨(R u71 Z740 71),(R u62 Z2356 62),(R (R Z7529 u28 28) u52 52),(R u71 Z740 71)⟩,⟨(R (R Z1098 u30 30) u150 150),(R u63 Z2836 63),(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z322 71),(R u65 Z1701 65),(R (R Z4948 u26 26) u90 90),(R u71 Z322 71)⟩,⟨Z580,(R Z2078 u112 112),(R Z6796 u28 28),Z580⟩,⟨(R u1 Z823 1),(R u121 Z2538 121),Z7656,(R u1 Z823 1)⟩,⟨(R u71 Z1167 71),(R u128 (R u120 Z2921 120) 128),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1822,(R (R Z5285 u48 48) u112 112),(R u71 Z364 71)⟩,⟨Z628,Z2166,(R (R Z6999 u28 28) u52 52),Z628⟩,⟨(R Z915 u90 90),Z2632,(R Z7750 u28 28),(R Z915 u90 90)⟩,⟨(R u57 Z1254 57),(R u62 Z3191 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3441,(R u65 Z62 65)⟩,⟨Z467,(R Z1921 u69 69),(R (R Z5376 u26 26) u90 90),Z467⟩,⟨(R (R Z702 u94 94) u110 110),Z2299,(R (R Z7451 u28 28) u52 52),(R (R Z702 u94 94) u110 110)⟩,⟨Z1064,Z2764,(R Z7814 u98 98),Z1064⟩⟩,⟨⟨Z287,(R (R Z1602 u96 96) u127 127),Z3854,Z287⟩,⟨(R (R Z543 u67 67) u107 107),(R u71 Z2010 71),(R (R Z5566 u48 48) u112 112),(R (R Z543 u67 67) u107 107)⟩,⟨(R u71 Z748 71),(R u62 Z2368 62),(R Z7578 u28 28),(R u71 Z748 71)⟩,⟨Z1108,(R Z2848 u56 56),Z1108,Z1108⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1720,(R (R Z5197 u26 26) u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z587,(R u57 (R u43 Z2095 43) 57),(R Z6829 u28 28),Z587⟩,⟨(R u65 Z847 65),(R u121 Z2547 121),Z7701,(R u65 Z847 65)⟩,⟨(R u71 Z1175 71),(R u120 (R Z2927 u118 118) 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1831,(R (R Z5293 u48 48) u112 112),(R u71 Z370 71)⟩,⟨Z635,(R (R (R Z2188 u98 98) u110 110) u122 122),Z7033,Z635⟩,⟨(R (R Z964 u67 67) u84 84),Z2662,(R Z7759 u28 28),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z1279 121),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1373,Z3353,(R u65 Z22 65)⟩,⟨(R u65 Z421 65),Z1864,(R (R Z5328 u26 26) u90 90),(R u65 Z421 65)⟩,⟨(R Z651 u69 69),(R u60 (R u43 Z2252 43) 60),(R Z7192 u28 28),(R Z651 u69 69)⟩,⟨(R u20 Z976 20),Z2695,(R (R Z7768 u28 28) u52 52),(R u20 Z976 20)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1496 u94 94) u125 125),Z3524,(R u65 Z69 65)⟩,⟨Z481,(R Z1945 u166 166),(R (R (R (R Z5397 u26 26) u48 48) u90 90) u112 112),Z481⟩,⟨(R u7 Z716 7),Z2336,(R Z7491 u28 28),(R u7 Z716 7)⟩,⟨(R Z1074 u69 69),(R u62 Z2777 62),(R Z7844 u52 52),(R Z1074 u69 69)⟩⟩,⟨⟨Z292,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R (R Z4792 u26 26) u48 48) u90 90) u112 112),Z292⟩,⟨Z551,(R u71 Z2022 71),(R (R Z5710 u48 48) u112 112),Z551⟩,⟨(R Z780 u48 48),(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7596 u28 28),(R Z780 u48 48)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u120 Z2858 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),(R u43 Z1773 43),(R (R Z5204 u26 26) u90 90),(R u7 Z340 7)⟩,⟨Z594,(R u121 Z2128 121),Z6852,Z594⟩,⟨Z864,(R (R (R Z2581 u52 52) u58 58) u178 178),(R Z7737 u28 28),Z864⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u121 Z2957 121),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1391,Z3380,(R u65 Z33 65)⟩,⟨(R u65 Z428 65),Z1902,(R (R Z5334 u26 26) u90 90),(R u65 Z428 65)⟩,⟨Z657,Z2283,(R Z7254 u28 28),Z657⟩,⟨(R Z1046 u5 5),Z2719,Z7783,(R Z1046 u5 5)⟩⟩,⟨⟨(R Z189 u67 67),(R u32 Z1554 32),Z3689,(R Z189 u67 67)⟩,⟨(R Z491 u90 90),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5408 u26 26) u90 90),(R Z491 u90 90)⟩,⟨(R u71 Z733 71),(R (R Z2345 u110 110) u125 125),(R Z7522 u28 28),(R u71 Z733 71)⟩,⟨Z1079,(R u62 Z2790 62),Z1079,Z1079⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u1 Z1663 1),(R (R Z4876 u48 48) u112 112),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z577,(R u120 Z2059 120),(R (R Z5761 u48 48) u112 112),Z577⟩,⟨(R (R Z808 u96 96) u112 112),(R u57 Z2512 57),(R Z7649 u28 28),(R (R Z808 u96 96) u112 112)⟩,⟨(R u71 Z1158 71),(R u120 Z2911 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1814 u67 67),Z5231,(R u71 Z361 71)⟩,⟨Z609,(R (R Z2157 u58 58) u170 170),(R Z6879 u52 52),Z609⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2608 u118 118) u122 122),(R (R Z7744 u28 28) u98 98),(R (R Z911 u84 84) u90 90)⟩,⟨Z1235,(R (R (R u121 Z2964 121) u122 122) u125 125),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1445 u84 84) u96 96) u124 124),Z3388,(R u1 Z40 1)⟩,⟨Z440,Z1914,(R (R Z5359 u26 26) u90 90),Z440⟩,⟨Z689,(R (R Z2294 u112 112) u124 124),(R Z7359 u28 28),Z689⟩,⟨Z1056,(R (R Z2744 u61 61) u181 181),(R (R Z7801 u52 52) u98 98),Z1056⟩⟩,⟨⟨(R Z268 u5 5),Z1590,Z3823,(R Z268 u5 5)⟩,⟨Z525,(R u7 Z1996 7),Z5524,Z525⟩,⟨(R u71 Z742 71),(R u62 Z2358 62),Z7535,(R u71 Z742 71)⟩,⟨(R (R Z1102 u30 30) u150 150),(R u63 Z2840 63),(R (R Z1102 u30 30) u150 150),(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z330 71),(R u65 Z1703 65),(R (R Z5005 u48 48) u112 112),(R u71 Z330 71)⟩,⟨Z582,Z2083,(R Z6804 u52 52),Z582⟩,⟨(R u65 Z840 65),(R u121 Z2541 121),(R Z7683 u52 52),(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),(R u128 (R u120 Z2922 120) 128),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1823,Z5287,(R u71 Z365 71)⟩,⟨Z629,(R (R (R Z2183 u98 98) u110 110) u122 122),Z7005,Z629⟩,⟨(R (R Z916 u84 84) u90 90),Z2646,(R Z7753 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z1274 121),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3445,(R u65 Z63 65)⟩,⟨Z470,(R Z1922 u69 69),(R (R Z5378 u26 26) u90 90),Z470⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2316 u61 61) u173 173),Z7457,(R (R Z703 u94 94) u110 110)⟩,⟨Z1067,(R (R Z2766 u118 118) u125 125),(R Z7825 u52 52),Z1067⟩⟩,⟨⟨Z288,(R (R Z1603 u96 96) u127 127),Z3866,Z288⟩,⟨(R (R Z544 u67 67) u107 107),(R u71 Z2012 71),(R (R Z5567 u48 48) u112 112),(R (R Z544 u67 67) u107 107)⟩,⟨(R u71 Z749 71),(R Z2370 u48 48),(R Z7586 u52 52),(R u71 Z749 71)⟩,⟨Z1114,(R u120 Z2852 120),Z1114,Z1114⟩⟩,⟨⟨(R u7 Z335 7),Z1723,(R (R Z5198 u26 26) u90 90),(R u7 Z335 7)⟩,⟨Z588,(R u121 Z2115 121),(R Z6837 u52 52),Z588⟩,⟨(R u65 Z849 65),(R u121 Z2548 121),(R Z7708 u98 98),(R u65 Z849 65)⟩,⟨Z1177,(R u57 Z2947 57),Z1177,Z1177⟩⟩,⟨⟨(R u1 Z392 1),Z1833,(R (R Z5294 u48 48) u112 112),(R u1 Z392 1)⟩,⟨Z641,(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z7043 u28 28),Z641⟩,⟨(R (R Z966 u67 67) u84 84),Z2663,(R (R Z7761 u28 28) u52 52),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z1280 121),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1374,Z3373,(R u65 Z23 65)⟩,⟨(R u65 Z422 65),Z1871,(R (R Z5329 u26 26) u90 90),(R u65 Z422 65)⟩,⟨Z652,(R u60 Z2256 60),(R Z7205 u28 28),Z652⟩,⟨(R u20 Z982 20),(R u120 Z2698 120),(R Z7772 u98 98),(R u20 Z982 20)⟩⟩,⟨⟨(R Z87 u98 98),(R (R Z1497 u94 94) u125 125),Z3525,(R Z87 u98 98)⟩,⟨Z484,(R Z1949 u166 166),(R (R (R (R Z5398 u26 26) u48 48) u90 90) u112 112),Z484⟩,⟨(R u7 Z719 7),Z2339,(R Z7499 u52 52),(R u7 Z719 7)⟩,⟨(R Z1075 u69 69),(R u62 Z2780 62),Z7845,(R Z1075 u69 69)⟩⟩,⟨⟨Z293,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z4842 u48 48) u112 112),Z293⟩,⟨Z557,(R u71 Z2023 71),(R (R Z5725 u48 48) u112 112),Z557⟩,⟨Z785,(R (R Z2451 u112 112) u127 127),Z7601,Z785⟩,⟨(R u7 Z1132 7),(R Z2877 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1788 u3 3),Z5214,(R u7 Z341 7)⟩,⟨Z596,(R Z2131 u107 107),(R Z6867 u52 52),Z596⟩,⟨(R u20 Z877 20),(R (R (R Z2582 u52 52) u58 58) u178 178),(R Z7738 u28 28),(R u20 Z877 20)⟩,⟨(R u120 Z1212 120),(R u121 Z2961 121),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1392,Z3382,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z430 65),Z1903,(R (R Z5335 u26 26) u90 90),(R u65 Z430 65)⟩,⟨Z663,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z7255 u28 28) u52 52),Z663⟩,⟨Z1051,Z2735,Z7787,Z1051⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u63 (R u32 Z1557 32) 63),Z3696,(R (R Z190 u67 67) u84 84)⟩,⟨(R u43 Z503 43),(R (R (R Z1976 u98 98) u110 110) u118 118),Z5419,(R u43 Z503 43)⟩,⟨(R u71 Z736 71),(R (R Z2346 u110 110) u125 125),(R Z7527 u28 28),(R u71 Z736 71)⟩,⟨Z1088,(R u62 Z2792 62),Z1088,Z1088⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1698 65),(R (R (R (R Z4945 u26 26) u48 48) u90 90) u112 112),(R u71 Z320 71)⟩,⟨Z578,(R u120 Z2068 120),(R (R Z5818 u48 48) u112 112),Z578⟩,⟨(R (R Z809 u96 96) u112 112),(R u57 Z2518 57),(R (R Z7650 u28 28) u52 52),(R (R Z809 u96 96) u112 112)⟩,⟨(R u71 Z1161 71),(R u128 (R u120 Z2912 120) 128),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1815 u67 67) u107 107),(R (R Z5261 u48 48) u112 112),(R u71 Z362 71)⟩,⟨(R Z620 u5 5),(R (R Z2159 u58 58) u170 170),Z6880,(R Z620 u5 5)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z1248 57),(R u121 Z3059 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z3415,(R u1 Z42 1)⟩,⟨Z453,(R Z1919 u69 69),(R (R (R (R Z5366 u26 26) u48 48) u90 90) u112 112),Z453⟩,⟨(R Z700 u110 110),Z2295,(R Z7361 u28 28),(R Z700 u110 110)⟩,⟨Z1058,Z2757,(R Z7812 u98 98),Z1058⟩⟩,⟨⟨(R Z269 u5 5),Z1591,Z3824,(R Z269 u5 5)⟩,⟨(R Z540 u67 67),(R u7 Z1997 7),(R (R Z5535 u48 48) u112 112),(R Z540 u67 67)⟩,⟨(R u71 Z745 71),(R u62 Z2365 62),(R Z7562 u52 52),(R u71 Z745 71)⟩,⟨Z1103,(R u63 Z2842 63),Z1103,Z1103⟩⟩,⟨⟨(R u71 Z331 71),(R u65 Z1704 65),(R (R Z5014 u48 48) u112 112),(R u71 Z331 71)⟩,⟨Z583,(R u57 (R u43 Z2086 43) 57),(R Z6808 u28 28),Z583⟩,⟨(R u65 Z843 65),(R u121 Z2542 121),(R Z7693 u28 28),(R u65 Z843 65)⟩,⟨(R u71 Z1171 71),(R u120 Z2923 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1825,Z5288,(R u71 Z366 71)⟩,⟨Z631,(R (R Z2185 u110 110) u122 122),Z7031,Z631⟩,⟨(R u20 Z926 20),Z2660,(R Z7755 u28 28),(R u20 Z926 20)⟩,⟨(R u121 Z1276 121),(R u63 Z3231 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1471 u30 30) u61 61) u157 157),Z3446,(R u65 Z64 65)⟩,⟨Z473,(R Z1923 u69 69),(R (R (R (R Z5390 u26 26) u48 48) u90 90) u112 112),Z473⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z2320 u61 61) u173 173),(R Z7464 u98 98),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1070 u69 69),(R (R Z2767 u118 118) u125 125),(R Z7828 u52 52),(R Z1070 u69 69)⟩⟩,⟨⟨Z289,(R (R Z1604 u96 96) u127 127),Z3868,Z289⟩,⟨(R (R Z545 u67 67) u107 107),(R u71 Z2016 71),(R (R Z5568 u48 48) u112 112),(R (R Z545 u67 67) u107 107)⟩,⟨(R u71 Z751 71),Z2401,(R Z7593 u28 28),(R u71 Z751 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u120 Z2854 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u7 Z336 7),Z1724,(R (R (R (R Z5201 u26 26) u48 48) u90 90) u112 112),(R u7 Z336 7)⟩,⟨Z589,(R u121 Z2117 121),(R Z6844 u28 28),Z589⟩,⟨(R u65 Z854 65),(R u121 Z2550 121),Z7727,(R u65 Z854 65)⟩,⟨Z1182,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z398 1),Z1836,(R (R Z5315 u26 26) u90 90),(R u1 Z398 1)⟩,⟨Z644,Z2242,(R Z7072 u28 28),Z644⟩,⟨(R (R Z967 u67 67) u84 84),Z2664,(R Z7763 u28 28),(R (R Z967 u67 67) u84 84)⟩,⟨Z1358,Z3319,Z1358,Z1358⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12078 ok12078)
