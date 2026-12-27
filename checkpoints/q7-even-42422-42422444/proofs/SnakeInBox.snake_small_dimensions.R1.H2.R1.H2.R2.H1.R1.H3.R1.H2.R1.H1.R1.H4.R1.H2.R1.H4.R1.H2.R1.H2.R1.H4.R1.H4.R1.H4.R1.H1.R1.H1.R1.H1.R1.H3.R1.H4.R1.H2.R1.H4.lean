import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s23144 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1117012563415990362) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 1117012562409111604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232641372183) (lf 765702099425329160) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 7526974222789667537028) (lf 7896071240443822080028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416572945) (lf 1080976068271767610) (lf 35737416572945) (lf 35737416572945)) (node (lf 193520556818520) (lf 855774095059959844) (lf 193520556818520) (lf 193520556818520)) (lf 3342681)) (node (node (lf 47832446984211) (lf 1026937269984591912) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356244511) (lf 8855491114249139077204) (lf 35738356244511) (lf 35738356244511)) (lf 1071986469458493610) (lf 9060122664)) (node (node (lf 14966595743) (lf 9150593961442522431532) (lf 14966595743) (lf 14966595743)) (node (lf 14832738445) (lf 134700912377888) (lf 14832738445) (lf 14832738445)) (lf 1728691) (lf 981884783385329718))) (node (node (node (lf 1335443) (lf 963856087935942684) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 864791188308705334) (lf 129204361732267) (lf 129204361732267)) (node (lf 1549304248956297302) (lf 96762929217544) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3162407)) (node (node (lf 1302663) (lf 8265123215508996046876) (lf 1302663) (lf 1302663)) (node (lf 3691405347) (lf 1035947767908483130) (lf 3691405347) (lf 3691405347)) (node (lf 15772459235) (lf 101166478983210) (lf 15772459235) (lf 15772459235)) (lf 3424615)) (node (node (lf 12349259924) (lf 963864884029063212) (lf 12349259924) (lf 12349259924)) (node (lf 106115624272048) (lf 9150612004428334268512) (lf 106115624272048) (lf 106115624272048)) (lf 62129856929871) (lf 1026915279751708683)) (node (node (lf 123705863954589) (lf 105557411708980) (lf 123705863954589) (lf 123705863954589)) (node (lf 1843407) (lf 134702523793446) (lf 1843407) (lf 1843407)) (lf 2023639) (lf 112155286781963))) (node (node (node (lf 90169886736517) (lf 918820090991247388) (lf 90169886736517) (lf 90169886736517)) (node (lf 95119232770189) (lf 8265096208204882935862) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305051) (lf 8781370837496880168982) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 1187981) (lf 1026915279751708712) (lf 1187981) (lf 1187981)) (node (lf 105015777091751) (lf 7896125303430559924288) (lf 105015777091751) (lf 105015777091751)) (lf 1099008066820260004) (lf 3252619)) (node (node (lf 18143888236557) (lf 963864884029112364) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940565911115702338) (lf 134703730999304) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 16040911055) (lf 116553870114827)) (node (node (lf 2886000675) (lf 1026926274868150324) (lf 2886000675) (lf 2886000675)) (node (lf 5704933395) (lf 134701986283568) (lf 5704933395) (lf 5704933395)) (lf 16577847487) (lf 131948912001035))) (node (node (node (lf 614411) (lf 8486322014807327686684) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 918839882200645690) (lf 7449468971) (lf 7449468971)) (node (lf 123710025195727) (lf 6125057710773940551712) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 14161240211) (lf 112155286781992) (lf 14161240211) (lf 14161240211)) (node (lf 3959840795) (lf 8412724209487914467392) (lf 3959840795) (lf 3959840795)) (lf 2040037) (lf 85770967089180)) (node (node (lf 990879889489084556) (lf 9150449846254446313516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129207314784459) (lf 1103503964429336596) (lf 129207314784459) (lf 129207314784459)) (lf 974947) (lf 128651921014836)) (node (node (lf 55528357437477) (lf 1035944469373550644) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734814781461) (lf 16442392646) (lf 46734814781461) (lf 46734814781461)) (lf 3482023) (lf 1008922873824018516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018060974129252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1080987063388209204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135254830145746) (lf 90165859352584) (lf 135254830145746) (lf 135254830145746)) (lf 3211543)) (node (node (lf 647185) (lf 8486367050803601473564) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 1008922871206674490) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101321437) (lf 7453277330577507614758) (lf 15101321437) (lf 15101321437)) (lf 3473755)) (node (node (lf 14429642899) (lf 1026938369496236072) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 9150566962934502342742) (lf 12953575583) (lf 12953575583)) (lf 15906726117) (lf 116557292929064)) (node (node (lf 12819095703) (lf 100059450884148) (lf 12819095703) (lf 12819095703)) (node (lf 6375989319) (lf 1103475378200330276) (lf 6375989319) (lf 6375989319)) (lf 2007253) (lf 1026920779927552054))) (node (node (node (lf 872488965) (lf 6715389547731715719196) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 981884780365168694) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1558295504352788506) (lf 828753600296828940) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408169)) (node (node (lf 1695903) (lf 8486511165991677591580) (lf 1695903) (lf 1695903)) (node (lf 100067571941522) (lf 1026943867054456890) (lf 100067571941522) (lf 100067571941522)) (node (lf 15772442819) (lf 104465953390654) (lf 15772442819) (lf 15772442819)) (lf 3441003)) (node (node (lf 50029725442067) (lf 1035922479140732972) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 9150666047623862812768) (lf 1597507) (lf 1597507)) (lf 132507192090855) (lf 100064886702132)) (node (node (lf 12953329821) (lf 119852807700532) (lf 12953329821) (lf 12953329821)) (node (lf 1679505) (lf 134701315194918) (lf 1679505) (lf 1679505)) (lf 2039929) (lf 117656804573242))) (node (node (node (lf 319495) (lf 1008892084880834588) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 8265105215404137693238) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101305045) (lf 828753600967917590) (lf 15101305045) (lf 15101305045)) (lf 3522871)) (node (node (lf 1204243) (lf 3892740136) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8265096213702441074752) (lf 105015642742935) (lf 105015642742935)) (lf 61029808136231) (lf 3449251)) (node (node (lf 18143888187405) (lf 1035922479140782124) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687948871) (lf 1103469879031496716) (lf 56630687948871) (lf 56630687948871)) (lf 24696987758) (lf 119852807651335)) (node (node (lf 12013838499) (lf 1116998268757737524) (lf 12013838499) (lf 12013838499)) (node (lf 14430150867) (lf 16443179078) (lf 14430150867) (lf 14430150867)) (lf 16510730430) (lf 136347495383051))) (node (node (node (lf 1663115) (lf 918820090991296540) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1008911876090232890) (lf 12819243183) (lf 12819243183)) (node (lf 123710025162911) (lf 747685504979615776) (lf 123710025162911) (lf 123710025162911)) (lf 3457357)) (node (node (lf 46732801187861) (lf 123151745237032) (lf 46732801187861) (lf 46732801187861)) (node (lf 532539) (lf 8855446073854818779212) (lf 532539) (lf 532539)) (lf 61030076604459) (lf 85765799510023)) (node (node (lf 2214846491) (lf 7896161321232462676012) (lf 2214846491) (lf 2214846491)) (node (lf 8043708269824413548682) (lf 1103478675795738646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059) (lf 131950724382772)) (node (node (lf 55528894341157) (lf 981902372551442484) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531270608053633044) (lf 134705073340504) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529) (lf 1080980466318344203)))) (node (node (node (node (lf 1335429) (lf 1080992562489983082) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1080989262411497524) (lf 26940786647049) (lf 26940786647049)) (node (lf 135254830145686) (lf 91264163037192) (lf 135254830145686) (lf 135254830145686)) (lf 3162395)) (node (node (lf 1187979) (lf 8265096193911231774748) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1117009263874179130) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709958095008) (lf 101166210400294) (lf 123709958095008) (lf 123709958095008)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 1117012562409111592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 8855464093750886432854) (lf 1581121) (lf 1581121)) (lf 16175177933) (lf 136348502523944)) (node (node (lf 35736342749213) (lf 963870381587218484) (lf 35736342749213) (lf 35736342749213)) (node (lf 1827023) (lf 134701180813348) (lf 1827023) (lf 1827023)) (lf 8121147447) (lf 1080963975187660854))) (node (node (node (lf 1409392645) (lf 8043555121041219354652) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1053942375476838454) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610245066955) (lf 6494001592850987663380) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 1140957193) (lf 9150666010240467468316) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1117015860944044090) (lf 1499191) (lf 1499191)) (lf 55531981545509) (lf 3441009)) (node (node (lf 120407060603027) (lf 819749694074175532) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 134700240912392) (lf 6644359235) (lf 6644359235)) (lf 16175194343) (lf 9328607284)) (node (node (lf 123708011454621) (lf 128649974464564) (lf 123708011454621) (lf 123708011454621)) (node (lf 1974497) (lf 134702523826218) (lf 1974497) (lf 1974497)) (lf 25233924184) (lf 123154362794042))) (node (node (node (lf 9740061023700435124228) (lf 1080949679992504348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 8265123229802647207990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832803997) (lf 6125039693076896153626) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 10134659219) (lf 119852807651368) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8043744292016778559552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007335) (lf 3187075)) (node (node (lf 88521223397517) (lf 7527136367765052981292) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736550504854511622) (lf 134702523580428) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 24696987696) (lf 123154362794036)) (node (node (lf 15235080355) (lf 1035940071326974004) (lf 15235080355) (lf 15235080355)) (node (lf 14698602707) (lf 134706147819630) (lf 14698602707) (lf 14698602707)) (lf 3162371) (lf 981890280943468608))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084880883740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1080969471201902650) (lf 16040452267) (lf 16040452267)) (node (lf 14967070935) (lf 747687704002871332) (lf 14967070935) (lf 14967070935)) (lf 3424597)) (node (node (lf 10182981059645553156100) (lf 131948912001064) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 532533) (lf 8855401042256591503444) (lf 532533) (lf 532533)) (lf 1630361895557480490) (lf 864776894657298439)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 134700241453078) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 100064618299446)) (node (node (lf 125355869642914) (lf 1053959967663112244) (lf 125355869642914) (lf 125355869642914)) (node (lf 1098999269653364884) (lf 747678904554258440) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326217) (lf 1008923973604081750)))) (node (node (node (node (lf 1335431) (lf 774704900767809564) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1117019159478976564) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 1071947978161569800) (lf 66526963769431) (lf 66526963769431)) (lf 3211553)) (node (node (lf 1695889) (lf 8265105201110486532124) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880016) (lf 1035945568885194810) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7181492323) (lf 1071957877524906022) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 12416458901) (lf 94561892728876) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389089) (lf 8486511200076538052698) (lf 106115691389089) (lf 106115691389089)) (lf 15906480301) (lf 94567328546860)) (node (node (lf 10625756967207516225564) (lf 1035927976698888244) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 105562176487482))) (node (node (node (lf 4630814725) (lf 9150359765465805717532) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 8043645207327418089526) (lf 3288703013) (lf 3288703013)) (node (lf 999920078253867162) (lf 7010456384819777716246) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391797)) (node (node (lf 3288473609) (lf 918828887084204072) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1117018059967332410) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1603336999258325028) (lf 3359091)) (node (node (lf 981870491076804746) (lf 9150404810258172526636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505150531) (lf 134701985955848) (lf 55530505150531) (lf 55530505150531)) (lf 131407411994831) (lf 105562444922932)) (node (node (lf 123708011454609) (lf 954868679756480564) (lf 123708011454609) (lf 123708011454609)) (node (lf 1728595) (lf 1103512761998884906) (lf 1728595) (lf 1728595)) (lf 2007261) (lf 126452897726522))) (node (node (node (lf 1138699) (lf 7822239228152575868956) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 53332690034775) (lf 855785094605422618) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 10403111059) (lf 131948911951912) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 9150548936441364922432) (lf 16711622839) (lf 16711622839)) (lf 1892581) (lf 9060122635)) (node (node (lf 121506840682637) (lf 8412580083304722071596) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 1103478675661520916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194289) (lf 126452897726516)) (node (node (lf 1351717) (lf 963886874261880884) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 134703730999364) (lf 14698569875) (lf 14698569875)) (lf 3260675) (lf 1117004866834595916))) (node (node (node (lf 112711552868493) (lf 1080949679992553500) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 981896874993221690) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967038111) (lf 7453277329477995986980) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 14295474325) (lf 1080969471201902632) (lf 14295474325) (lf 14295474325)) (node (lf 434205) (lf 8412724220483030745172) (lf 434205) (lf 434205)) (lf 131407411962027) (lf 1026906486007955484)) (node (node (lf 6375858207) (lf 8265123224305089069100) (lf 6375858207) (lf 6375858207)) (node (lf 182524098150412) (lf 134702523695130) (lf 182524098150412) (lf 182524098150412)) (lf 2023635) (lf 918834388870463542)) (node (node (lf 56628540153895) (lf 1026940568519524404) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232775720983) (lf 792716001010696200) (lf 52232775720983) (lf 52232775720983)) (lf 3211535) (lf 1117010364392734806))))) (node (node (node (node (node (lf 548869) (lf 1117015861950873696) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1026943867054456884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151174) (lf 101166075904008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 7527046280383705464964) (lf 8043645193033766928412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 1117004865827602490) (lf 62126769446953) (lf 62126769446953)) (node (lf 1585320401457315872) (lf 828755801064947750) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359067)) (node (node (lf 10256777031044682629126) (lf 1080980466318344232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 9150666041026793046100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1062978719843958954) (lf 9328558120)) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 15906480269) (lf 134700912394272) (lf 15906480269) (lf 15906480269)) (lf 1108019663920054450) (lf 981884783653765174))) (node (node (node (lf 1597587) (lf 1008892084880736284) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 918834384642457654) (lf 129204227498147) (lf 129204227498147)) (node (lf 1794139) (lf 12348751880) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 1433735) (lf 8412697168098940895260) (lf 1433735) (lf 1433735)) (node (lf 3691405331) (lf 1053962166686400570) (lf 3691405331) (lf 3691405331)) (node (lf 15369789635) (lf 999900283755282474) (lf 15369789635) (lf 15369789635)) (lf 3457383)) (node (node (lf 12349341846) (lf 981879282806980652) (lf 12349341846) (lf 12349341846)) (node (lf 106115624272032) (lf 8855473106447699329120) (lf 106115624272032) (lf 106115624272032)) (lf 62129856929839) (lf 1053936877918584843)) (node (node (lf 12953329823) (lf 112155286782004) (lf 12953329823) (lf 12953329823)) (node (lf 1974479) (lf 134701315031078) (lf 1974479) (lf 1974479)) (lf 2023607) (lf 116557292929082))) (node (node (node (lf 1105927) (lf 954848888547082268) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 8634031089679745056822) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853205) (lf 6125057705276382412822) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 11879587985) (lf 1035922479140667432) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 8265060184905422045248) (lf 105015777091735) (lf 105015777091735)) (lf 1892455) (lf 3375481)) (node (node (lf 2214830107) (lf 981879282807029804) (lf 2214830107) (lf 2214830107)) (node (lf 11953868503918561476612) (lf 16442392584) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040911023) (lf 116557561364532)) (node (node (lf 87650737709102135901454371) (lf 1035933474257109044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107619411) (lf 1103503966308384816) (lf 6107619411) (lf 6107619411)) (lf 16577716415) (lf 131950724382778))) (node (node (node (lf 1155211) (lf 8633895967397272535068) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 954868679756480570) (lf 4228243495) (lf 4228243495)) (node (lf 15101321435) (lf 6493992592248802672672) (lf 15101321435) (lf 15101321435)) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 116553870164008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959775259) (lf 8486511185782886891584) (lf 3959775259) (lf 3959775259)) (lf 2040049) (lf 85765396856843)) (node (node (lf 990878240020267148) (lf 7896125292435443646508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206509461699) (lf 1103469879702585366) (lf 129206509461699) (lf 129206509461699)) (lf 974931) (lf 128649974415371)) (node (node (lf 29139809902597) (lf 1053958868151468084) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933972254741) (lf 134705073340486) (lf 48933972254741) (lf 48933972254741)) (lf 3514795) (lf 1008922874092453972)))) (node (node (node (node (lf 1106053) (lf 1080990363735162982) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1117015860944044084) (lf 26940786663461) (lf 26940786663461)) (node (lf 122060220809366) (lf 1071946878649925640) (lf 122060220809366) (lf 122060220809366)) (lf 3227927)) (node (node (lf 647199) (lf 8633941003393546321948) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 1035944469373550650) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025212065) (lf 792724799788285990) (lf 123710025212065) (lf 123710025212065)) (lf 3408225)) (node (node (lf 14429708439) (lf 1117010363385823272) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 8412724221582542372950) (lf 12819292335) (lf 12819292335)) (lf 15906726093) (lf 117656804573224)) (node (node (lf 14966579351) (lf 864791188308672564) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 1035927978913873974))) (node (node (node (lf 1409359877) (lf 774704901707366428) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 1008906378532044854) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12765570287405265141786) (lf 101164465717260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424553)) (node (node (lf 1695919) (lf 9150593952646429409308) (lf 1695919) (lf 1695919)) (node (lf 3557187605) (lf 1035951066443415610) (lf 3557187605) (lf 3557187605)) (node (lf 15772442787) (lf 999903583229689918) (lf 15772442787) (lf 15772442787)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 1053936877918650412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 8855491123045232099428) (lf 4765294659) (lf 4765294659)) (lf 16175194347) (lf 3892740103)) (node (node (lf 15100813469) (lf 123151745237044) (lf 15100813469) (lf 15100813469)) (node (lf 16175079629) (lf 1103503965637296166) (lf 16175079629) (lf 16175079629)) (lf 206716307161176) (lf 119852807700487))) (node (node (node (lf 581639) (lf 1026906483658752028) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 8412679167994082541622) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101305037) (lf 747680006213517334) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 1543675923) (lf 105557411659816) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 8412670166292385923136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13208400242012121219110) (lf 3473785)) (node (node (lf 2214830101) (lf 1053936877918699564) (lf 2214830101) (lf 2214830101)) (node (lf 12027664488512300269574) (lf 1103472078054785036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 202317723713584) (lf 119855827861556)) (node (node (lf 15235063971) (lf 954875276826345524) (lf 15235063971) (lf 15235063971)) (node (lf 14698586323) (lf 134703731900490) (lf 14698586323) (lf 14698586323)) (lf 16510599358) (lf 136348770959418))) (node (node (node (lf 1155085) (lf 954848888547131420) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1026926274868150330) (lf 16040468655) (lf 16040468655)) (node (lf 15101321423) (lf 828753601907441700) (lf 15101321423) (lf 15101321423)) (lf 3490125)) (node (node (lf 46732801122309) (lf 125351036928040) (lf 46732801122309) (lf 46732801122309)) (node (lf 483381) (lf 8855464088253328293964) (lf 483381) (lf 483381)) (lf 1630363545429098570) (lf 85770967138332)) (node (node (lf 2214846487) (lf 8265096202707324796972) (lf 2214846487) (lf 2214846487)) (node (lf 8634004080183119200394) (lf 1103486372377247766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987) (lf 136348502523956)) (node (node (lf 125905692565667) (lf 1008923970718318644) (lf 125905692565667) (lf 125905692565667)) (node (lf 134155184283858) (lf 134706147213400) (lf 134155184283858) (lf 134155184283858)) (lf 3227913) (lf 1117009264881107028)))) (node (node (node (node (lf 1597573) (lf 1080992562758418538) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 1117018059967332404) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1108007568553951382) (lf 909818389160312840) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195163)) (node (node (lf 1187975) (lf 8412670146501176623132) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 981902372551442490) (lf 132504104607889) (lf 132504104607889)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 10805764245) (lf 1117015860944044072) (lf 10805764245) (lf 10805764245)) (node (lf 35738356162593) (lf 9150611998930776129622) (lf 35738356162593) (lf 35738356162593)) (lf 16175177901) (lf 136348770959400)) (node (node (lf 53330676293661) (lf 981884780365135924) (lf 53330676293661) (lf 53330676293661)) (node (lf 1958095) (lf 134701180829732) (lf 1958095) (lf 1958095)) (lf 7986798679) (lf 1080963975456096310))) (node (node (node (lf 2483134469) (lf 8264916049926136627228) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1080963973643714614) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066907) (lf 828753600833699860) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 2214731789) (lf 94561490010152) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680279) (lf 1035953265466703930) (lf 34638307680279) (lf 34638307680279)) (lf 195719848542276) (lf 3457393)) (node (node (lf 711654513434574986) (lf 7527091331768779194412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 134700509380616) (lf 14161633475) (lf 14161633475)) (lf 16175194319) (lf 105557411659783)) (node (node (lf 12953329809) (lf 131948912001076) (lf 12953329809) (lf 12953329809)) (node (lf 1843345) (lf 134701583466538) (lf 1843345) (lf 1843345)) (lf 16712130745) (lf 123154631229498))) (node (node (node (lf 1188959098322862084) (lf 1116978477548339228) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062946280693858444) (lf 8412697182392592056374) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832738461) (lf 7010483408616565243930) (lf 14832738461) (lf 14832738461)) (lf 3195205)) (node (node (lf 10403094675) (lf 123151745187880) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8265105220901695832128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911015) (lf 3219847)) (node (node (lf 86322065875085) (lf 7822284272944942678060) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 134699570364428) (lf 1663051) (lf 1663051)) (lf 132507192107185) (lf 123154631229492)) (node (node (lf 12013887651) (lf 1053954470104891444) (lf 12013887651) (lf 12013887651)) (node (lf 14430134467) (lf 134702925643838) (lf 14430134467) (lf 14430134467)) (lf 3187075) (lf 981890281211904064))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483658801180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1116998268757737530) (lf 12819226791) (lf 12819226791)) (node (lf 14967070927) (lf 828755800930730020) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 10537312403) (lf 136347495383080) (lf 10537312403) (lf 10537312403)) (node (lf 532525) (lf 9150548947436481200212) (lf 532525) (lf 532525)) (lf 131407546245323) (lf 918820094950866972)) (node (node (lf 4228112411) (lf 8265105209906579554348) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 1103503964563554326) (lf 42336231399437) (lf 42336231399437)) (lf 2007251) (lf 100059450884107)) (node (node (lf 125355399856260) (lf 1080981565829988404) (lf 125355399856260) (lf 125355399856260)) (node (lf 134155184283796) (lf 792714901499052040) (lf 134155184283796) (lf 134155184283796)) (lf 3195149) (lf 1026938371845161046)))) (node (node (node (node (lf 1597575) (lf 85765396955164) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 1080992560946430004) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769429) (lf 101166881308680) (lf 66526963769429) (lf 66526963769429)) (lf 3244321)) (node (node (lf 1302667) (lf 8412679153700431380508) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 1117010363385823290) (lf 3691421747) (lf 3691421747)) (node (lf 6913024067) (lf 91265371258918) (lf 6913024067) (lf 6913024067)) (lf 3506533)) (node (node (lf 101165808402580) (lf 864785690750517292) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691323553) (lf 8855446081551400173658) (lf 106115691323553) (lf 106115691323553)) (lf 8855504637150434525356) (lf 819749699241558060)) (node (node (lf 10625756967207516209168) (lf 1053942375476805684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1695949) (lf 1103512761596231716) (lf 1695949) (lf 1695949)) (lf 16712130775) (lf 105557411708939))) (node (node (node (lf 10000375941) (lf 819740897712701468) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 999920078253801626) (lf 8781343815899115896854) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473717)) (node (node (lf 3288604689) (lf 954857684640038952) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 1117019159478976570) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 195719848296484) (lf 3391859)) (node (node (lf 981871590588432522) (lf 864785690750566444) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 16443179016) (lf 55531042021443) (lf 55531042021443)) (lf 131407411994799) (lf 112155286732811)) (node (node (lf 8265006124671624773776) (lf 963875879145439284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5839167571) (lf 134702523875376) (lf 5839167571) (lf 5839167571)) (lf 1941725) (lf 126450682773515))) (node (node (node (lf 106507) (lf 7896026204447548293148) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 53332690001999) (lf 101165405241370) (lf 53332690001999) (lf 53332690001999)) (lf 3227975)) (node (node (lf 12013723795) (lf 136347495333928) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 8265123235300205346880) (lf 16711688377) (lf 16711688377)) (lf 1974503) (lf 774704906874748956)) (node (node (lf 121506572181645) (lf 8486367059599694495788) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 134702523645972) (lf 120410416455883) (lf 120410416455883)) (lf 1974509) (lf 126450682724363)) (node (node (lf 29139809902627) (lf 981901273039798324) (lf 29139809902627) (lf 29139809902627)) (node (lf 8043744303020015894674) (lf 16442392644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3318163) (lf 963886877550231636))) (node (node (node (lf 95118293049477) (lf 1116978477548388380) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1008918473160097850) (lf 1450033) (lf 1450033)) (node (lf 8265145767599913156766) (lf 792723700276658212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178841)) (node (node (lf 14295408773) (lf 1117004865827602472) (lf 14295408773) (lf 14295408773)) (node (lf 368669) (lf 8855446078252865290324) (lf 368669) (lf 368669)) (lf 131407411765419) (lf 1035913685262712860)) (node (node (lf 10805829787) (lf 8412697176895033917484) (lf 10805829787) (lf 10805829787)) (node (lf 14832738507) (lf 1103472079396962336) (lf 14832738507) (lf 14832738507)) (lf 2023603) (lf 954863185621057590)) (node (node (lf 88859811084653856798556166) (lf 1035947767908483124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106488855) (lf 738678302235164680) (lf 48934106488855) (lf 48934106488855)) (lf 3244303) (lf 1117010364661170262))))) (node (node (node (node (node (lf 548883) (lf 1117015862219309152) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1035951066443415604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 90164651393032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277077)) (node (node (lf 7527046286980976582794) (lf 8265006121918684200988) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695639569) (lf 963886874261880890) (lf 62125695639569) (lf 62125695639569)) (node (lf 193520556818464) (lf 828759099599880230) (lf 193520556818464) (lf 193520556818464)) (lf 3391835)) (node (node (lf 10256777044239291965446) (lf 1117009263874179112) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575607) (lf 8265123247394833252438) (lf 12953575607) (lf 12953575607)) (lf 1071985919098699946) (lf 9060171816)) (node (node (lf 12819095707) (lf 9150638997438796218412) (lf 12819095707) (lf 12819095707)) (node (lf 1062970472097464460) (lf 134700912541728) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2040053) (lf 1008906381418037302))) (node (node (node (lf 1597603) (lf 1116978477548240924) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 954863182198292534) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1558297154224275530) (lf 104459510726664) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309863)) (node (node (lf 1695879) (lf 8486484144393913319452) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1080983764853276730) (lf 12282388643) (lf 12282388643)) (node (lf 15369789603) (lf 909820589123387434) (lf 15369789603) (lf 15369789603)) (lf 3359083)) (node (node (lf 12349341844) (lf 1008900880973856812) (lf 12349341844) (lf 12349341844)) (node (lf 106115624206496) (lf 9150621011627589025888) (lf 106115624206496) (lf 106115624206496)) (lf 62129856897103) (lf 100064618266676)) (node (node (lf 15100813471) (lf 116553870164020) (lf 15100813471) (lf 15100813471)) (node (lf 1843405) (lf 134701315047462) (lf 1843405) (lf 1843405)) (lf 16577781975) (lf 116553870163979))) (node (node (node (lf 73735) (lf 963856087936040988) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 9150539923744552026166) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832853197) (lf 6493992586751244533782) (lf 14832853197) (lf 14832853197)) (lf 3424567)) (node (node (lf 1319057) (lf 1053936877918584872) (lf 1319057) (lf 1319057)) (node (lf 101717107859607) (lf 8412634137495366893632) (lf 101717107859607) (lf 101717107859607)) (lf 61029808365639) (lf 3408249)) (node (node (lf 15944730714125) (lf 1008900880973905964) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 134705073340424) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855513644349823500462) (lf 117656804573236)) (node (node (lf 11208532131) (lf 1053947873035026484) (lf 11208532131) (lf 11208532131)) (node (lf 6107586627) (lf 1103512762401538096) (lf 6107586627) (lf 6107586627)) (lf 16040845503) (lf 136347495383047))) (node (node (node (lf 1269899) (lf 9150404801462079504412) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 963875879145439290) (lf 11879702699) (lf 11879702699)) (node (lf 123710025162959) (lf 6494001599448057430048) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 1220629) (lf 117653516009512) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 8855392030659290234956) (lf 34638576050203) (lf 34638576050203)) (lf 136355549855972) (lf 85771235524636)) (node (node (lf 990879889489035404) (lf 8265060173910305767468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129207314800843) (lf 1103472078725873686) (lf 129207314800843) (lf 129207314800843)) (lf 974899) (lf 128652189450292)) (node (node (lf 55528894308389) (lf 1080980466318344244) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531272257522516036) (lf 134706147213382) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3547567) (lf 1035944471588290644)))) (node (node (node (node (lf 1138821) (lf 1117019160485757030) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1035953265466703924) (lf 22542605918217) (lf 22542605918217)) (node (lf 1108007568553951382) (lf 101166210138120) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277079)) (node (node (lf 647215) (lf 8855301932278463594524) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 1053958868151468090) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101321377) (lf 855785095410728998) (lf 15101321377) (lf 15101321377)) (lf 3440993)) (node (node (lf 14429905047) (lf 1008926169741606952) (lf 14429905047) (lf 14429905047)) (node (lf 12819292319) (lf 8486511197877514797142) (lf 12819292319) (lf 12819292319)) (lf 15906726061) (lf 119855827861544)) (node (node (lf 14966841503) (lf 918834384642424884) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 1035927979182309430))) (node (node (node (lf 2483101701) (lf 7084324429206577840156) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 1026920777309962294) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122610379350219) (lf 6125057704176870785044) (lf 122610379350219) (lf 122610379350219)) (lf 3457321)) (node (node (lf 7600842271574581133446) (lf 9150611967044938924060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557072917) (lf 1053965465221333050) (lf 3557072917) (lf 3557072917)) (node (lf 8634112179769926238370) (lf 12348751942) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 1080958476085526572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (lf 132507192090831) (lf 9060171828)) (node (node (lf 106113677893777) (lf 125351036928052) (lf 106113677893777) (lf 106113677893777)) (node (lf 15101173905) (lf 1103512761730449446) (lf 15101173905) (lf 15101173905)) (lf 25233924214) (lf 119852807700491))) (node (node (node (lf 1237127) (lf 1035913683047710748) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 8486466144289054965814) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101304989) (lf 747680007421476886) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 1812111379) (lf 116553870114856) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 8486457142587358347328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13208400238163494748198) (lf 3506553)) (node (node (lf 2214830093) (lf 1080958476085575724) (lf 2214830093) (lf 2214830093)) (node (lf 12027736546106338197510) (lf 1103475376589717516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 202317723713584) (lf 119852807651339)) (node (node (lf 11476983971) (lf 963882476215304244) (lf 11476983971) (lf 11476983971)) (node (lf 14295916739) (lf 16443179096) (lf 14295916739) (lf 14295916739)) (lf 15973728446) (lf 954868683447631936))) (node (node (node (lf 42334217805837) (lf 963856087936090140) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1035933474257109050) (lf 11745452199) (lf 11745452199)) (node (lf 15101321375) (lf 747687702794911780) (lf 15101321375) (lf 15101321375)) (lf 3375445)) (node (node (lf 10182836931262867980292) (lf 126450682773544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 483373) (lf 8265105231896812109908) (lf 483373) (lf 483373)) (lf 1630363545429098538) (lf 85765799510027)) (node (node (lf 4228128799) (lf 8412670155297269645356) (lf 4228128799) (lf 4228128799)) (node (lf 8634058124478226456714) (lf 134700241289238) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1666396739890462770) (lf 136347495333899)) (node (node (lf 125905692565637) (lf 1026938369496236084) (lf 125905692565637) (lf 125905692565637)) (node (lf 1098999269653364884) (lf 747674506507681800) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681) (lf 1117009265149542484)))) (node (node (node (node (lf 1138823) (lf 1117021359509012586) (lf 1138823) (lf 1138823)) (node (lf 1333088032240467976) (lf 1053968763756265524) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53332287348821) (lf 91265370996744) (lf 53332287348821) (lf 53332287348821)) (lf 3244315)) (node (node (lf 1302673) (lf 8855392004271011168284) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 1008923970718318650) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6913040483) (lf 101166210547750) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 12416376981) (lf 1117018059967332392) (lf 12416376981) (lf 12416376981)) (node (lf 4362477601) (lf 9150621006130030886998) (lf 4362477601) (lf 4362477601)) (lf 15906676941) (lf 94567060111404)) (node (node (lf 10625612834976808796176) (lf 1008906378532012084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14966972619) (lf 1103492970386636836) (lf 14966972619) (lf 14966972619)) (lf 7986798647) (lf 1116992772206690358))) (node (node (node (lf 4630618117) (lf 8633850931400998748188) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 1116992771199549494) (lf 3020251173) (lf 3020251173)) (node (lf 122610245001371) (lf 5903651740395191353366) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 3288473613) (lf 819749693805658152) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1053967664244621370) (lf 34638307581975) (lf 34638307581975)) (lf 195719848542244) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 7896026213243641315372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 134701180551176) (lf 15235375299) (lf 15235375299)) (lf 16175194287) (lf 105562176487476)) (node (node (lf 15100813457) (lf 136347495383092) (lf 15100813457) (lf 15100813457)) (node (lf 1974417) (lf 134701583482922) (lf 1974417) (lf 1974417)) (lf 136905708437688) (lf 125351036928011))) (node (node (node (lf 9740061023700435124228) (lf 819740897981153308) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 8486484158687564480566) (lf 1433647) (lf 1433647)) (node (lf 8265136760400524181660) (lf 8781370839695903424538) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342661)) (node (node (lf 12013707411) (lf 126450682724392) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 8412679173491640680512) (lf 12953526455) (lf 12953526455)) (lf 1108016365720846502) (lf 3416479)) (node (node (lf 121506572230797) (lf 7896071249239915102252) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 1103464382010146836) (lf 58829979623499) (lf 58829979623499)) (lf 1974511) (lf 125351036878859)) (node (node (lf 15235113123) (lf 1080976068271767604) (lf 15235113123) (lf 15235113123)) (node (lf 14430134419) (lf 134702925660222) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 1008911878976176192))) (node (node (node (lf 95118293082253) (lf 1035913683047759900) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 954875276826345530) (lf 16040452263) (lf 16040452263)) (node (lf 14967070879) (lf 828759099465662500) (lf 14967070879) (lf 14967070879)) (lf 3490133)) (node (node (lf 14295408787) (lf 918839882200645672) (lf 14295408787) (lf 14295408787)) (node (lf 532509) (lf 8855419056655101018196) (lf 532509) (lf 532509)) (lf 130307900137643) (lf 954848891969896476)) (node (node (lf 4228112407) (lf 8486466138791496826924) (lf 4228112407) (lf 4228112407)) (node (lf 182524098199620) (lf 1103469879971020826) (lf 182524098199620) (lf 182524098199620)) (lf 2007219) (lf 100064886734902)) (node (node (lf 125355869642884) (lf 1117010363385823284) (lf 125355869642884) (lf 125355869642884)) (node (lf 1761367) (lf 738672804676943880) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 1035945571099918422)))) (node (node (node (node (lf 1204363) (lf 85765799608348) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1117021358502264884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1549291054346977364) (lf 96761721257992) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3277089)) (node (node (lf 1433739) (lf 8486466129995403804700) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 1008926169741606970) (lf 3959857203) (lf 3959857203)) (node (lf 6913024035) (lf 999890383050309670) (lf 6913024035) (lf 6913024035)) (lf 3359079)) (node (node (lf 10738647188) (lf 918828887084269612) (lf 10738647188) (lf 10738647188)) (node (lf 106115288670369) (lf 8486529214475047567450) (lf 106115288670369) (lf 106115288670369)) (lf 1957999) (lf 94561892663307)) (node (node (lf 10805829789) (lf 1080963973643681844) (lf 10805829789) (lf 10805829789)) (node (lf 15101190349) (lf 1103475378334548006) (lf 15101190349) (lf 15101190349)) (lf 16712130743) (lf 105562444922938))) (node (node (node (lf 11074117765) (lf 85765799706652) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8633995060882726027318) (lf 97318390292645) (lf 97318390292645)) (node (lf 990912328639266970) (lf 6125039690877872898070) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506485)) (node (node (lf 10805715085) (lf 963864884028997672) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 1117021358502264890) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 130307497681061) (lf 3424627)) (node (node (lf 1286173) (lf 918828887084318764) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 16442228744) (lf 55531042086981) (lf 55531042086981)) (lf 16040943823) (lf 112159514787892)) (node (node (lf 2617548835) (lf 981890277923356724) (lf 2617548835) (lf 2617548835)) (node (lf 6107603027) (lf 134701986119728) (lf 6107603027) (lf 6107603027)) (lf 16376496348) (lf 128649974464523))) (node (node (node (lf 221195) (lf 8043600157037493141532) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8634103147273783115830) (lf 7449485359) (lf 7449485359)) (node (lf 53332690001951) (lf 999900282681540634) (lf 53332690001951) (lf 53332690001951)) (lf 3260743)) (node (node (lf 14161207443) (lf 963870381587218472) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8412697187890150195264) (lf 136352328261814) (lf 136352328261814)) (lf 2040039) (lf 774704900767711243)) (node (node (lf 720662262378037388) (lf 8633941012189639344172) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206509478091) (lf 134700107071508) (lf 129206509478091) (lf 129206509478091)) (lf 16175177905) (lf 126453166161972)) (node (node (lf 55528088969251) (lf 1008922871206674484) (lf 55528088969251) (lf 55528088969251)) (node (lf 1744981) (lf 134705073340484) (lf 1744981) (lf 1744981)) (lf 3326211) (lf 963886877818667092))) (node (node (node (lf 112711552966797) (lf 7527136358968959959068) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 1035940071326974010) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 909828290805055524) (lf 1843297) (lf 1843297)) (lf 3227993)) (node (node (lf 954848892909928580) (lf 963886874261880872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 9150611997831264501844) (lf 1564735) (lf 1564735)) (lf 1071986469458690250) (lf 1080949681536499740)) (node (node (lf 10805829783) (lf 8486484153190006341676) (lf 10805829783) (lf 10805829783)) (node (lf 15906480331) (lf 1103478676466827296) (lf 15906480331) (lf 15906480331)) (lf 1859795) (lf 954863185889493046)) (node (node (lf 88859811120685952419553286) (lf 1053962166686400564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232641470535) (lf 747685501624123400) (lf 52232641470535) (lf 52232641470535)) (lf 3326223) (lf 1008926172627337306))))) (node (node (node (node (node (lf 548899) (lf 1053967664244621323) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1053965465221333044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 103367511405016791359471638) (lf 909817289648668680) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 253969) (lf 8412580074508629049372) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 981901273039798330) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 193520556769312) (lf 792724798580326438) (lf 193520556769312) (lf 193520556769312)) (lf 3440987)) (node (node (lf 12282159251) (lf 1008923970718318632) (lf 12282159251) (lf 12282159251)) (node (lf 12953575599) (lf 8486484176279750525014) (lf 12953575599) (lf 12953575599)) (lf 16175177963) (lf 9328607272)) (node (node (lf 14966579355) (lf 9150666019036560490540) (lf 14966579355) (lf 14966579355)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (lf 2007269) (lf 1026920779659116598))) (node (node (node (lf 7158066364012550996100) (lf 774704901304713244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 963870381587251254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1558297154224275482) (lf 828752500785184780) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326247)) (node (node (lf 1433759) (lf 8412724189696705167388) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 1117012562409111610) (lf 12282388627) (lf 12282388627)) (node (lf 15772475619) (lf 101166881636400) (lf 15772475619) (lf 15772475619)) (lf 3391851)) (node (node (lf 1269787) (lf 1026915279751774252) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 8855491120846208843872) (lf 106115221553312) (lf 106115221553312)) (lf 62129856897071) (lf 100059182432267)) (node (node (lf 10805813393) (lf 117653516009524) (lf 10805813393) (lf 10805813393)) (node (lf 1974477) (lf 1103492970520854566) (lf 1974477) (lf 1974477)) (lf 16577650871) (lf 116557561364538))) (node (node (node (lf 188423) (lf 981870486713958428) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 8043744286519220420662) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853149) (lf 6494001593950499291158) (lf 14832853149) (lf 14832853149)) (lf 3473719)) (node (node (lf 1450129) (lf 1116987273641295912) (lf 1450129) (lf 1450129)) (node (lf 105015642841239) (lf 7896161332227578953792) (lf 105015642841239) (lf 105015642841239)) (lf 56631493189671) (lf 3424633)) (node (node (lf 1946378261) (lf 1026915279751823404) (lf 1946378261) (lf 1946378261)) (node (lf 56630687883331) (lf 1103466580496564236) (lf 56630687883331) (lf 56630687883331)) (lf 1974385) (lf 117657073008692)) (node (node (lf 11476967587) (lf 1080969471201902644) (lf 11476967587) (lf 11476967587)) (node (lf 6107586579) (lf 16443179076) (lf 6107586579) (lf 6107586579)) (lf 16510730462) (lf 136348502523962))) (node (node (node (lf 1400971) (lf 864776894657544220) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 981890277923356730) (lf 11879702695) (lf 11879702695)) (node (lf 15101321431) (lf 828753601639006240) (lf 15101321431) (lf 15101321431)) (lf 3391821)) (node (node (lf 46731190509587) (lf 119852807700520) (lf 46731190509587) (lf 46731190509587)) (node (lf 11584834533905444192282) (lf 8412679180088710447180) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1925227) (lf 819740903148535836)) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 129207314768067) (lf 1103473178237517846) (lf 129207314768067) (lf 129207314768067)) (lf 811091) (lf 131950455947316)) (node (node (lf 55528088969221) (lf 1117009263874179124) (lf 55528088969221) (lf 55528088969221)) (node (lf 1531272257522515988) (lf 134703731114058) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178761) (lf 1080980467862077524)))) (node (node (node (node (lf 1204357) (lf 1117019160754192486) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1053967664244621364) (lf 26940786663433) (lf 26940786663433)) (node (lf 135254360342678) (lf 855775192826560520) (lf 135254360342678) (lf 135254360342678)) (lf 3326231)) (node (node (lf 81605370723245044590002182) (lf 7896161312436369653788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1080980466318344250) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101304993) (lf 101166210383910) (lf 15101304993) (lf 15101304993)) (lf 3490145)) (node (node (lf 100615985488019) (lf 1026940568519524392) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 8855446079352376918102) (lf 864796144030826654) (lf 864796144030826654)) (lf 16175177957) (lf 131950724382760)) (node (node (lf 1318945) (lf 954863182198259764) (lf 1318945) (lf 1318945)) (node (lf 1695947) (lf 1103486373316771876) (lf 1695947) (lf 1695947)) (lf 8121147479) (lf 1053942377423388726))) (node (node (node (lf 4630585349) (lf 7895981168451274506268) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1035927976698921014) (lf 1417261) (lf 1417261)) (node (lf 121510733373595) (lf 6493992585651732906004) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 1187857) (lf 9150638988642703196188) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1080987063388209210) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1876069) (lf 3408241)) (node (node (lf 120407194837147) (lf 1116987273641361452) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 134700106678280) (lf 5033746499) (lf 5033746499)) (lf 132507192090799) (lf 3892740107)) (node (node (lf 123705863938193) (lf 126450682773556) (lf 123705863938193) (lf 123705863938193)) (node (lf 16174915729) (lf 1103478677137915946) (lf 16174915729) (lf 16174915729)) (lf 206716307161176) (lf 119856096297018))) (node (node (node (lf 1368199) (lf 1053928081825628188) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 9150548930943806783542) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832804045) (lf 999900282413105174) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 1812127763) (lf 117653515960360) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 8855392024062220468288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13208400242012120989734) (lf 3539321)) (node (node (lf 88521223397525) (lf 1116987273641410604) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736550504384708614) (lf 1103478675124649996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 202317723713584) (lf 119856096297012)) (node (node (lf 12013854883) (lf 1008918473160097844) (lf 12013854883) (lf 12013854883)) (node (lf 14295916691) (lf 134705074077790) (lf 14295916691) (lf 14295916691)) (lf 135255903944894) (lf 963875882433953856))) (node (node (node (lf 80999653353768227677749252) (lf 981870486714007580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1053947873035026490) (lf 12819226795) (lf 12819226795)) (node (lf 122610245099727) (lf 7453232293481722200100) (lf 122610245099727) (lf 122610245099727)) (lf 3391829)) (node (node (lf 10182981046450943836164) (lf 128649974464552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 483357) (lf 8412679184486756958292) (lf 483357) (lf 483357)) (lf 1630363545428901930) (lf 85771235573788)) (node (node (lf 6375612447) (lf 8486457131592242069548) (lf 6375612447) (lf 6375612447)) (node (lf 8634058123378647646346) (lf 134700241305622) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023669) (lf 136348770959412)) (node (node (lf 94569074278532) (lf 1035945568885194804) (lf 94569074278532) (lf 94569074278532)) (node (lf 134154714497172) (lf 738671705165299720) (lf 134154714497172) (lf 134154714497172)) (lf 3293449) (lf 1008923973335646294)))) (node (node (node (node (lf 1204359) (lf 1117021359777448042) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508168) (lf 1080990361923141684) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 66526426882133) (lf 999890383049900040) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 1433745) (lf 9150539909450900865052) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 1026938369496236090) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181475939) (lf 999900283486847014) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 12416458903) (lf 819749693805723692) (lf 12416458903) (lf 12416458903)) (node (lf 106115691389105) (lf 9150666042126304673878) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909) (lf 94561490010123)) (node (node (lf 10625756950164884652048) (lf 1026920777309929524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16040714443) (lf 134701180977188) (lf 16040714443) (lf 16040714443)) (lf 7986667575) (lf 1116992772475125814))) (node (node (node (lf 4630683653) (lf 8855211860285916020764) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 7896071254737473241142) (lf 24741897609229) (lf 24741897609229)) (node (lf 999920078253867210) (lf 6125012669280108625942) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375413)) (node (node (lf 2214731785) (lf 94561892663336) (lf 2214731785) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 1080989262411497530) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1603336999258325028) (lf 3506545)) (node (node (lf 981871590655615114) (lf 8264961094718503436332) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 124258908455107) (lf 134701314785288) (lf 124258908455107) (lf 124258908455107)) (lf 16040943847) (lf 105557411659787)) (node (node (lf 15101075617) (lf 918839882200645684) (lf 15101075617) (lf 15101075617)) (node (lf 1080987069697327248) (lf 1103503965905731626) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2007277) (lf 125353654517818))) (node (node (node (lf 1188972292462395396) (lf 7527091322972686172188) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719403) (lf 8634085132875273601078) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 828753601236353050) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 14161191059) (lf 128649974415400) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 8634040102376557953088) (lf 136902151184567) (lf 136902151184567)) (lf 16711999717) (lf 3383707)) (node (node (lf 88521223348365) (lf 8265006130714777223212) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194289) (lf 125353654517812)) (node (node (lf 8338730055520019054755) (lf 1117004865827602484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569923) (lf 16442245188) (lf 14698569923) (lf 14698569923)) (lf 3227907) (lf 1116998270033264704))) (node (node (node (lf 112710479126669) (lf 1053928081825677340) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 963882476215304250) (lf 16040583343) (lf 16040583343)) (node (lf 14967038159) (lf 792723699068698660) (lf 14967038159) (lf 14967038159)) (lf 3359063)) (node (node (lf 10537312389) (lf 954868679756480552) (lf 10537312389) (lf 10537312389)) (node (lf 434221) (lf 9150566961834990714964) (lf 434221) (lf 434221)) (lf 131407411962059) (lf 963856091224653852)) (node (node (lf 6375596055) (lf 9150548925446248644652) (lf 6375596055) (lf 6375596055)) (node (lf 182524098199564) (lf 1103472078994309146) (lf 182524098199564) (lf 182524098199564)) (lf 2023651) (lf 864791188308672519)) (node (node (lf 1368103) (lf 1008926169741606964) (lf 1368103) (lf 1368103)) (node (lf 52232775721031) (lf 747680004065902600) (lf 52232775721031) (lf 52232775721031)) (lf 3162383) (lf 1080981567373705302)))) (node (node (node (node (lf 1335435) (lf 864776894657396764) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1117024657037197364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1549304248486510676) (lf 909823886718533640) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3359011)) (node (node (lf 1695883) (lf 9150548916650155622428) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1026940568519524410) (lf 3959873587) (lf 3959873587)) (node (lf 15504023779) (lf 855785095679164458) (lf 15504023779) (lf 15504023779)) (lf 3408231)) (node (node (lf 101165808402580) (lf 954857684640104492) (lf 101165808402580) (lf 101165808402580)) (node (lf 869299194036617376) (lf 8855464095949909688410) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129856929895) (lf 94567328596012)) (node (node (lf 106113677910173) (lf 1116992771199516724) (lf 106113677910173) (lf 106113677910173)) (node (lf 16174932173) (lf 1103478676869480486) (lf 16174932173) (lf 16174932173)) (lf 2023655) (lf 112159246352442))) (node (node (node (lf 11074183301) (lf 864776894657495068) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 7896161326730020814902) (lf 97318390292621) (lf 97318390292621)) (node (lf 999919527894007962) (lf 7010483406417541988374) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522869)) (node (node (lf 11879456909) (lf 1008900880973791272) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 1117024657037197370) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15906676901) (lf 3506547)) (node (node (lf 18143888236565) (lf 954857684640153644) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 16442245128) (lf 55531042021381) (lf 55531042021381)) (lf 16040943791) (lf 116557292929076)) (node (node (lf 2885984291) (lf 1008911876090232884) (lf 2885984291) (lf 2885984291)) (node (lf 5704933443) (lf 134701986136112) (lf 5704933443) (lf 5704933443)) (lf 16577847519) (lf 128652189450298))) (node (node (node (lf 352267) (lf 8264961085922410414108) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 9150620988537844842550) (lf 3154468903) (lf 3154468903)) (node (lf 123710025195735) (lf 909811793030365210) (lf 123710025195735) (lf 123710025195735)) (lf 3293511)) (node (node (lf 12013756563) (lf 105557411708968) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 8486484164185122619456) (lf 4228341787) (lf 4228341787)) (lf 1974501) (lf 85765396856839)) (node (node (lf 990879889489084564) (lf 8855301941074556616748) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206375243971) (lf 134700107087892) (lf 129206375243971) (lf 129206375243971)) (lf 1974449) (lf 128649974415367)) (node (node (lf 29140078370853) (lf 1026937269984591924) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933972369477) (lf 134706147213380) (lf 48933972369477) (lf 48933972369477)) (lf 3449251) (lf 981901276059746388))) (node (node (node (lf 6346382602072256233604) (lf 7822284264148849655836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 1053954470104891450) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690018337) (lf 101166076330020) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 1237015) (lf 1008922871206674472) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 8855473099850629562452) (lf 35738356244535) (lf 35738356244535)) (lf 1071986469458690218) (lf 1116978478555529244)) (node (node (lf 12819112095) (lf 8486511174787770613804) (lf 12819112095) (lf 12819112095)) (node (lf 13758980237) (lf 134702523744288) (lf 13758980237) (lf 13758980237)) (lf 1859763) (lf 963870384875814966)) (node (node (lf 100617059360931) (lf 1080983764853276724) (lf 100617059360931) (lf 100617059360931)) (node (lf 47834326425623) (lf 792721498568917000) (lf 47834326425623) (lf 47834326425623)) (lf 3178773) (lf 1035947770123173978))))))
set_option maxRecDepth 524288 in
private def p23144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x141c6c5c52b0a01358e1358d629abf01346af4d8984c201526c3c18d061d361628885bc9b0709a40c68d5a99af063466b4d81894e140a6bfc3c90bc935f6195834a9af714b40564d7981a204426b8c189009a35c26bbc5f30c31335e13b8cd69aeb128428145f58c0617d26b9c5070a0535a6308812c8bb318342ec4d458182056c1c080809a8716142de4d3387c603ba36bc6d7061d181630285d8849309242de46d784ee171a36ac0ab061d1b4e1c180828da316842e346c98a1a0932360c495197d1afe28585bc8d7b1a0c21246ab80de1aac2fa46b99a86014235ac1590b791ab62d084670b8d1aae2f5805085a308bc6b442cb859615ec16840038096000a352c05b1a651a8602d8d4480a301140284057808a015a095c05d025501ce02d8072843f017c10f412d80ba04b21a7c04b069d0d36025834c80df016c037434b80960d2a1a8c04b06a107ee02481fa83fb01240fe4103808e040a082c04702090d5e030835680e3016c038435980c20d6234bc6c90d791a4636486a08cf31b2433c46458d921912315c6c90c5519f636486968ccf1b5433345d78d82175a331c6c10cf9180e36086028bef1b442fb45d18da21742328c6d10cc518fe328863e8d1f1a4434746758d2219d2335c6910cd51a8e35a86aa8d3b1ad435146698d6a19a234cc6b50d31177636b85dc83871b5c0e146818dae1a9233fc6d70d39193e32786808cab193c32a46538d5a19fa30ec6ad0c39175636985d48c3f1b4c329456d8d7e15b22eec6b90ad9070e30f81c28013177400445d98bb200222ebc5d7001117562ea80088ba317440044d6f82d235ba670c06719c10da603483688107018c0414201809e08021b5c06906d50dbe034836e8413013c1044205809e0812101c04f0405081e0278206845b019c116422580ce0892113c067044d330e0338cc28457019c1154111809a0442040c063010101fe031807e810b018c04244c18b0e13021f9c58907e50fbe2c483ee87d716241f543f18b120fc22dac5850b6904d6032813482670194099413980ca04e2659c04f196535c613b882a9adf0174066813f025535b625480269ad714641264d6984b602ec189828699a712346694d678a561732308c6d10c21359602d80b5047600cc0374d638aae0a526b0c1e5197d35560e28275009e35526afc17d0159357608380e2998b019c6624d5b818e35661c880ac8c0b1ab43024d57862606526aac4d30405354e05680bf018605926a8c6570bcd199632c86d30cc9353e033826501590db6034836c9a9b02fc6a5c04f04ce02b26a4c1b70649351e1d480ac9a8b00a40394d438bd618c22fec3af0159023e2fe808e9a83034407e45f78bee023a35dc6d50d7615b269fc5eb0c65014e02280528c9b1ab43264d3d812a029c6924d3b8c161852688c009011e34442ea4d1380ce344a69cc1c7049d198632786609a6f00f41208d35838e07ba2fcc5f9011d34ce02280b100de014c698c5eb0be934be1e18459084d1ace02786b2843b017c10e4d2d85e20ba44d84d279a4e26c2695c2ed136134a6175894a9a4f0ba44e24a6f85d60bc4537464b8daa192a692c55f053121de17588768ba7018c05f82430ba518b635a862c8d67099c3594d2399ba120a342c6d50d0934860d884909a3f120c66e85ae8d8f1b24363466f8daa19ba68ec8ef05d6235a682c1b10649180630086d30bd120ae1c980ac8c5f0bac41546258da218ba311c18d0159188636086228bf7186c2f5c6c10bd517ce36985f28bb715b468286928ba700f403f41c180920702001c6210c4a174c2ed85e70cbe000a02ac5fb011d000e00180548cb71b0432d41c1838207ea68dc069071e02b2305c6c10c1518d62ed86348007000c1a646078da2181a68cc0511a07023c68185e69a2f09cc02782c10401342e68586209a2b1b4431046138da6184a689c1c70459195e36886569a231b4c2fc4d0f817606540478d030c2d04de03281369a1b181c685c6d10bcd342630c8d078da61802682c6d70d7107d603381f48d4f176c31242298daa1a9a0fac26f045107c60f8801103e904ee03280d90275340e36885f69a03013c13986b3838a08022f0c5e10d65177e36385df0d62152267fc013004a07ba67ec0650275192629885c88bcb162422783ea83a3179432441cf839e07442c14ce588a633922f1c3e70cea16bc2f186cc99f716342d54cf98d8a18e636a863899ef03140dd42d78b3a161416b85b499eb251c175892699e7072c01346418dae1902678c0f902bd0fb62c483c908a203e41f64cef85e2249a676c3bd07cd33ae14d81f905711af635e856c8ce31b243384ce98b321722341c6d70d0519de36b867699cf0a4c14680ac99cb06b403b816099c715c46634ce184de089266fc5ab0902337636386c90d19336e1dd83e499b31974306c6ad0c19072e0e481cb0b05335e1cc80ac99ab035c1ed4cd3872233460c0847a999f14642de44118b0a16642da440b882215e42054ccd891216f2665c519199315cc663c4530b7933161388228998707341124cc186aa13ba65fc5ad096a32f636286958daa1a52587c35508512bee1d083b301592bc65788afb082e2c3a578c41908362bc265dc5910b5d32e665b82e905ea21e265bc88d05de29c265ac3cd079e009a659c1cd04da0822658c45907861092657c1f90425) (q (ReplayFast.packedGroup 6 0x125c259480f8b460c142e545658aca1a6425a85610ad216b467c82ae8acb18ec36582af0aca16b2405c17f1c5d1f0e2dd87bf82c2057c01d80828f6f0d841c247978cd61a6a3c9c4a1044213fa3c6c4971c0a13aa3bac51f093213aa398c51900fa093a389c06900ce3602387c27b0a95153631f854d0b6a16642a6c09d003e08042a687190d9e18fc04f806900c6019c2728d750a2e1514127825104f6076438987930e1e202c40981f90e53320c64984e919311c4e04e801f04021ca440787970e26205c0fc851f19311ca63c685ad0d9618b417587290eba32bc38147078cfa1ac22a6c7190d9e1f0c31f806900c6019c39887750496094413d850d0a2e1c1c3df87b7092e079425a8c7d18e61a5427486af0a991dd63ba87310536076472e87cb0b2216b417c86c50dde18e438f80e5055d397672e84e10f6d3976006801f095e07ca38fc06300ca06a40ae47198e32397438f46498b3e1922736c06900ca111c21d4e6b8552160a38cc2ed0e3139a61e484670b421032733c1b7064d397e28e85cc8f3b141c3ce456d8ada394e33a83e49b17143c2de47a786aa32c239ec4411b1518fe16d87a71cbe18fc39e871985d61c6239ec73d194a394c13d8e658b2238062d68e010d95398e031800d00ce007c0f982509ca71b3c1758768994b018c033824f0496145c3e646cf80c6019c14887d68c7f0b6c3d387751cbe1c7c31f8e530ddd18fe65281d91cc60394398829b055e18fc3678e5a9cc7018c033806502ba058c18e8e618b76093a72fc2ed1cb934c603180651a61397617b87309cb716442d64e598b4a103a6fac4491be91e362c8858d0f19395e24b84b49b1701a40328463087534c622681b102c133961aa8424995307940fc8c428f4f1e9c3e54ca580c6019c032824b04a20c74650c5bb02c1327e07f82ba98bf17842a44c5b80c60034033801f0b7a31666e182508faf144c12747cd801a007c0f941d183a216b23cec06900ce362a372c5910dc91d0e0db866c8dcb0aec2d781d183a21b3a350c3bd07ce19d43668cba8cdb119c2484015802a1e7417782eb0dc90bfe01480531a621a8200ac79d003a026c0888e570fae0bfc3e687d7003a026c08883ed0f3a027c04e801500c6019418781a919ca1e140ae816101ca111c336873d85d61ca2336c06900ce0a7c2c882eb0e861cf43a9874f077a106c1f3866d0bba316424985030ec93166034806700ca0d5465282e318bd0bfe17f87d583520c8a3e6c06300ca16ec0b0811302c50bfe62d83ed00ce01943c282ff193e0b8c62c478580c6019422681ab02c10bfe3c2841b0f9a0bfc3be47858faa0bfc3c24c5b80ce019462d8ca105ca32a272bc06300ca045c08a815c8faf007404d81110f3a395c0d481171caa0ba43eb4e57803a026c088806300ca057408a8e550f4f0bac3b7479d803a026c088879d022a1e9c72a87ca8f4f394c377801d01361e7408980e502220fb43d3877500c601942c88161088e11343d787b3077a106c2f1479d9ca61bbc031806502ba06a43ce82f10e6139562cd85b49ca70be43984e5184da07341014e4d84ce3932727c1d303aa160a726c1c50405392e06383b69c9306140994e47818639160bf80ac9c87030c720c181015938fe0e382249c7b05fc134831b061d38ee24b8cbe9c730ef42134e37897638d665e85ac9c6701342054e318bc21b2a15fc5050a160da215bc2b70aca0afa699c0371a6538be033826f015938b613982008c030f8c029860101dd0e0e1c180830a260eda245c48b02b206ea69dc0df19f904ae0b8812b1a76040a715c28f0a3201e41274e2984ae06fc118821e9c4f060c06c81109c4b0614137830e9c47091c710c0bf0105387e229807d02c938766c183269c0f06dc2248e069c37125425a4e19877610541f34e178cfe1a4a6d7cdaf0921385622485bc9c2711241f54e1187a210e2707c3cb07d5383628385bc9c1703041db4e0985b616d2703c491064e360c1914e05896619f43544e038a1a16f2700c5e10aa137fe06080829bf3110c6fc4dfd8cde1a54259856707c937ee2c385bc9bf30f2c1f84df787920fba6fac3c907e137ce25084fc9be306c41914def888a0d8421b4ded8d1612026f5c6c50b5d37a625284a3004d379e20d83e701ca05946f2c18f090d378e1e5843689df018402f84ee835f14d405641a1835e06840564de181f20fc2279c54509e616f23ddc29106491d6e3ad82eb0f75089e0e382269bbf018402d83769bbb018402f8dd49bb71b1c3544dd99a5e375e34386c70b5d375624b84f09ba70ef42144dd180c602f40564dcf801e07ba672c45319ca02b46e6c06302c1372e222843c9aef06546bb806e9b9300fc0f94dc7869a35440284d59830203146ac4dc5829201ba6e1c58703e5370625384fc9b7f11340b24dbd805e0d346a880529b7709ac2ac83930a8936e623783d1086d36de0c180d9026536d628c83849b6716842e44db180de35dc0cb4daf81a605ec0a781329aeb14246ba4dad826604dc07084369adb12ac6b64dab889e36a62c485bc9b4f018c0b14da588a216f21c0c38102b202026d1c269062e3492369c2470da5368634b86870849367e29985c69b3b09ac2e44d25818e34926cdc04d031202b26ccc5a108ce172a6cbc0531b2b34c40384d938abe0eda6c8c50b0a05363e29e85c69b1b) (ReplayFast.packedGroup 6 0x24a27e0c1a902c93efe1c7836c92c30bc44b04fbd85ee20c27dacfb5137d3eee14d8ea692f30bdc4bc4fb9867a37f27cbc1e1197d19ce19e8f970ce60f924b0c2f712c13ede179892e9f6b0bcc4924fb3937a0bcc4914fb185e22b6a480c1df12013ebe17d883a9f5b0bcc4db4fab8cfe1b0a7d4c4950b1a32fa7d3c29b0b2a17727d2c58d13313e8e20d8a049f43261417b8a1c9f3f0bc4425495985ee25627cec2f313893e6e2cc85c6905b0bdc4164f99904e0bcc41f4f978d32204a7cac58d0b590cd619983349617105c20d8b0a9f230bd47c8495385e20bdc4a94f9385f624aa4aec2f712b93e4617d891a9f1f00f40404f8d84f609327c5c41b10bd3e2617888489f0f0be44df4f85818202027c1c9e705f2225a7c0c2f111113dfe42082f5136d3df617c88929ef70e3c1b54f7983ca207a7bbcb21082a2c4a7bac33d19b53dce20b88989ee30ef47654f6f8aaa171a7b6cf6d0ddb0be417586ec9edb1b8c177872e9ed716842c14f698b4a1352538c2eb14e13d9e132822c9ecb06c472e4ded8d0a37b2797c2eb1e5d3d8e4d58f6185d226fa7afc2eb15213d7617882eb14d129ce1758a729eb70bc47acc2eb14cd3d5e4d482e913792a8e1758aa29eab06a41924add85e22b727a9c29b055d3d461e980269e9f0bc45654de78836379c2d84f4d833a02b26f3c4530d8a1b34337868f1bcd3d2e2d284089d9712642c68eca9e9319d434d4f478b3e13527a2c84d05ea270a7a1c10d08153d060c18f3f81b204d279ec56b07cd22c617c88b0915f0be44574f3b8d8a16c26edcddb0ee93ce611486af0a913c4624b8ee49117222c7884f379bfa1b1279ac2f9110d3cce00981f29e63167c2724f2f85e229ca796c1e50ac935e66bc81229e570bac55e4f298032028c1164f27851e094a792cf211e470bac1788a629e43269478fc2e9137133762438cdd0b613c7634b86a909e13bce43b8ef29e37214417a89c69e3307b42604f1782f602b26edcddb19f53be64338ef89e2b0bbc41f4f1393820bd4425487f9e260be4178887e9e27210c17a89b89e23213c17a89c49e1f0734136822c9e1b0bac54d4f0b93660bbc4284f09812e0254116802102653c1e2cc85ca9e0b3c0c438c2f905d621c2781c9ab05de2122780ceff10d70bac17c886a9dff210c17789a48deb1bd417c873e90ef0be443b486785e20be4175886691170bc417c888a9dfb13542724efb935a0bbc4254ef99dea3bc277bc41b082a27d277ac2f505d220f2779c9b105de213a778c83f05de268272ec44d1cb936c60598db09d6b02ec75a4c598b6e3162739c1871ce539d602d8e7480e702dc0cb4033806601ca3dbc4450f6d0e0e0608382891706042454e4784d2391a095c0cf025537160188dc48d4b00a43524ecd84ce3b326f9c1871d751e4e28687928da703043694381817a0e02688c5091be510ce0c3843289a313446884e5585b639526a2c03b1a89330e1368cc2800713240014eef873209c40564c799dde301c1078c789ddf082c1068c1e9bc30f2c6f04eed85e20bac3cd4eeb84f60c92403c1b709211c8e40387210a121c8a403c5170a1a201a774c6a91dcf1b1c2d64ee583ca12d26ebc58f1bae32c2335c66b0d6d3b8e1828e769dc3078470d4edf84ce081a76ec021001e07ca76dc3691ae90afe15f84fe9c63154471885b09db302e40014ed786560d3a6bccd790249001e06080848007001c0014ed58b420f4423884089c2311c47084ed3807e03f2768c66f07cd1aae01486aa886703842194ecf94262ae61758ab88d5702c43554eb3830a0b0c06c811119fa0f4473985a10811321e643820f1d653b3626982069a2315dc2b8857d039e099c1014c7d80ba033c0b88d108fdf163424a8c7d0b591f863f787e108321f6a3f7c41b082e1fba765cea50b593b2622981649d6b052475a4ec7889e0fc2762c5730ade104a761c5150b0e3b0622585bc9d7f19bc34584868d4f1a9c0fd4e4980e204f47244ebd884611ea75dc435026935de0598d769d73028c04982949bcb01346f2811c9d6f05dc20081029d6b08ec0374eb3841a31da2fac031016617d2039c23b00e53ac636585b09d5f163c2d74ead8326121a12fc2f90ded070612f81c09d57144c2de4ea98a6e17223e3c2eb0f8d3a9e2d58ea58bba1b0a10ac63b0c5a0852751c76b1d430be437f4c5182d631422fac1490be93a7e1b084fc9d3b348c2d84dc7814a006c6e34e9b865e0d5a74cc4430b7917d603885f501dd371e288850706d5001e00380011b8d3a5e24a84b28ef70a4419347098ef61c2274ac1f31d27145c2de4e9185363a1a621c3fb188536f61958dbc9d1f013c6088c8798da08446434e8d8bca0eda745c20b041a3082744cd3f05113a1e24a8e1b0b2a176a742c04d0792103a3bdc7e503f21dea741c2db08213a063fa877f03f21c2a3d8c4470b791d463d882eb0ea11e66175879898eb083c1068c749cff013c02683050595000e00181fa9cfb111c0b24e7b88a20faa046c34d011a07ea73cc4a70a0939de2d185c89ceb097405a8054886710cc67e4e7388e233f219ac3350b0539c6222835b1b7139be17889b29cd338cc57d4e5d82c236fc702c0d319f937d61cb84f7066a0daa6c0cdf50cda044c7344cf98d461a22657c04d036e047263ec6c50d2a12ca639c59f0b8d205e2b482ae9027))) (q (ReplayFast.packedGroup 6 0x162c02785af0d86190433b8101080a010c60b85bf0b86306460784c505661772080c56b07fe0af2021c58b0b3a1d442d087450832167c3ac85a30e4a16bc3618677068e1b64021840502023274150873e993b16843a2859d0ea2106465480a50142013c64e8e0f08f50a8620c86c50d861b34337868f19b6120c01780b700a6179c2e882a1093a1772654c5a30e4a167c3ac8c6d83f21c022cec59d0b321daa388c0b7032a16ce2fd80528b3b1c443e385a10b3a028400b800b05b635e485485b28e231664388480d83f2326a388c711009a048407c8ea08e231c442d087f9001600646548e8d09b6137c406880903e6079463681f9215931b60278c6d07f631c2856c2d50f293a362bc80a501263a32654c579014a024c2d187950bca0edc027804d0016006426d84df101a20240f98ca8a157106c68f50a9835203f2853c5a1009a0f44852c47108253b9e773854aa14713b40ec8219049942862d484af09c9200e1fa87e10fd610544014eb580623ad2294c5070a5136d603e8db4a13f146478c47b78a2a130205ac2f11de900ce05a80328917142c3db40bd817a122a6e2c0b31b8904c622381309c1f110c7074d818892360284ec59d05b216d2000c051000207ea84dc28f051602b284cc5990b8e09dc78350978b3e150c2e45095889a3bca849cdbb0b99424628e8548a11f031441541b98372422a0d7c533035d0d6e1ad8436a11b422c2e485cb06460c84721c26b1c85422e1848307015942260dc8324a10f094c128828b04593c9e03a8f26870b018c0348384a10b0194034843ca107005409146138c2617a283fc3cb079e33f263fc4a520fd1aae6118c7f0d56083464a4d5d81e63572840c2e9123114a629484fea0ff143c2605061a0c224ea83ec2eb14c9414617882e905e62462098c13120a141ee132826b09fd41e61328224a0ef061467e4dcf8042373a83ac38f06d141ce1b784a30981251617b8944a0e328041758aa6a0df032c081506d8522094a835c291049a0c94834c26f0459419e176892486670ccc1b44f51809a062406e8f51022137862288de0994f308c653820f19292c260a8815302492bde2c387b0875b0eb45848af698eb04bc21c4c038056014a539ca73180631d4635506593720bac531506393ba0bac544506185d6246a152c2a520c125161758944a0bb0f4482c4a73a0ba29ca830c2a7004d417e2b183e4a0bb08441058c0c833b04bc0ce815e91bf237c17482f11191237e46f88caa0b705940b1819d19f91aae61186ab18553d362c082cc9837106c51245b38b66166c088812094e7321463a8c1a9393272417882e91369272653989c881ab035406b858281c303842c141a7834e3d326dac4531b69416622384368e0b0bac38247b985d61ee2592c91303f22c9282bc5872085415603a8160a0a7068405680751cb941461ec8438a09f0bac55f504d85d623ca46fc2eb11bd412e26385dca09307e44c4504785e22b1a822c50d208711342de504180ea0a3c127503f86fa16f281ec21906a613c27f0c49709d53bae17e8eea92bf3f844af503b8bb6386a81cc46b0b990eb61de83c315e50e761d6839d015940de20c8aee917f0bdc45f50358b223e5e24b8f969d633ac425a503387763eea4b4c419083625a26ecc4191bb140c62c78591148d3ac634c8eb0a05f08c42764235846a13b265eccbd0b6140b617b89349f7716447dd502b877619ca814c5ab197b32f472b50278a6a339c7dacfd101591af635e869292f325e44fb495792ae3ed2812c29b0b2e1a5a811c12702bd40861e382a30d75407e34a8e56a03b10547ba4fe185e23f824afc95f138d13b624b84ec92bf0bdc4af501b8e0e154280cc27119d1405e24c85950a3e40560fc84caa027045408b815ea0230e5423d4d478736351a67cccf909d53e4601283da99df0d541ba495999de25644e0495d92ba3e42677c2f319dd37662c78dd89dd316347748774a01f1a1c34486c70d4616b42b084eca01b02ac1389008a0170a0c71850099b6611ec2e64ff99ff21202803c59f0b91401605483b6a0070f4c7b5433787a60cda800c39506d93ffe13e854a9ffb341c32c4ffb816617cc6e24ff98d1e1ada7fbc39506d53fd6365869d09953fce22b84809fe314742e3460585460a8430280ec9fdf06fc2eb863104393fae22b85ca9f6f0ef4587496192c23eda4a9c9531fd53a962c684991d4a33ea7cecf9d13cd3fb614d859105713fae48f82f3137137b669784591bd93fa61b68395072e3e6a7d6cfad12393f9e24c851f09d93f962c8858f13213f8e49082f313753f8649682f3138d3f7e13280bf05293f761cc8cd09fb70f247b54da780ca369a7ecc0ab01320a527ebc3551fa53f561cc85c89a1302ac23d40ef81de34240cb4d8b8b0e362a4c3c2f7130d3f4e22c8ded19613e4e2288f929fa306b41924fc181f23f02773cee70d61255e17b82f112ad10a609384289f9f14546634fcd81ca15924aec2f112b93e4e07c83f2906b20d47c9884e92fb0bdc4be4fcb85ee25fa7dbcfb713913f260f481e5118d256e17b895a9f8f32f42d545a58b4a160a7e2c03f07e13e7617b8970920307a44804f99892e358447b4e359c6a204a7c8cf9d1255394e729869a96130eec584482d905a3e447cc482d85e20be4416483585ee0be441a495185e225427e1c9c305e6) (q (ReplayFast.packedGroup 6 0x155e072811d024a155c4b6896f0b120bac512496f8b120434869496d8b122764086898e8aaf0394092811d009a03fc2b785850b1215cc15882dd002a155c4ec89e7021610242c885ad0d8619044b783250ade25b42e4496f8b1216144f3859105fa0aec14f89a48aaf155c2c285891ebd25b61358d5a8aaf0a6c072811d01fe16442d686cb0d86178432082bd05760bf42ab49019202161c2c4896d117524062c385891201155e1588125023a16e42b785890ae60be417b85570812389c809888e8aaf161409282b105ba0c940fb811d002a01340c585571aa616243dd88bb03f225ba6a9c5870b0a139244ac5870b0a339c272455784f615c42b7858909aa14741cc826b0aae152c6a98894a1a70b5482348ad864a0b72234c3b3076222b423450d1816e014a456c5870ae2161427288ad064a352c1358f68915b161c2b8856f0b0a22b41398efc95df161c2c488fd15de07944ec50cf8cae19ea4b6c1e512d943360f0891ea11f161c2c48af911fe07944ee4fb5a1363ed26a8cd510c9939a61568fa88bb7176c25948ad99ae09dc73446a79b321ab433683070612423a32fc65f037a096435341fb837a09640fd48938b0e161444988aca19727ac5ecc2f115a52bce2c28af29137161c44d89ec965b16dc2b884ff0b0a2ecc5d18bd917ae2f7c27484c916592bce4fa85850b122bcc074889e914f11dc6cf46e5a19215bc2b986e48ff31f843fc4469a19216e4248846915f5224e2c385891126106c45350c98ade15cc026840e913703a444d50c791a603a441150c5873210226a9c5b91aa5131601b84c495db16e42b9809f210a11ea44cc589113227ac0748aeca187162456389bb01d22202860c3fb07f22f8a85fc50d094e13fa80ac595202942f628f8548a177129c29b84fea173034c6f950b7831a11ea85ac3531b811a8e13d86a29b4b16246d250b3989613526fecdfd1bd542c60128200a15f14dc77150ad8a2e094a721c3991c8542a680d84baa147168423c85caa0970e641ca8dc0856707e41594feb838a37227a6c3c90b4f169c086840e9d33162474c4d839f36360c6744ed98b1e116466f40ef819605ac0774ea1928e24640f288b68d7b0ef424b833d09660d5435e4e8d87863392294c4a70a513a261bf803b1bfd3a061e483ea9c9b16e40af4e0b8af23d32001c38b0005371e2a283990b9536a6138822c96eb422c2e54b49818a12425a3cb4916ea05245a34b49828a04fc5a4445f83160db41b5845f004604426cbc91511b607a446341df83be07845094d3f805201ba68cc0cf0205336e2248da88e2305ac3884ca99a7e0a1a61cc16d187132761fd841c99370cbc1c3834c98db00a402940dd81ba04424a6c2eb1299312e0e6826d040113462688e4d098130661c68480880714242014c17808e012415e4c0f8a2609322ecc2bd0fca011c2ec480d8882118c21c47ff84ea081a230c461071e10da3fac27b0aa11fce05c8e8900a1120e22c84828fcb0ae415e817502051f6e2238d428f9f16842e384710f730e541b447998a16350a383c5490e0e12ca296c38f0a5a13f2311c3af0c451d661b384368d47125c34c86a3214612d239acf3909d51c361bf8e0a8e17096476c47098d2a19bc25d82ad07d11b966ac84088db705ec09940098cc2002236cc15302691b060228d18840b073c10246138056033409f80b7025a184c0294677871235f2326c387065e0d2a300c3731b2d167623f816f00e5133e06c8df2898f00ac30044c586560f8c1a1440781820e3c1bf808100260da2201c4a109fd0ffe29584fe8237013408d43fd831e0c6c7f5848286fb05b4388434781720142198c7c70ed5098e17882f90f9e06a437b40438086097e12f87990e69097e17882e90e59010e13180430b4216743a884190af21f8473d825e853b13ec1b5411b835203e408d426384c61d4414e859c86070bdc17c86da85430bac17c86ea853b162c66f426380861d442ce85a104c60a742cf87b90b46100420c82a105d61dc2150c04f101a1c1214ec5a30b3e162c3fa877f05360a742d786c50d961b0c337869d0c820a843ed877f0fea05dc22b8e8105720bf42e6851d099e132c1c4856706620f9c1a58cd920dd0a867c9825e853b162c2bc80a501261f842f283b709be1c2c3f981e50d81098e021859d0b42162c2cf85a304c61dfc14d8e8103a20af2131c5a30b3e115c02187510b3a162c20c845d08b2116c14e878b0ffe0a6c75786e50d86190415e826307760a843f242638622098c33b84070bba0cc41a6865d0c9a0bac181429d8ea2167420c80430b160d1c2d786c30c8219dc203829d05360af42638fba853b162c20c85af0d8619dc203804f009a0a74626858b20950a762d1829d0ee10d1e3a884590b46167c22b804f009a0eec1fe8c4b068e0a843844347809a013c62585a30f0207e438642a18ade15e4052801b088610dc2de82a106fa0daa150cdc7014a024c1b083b6808716843a287510086167422b84190b1616bc36586c30d3a19041508ca90b461c942cf87590b160af415b856905fa173428e84ca8543162c2cf87590b461c9422b840118da10642d786c30c821b2c34e82a105fa1cb4159c29f05710a862e6851d099d010e2ce87510b421d1420c804f1952010c64d41018776100a021c7510b42167465485a30e4a167c3ac87450832) (ReplayFast.packedGroup 6 0x15dc166462584ee3912180c0d30db10a5e1358559052d0a2620c841b158d087602f8045005a084411881bf00a2179c2f786250c6a38a410e8289050e0c0429085f68513095c144426584ca32a2359cc4b0d6609420e7c1cf04050a2611882889a971284260482b818e20aa69bc5c70aee13f2685c20f068d20ae135882a99f3393c1164cf7830e172a082ccd90209331e2008350995308f414a4c758312044262cc16d04b617da0fecd0b03f92f66138839709f60dac012822c97af10d467e4b7380ea05925a3c0ad0722367a590cae108362b2a584c93b05da0bcc4d044cd892a1332579c44718e924ee17882f705d624ea577c3fb00050bfe05882fe95cf235417588ec9203000c085c5850b12042c48084150832279a480c10b0b0a2404847410b8b0e1614085908f082e2c840f289128217161c2c28589082a1064085496f87f60fdc5b9496d96de2f845af90c1000524262c282dd1675240620b8a0a800b00141a541a5834a12422d2c3c90b491fc604e809100c6019c14c824e8fc701a40338d728fbb1f7420b841b0fe11f763ee84190fc5226e1dd841707cd226628a844f070922561aa8cf908490076031801d001a019407e811902c11c4e286871291271464663482380d2019c73c47d780c6019c3eb48218282065a21fc3d1087d085610a82ae9027009401182a88e8f127c859474384a2094c7948d4e8dcb20fc772881e8cd73f1c40945d3835203e470f45578a2e37ea237c06700d235d2234c5171e31119612880bf01010df625281eb0f6d0de623886d086bb161c3a142bb867a204a0fbc477002a422a084c35d09f903c66258f68802b007c033800d00c6316438c4003821216142c4800301e207dc4ec4003802a15bc2b9840f0212000c15d83790352226420d8af286f3000c15d85850cd6042420d90ca8577162417c888f0352411a0e8c0b900a503c60e880158006045c1bc800301e206a408b8b3b0056161c2c482bb021a0054372837d03e22e3448088cd219a277a1bec255062208bc1458321177609cc05c8ba100a6083c65442bb8b12276417c888e81e3000c08b8b3b02fa04242c382bb021a03140dd8bc707c62bbc0788b8d016202e40f88b5104862eea15dc003022e05f42c382bb02223b745c6837915dd0aee00a82bb0006045c59d837d02fa161c2b8856f0b0a1b940558bc701e202c405c8b511776157c1358d4d1df903c609e8003022e2cec01584c700a603342f48b791a0e2c240788b5105ee1a921bec003022e0de61f18bc68577000c0be810919ed042e57e81e5120904260848003035606dc43341098212042c0e8c56f0ae6103a085c003035606dc4dd82f5108904260018117036e06ac2c48bc707c621fa001c0e50b721614092811d009a155c1f181090006042c248818b05760b7400a84690b7212441c8858713da233c0f089212136074215dc5b90922062c02685870ae215bc2c2810d05aa0b144f689f5119e1d1c4dd83b115f627cc14187ef13de13541358bbc821704242ab80e5023a1614085810d03ef3bdc4f5410b8aae042400181f70b0a0764072811d009a04942b785b70ae60b7400a82bb02163bda15dc04d0ade16dc2b989eb0217042c204839121360c9412980c1211507de2c3858503ee106c50988db03c224ba0fbc58711a6280c0f08924800704242ab83e301ca049408e85870576000c0fb42bb8b0e161408682d513da3bdc46789bb13d60ec44f982832151000e072811d009a04942dc858505ba005400184910722062c84d804d03a30c942dc849107220ecc845400381ca04742c281250212155c1f18587000607445058a03132a164471b41d1827a039408e80150b0a049416e83e3009a15bc2b9841b1dee042c20481d1168e3cfc237909b1d660c920e8c58511b604f42c38b3d1722174c01e81f3177a071415d400387c6161400188490836214a001c0150b0a0b7407285b902ca393403a807b0006389a084c0e506f2074408442bb841e2e8a001c04d0b0e15bc2b9840917222e0459e8bd71a6e090c0f980b717660c945de81c504ae335c5d1800317bd07de0f88b9083a304747268e270ade15cc2048e2701b239ca084c3790212039408e80150b0a049416e8557009a208408581d108d203a40fb889303ca431a0fbc58508fa106c44981e5104907462c280e903a2106c175887a83a30a6c07480e5023a03fc092837d0b2207dc0e8882305760bf4232437d802a161416e804d0b721a9c45541f781ca0474085829b0b0a049416e8311002a03ac074804d01fe161c2b8856f0ae616440e882bb057a0bf40fb81f9064a11941be88a903e23da4862909a90430de4084855701d20f8c4108af3113616440f28e3686f30394092811d021a0b541bc82f121850de6072812505aa047408685570b0a0de420d866b85e22b621bcc0e5024a0b5408e810d0aae0f8c15685b902ca01ac5ec83a50b0e22544848ae715aa0ec458882830aa219ac1bc48958f2e0bc4560479786f21e5c25d41098aae03a4072811d024a16e40848e272026216a232c58505ba0c940858015009a16e42b88491018e11946ad8d4b04d63da444a4743848607c21becb3516f60df45c7410981ca0494074858505ba0474084874288d316e4248839108d1000e10780028e8716e42b785850ae61d0c4b68e4d1ce610224b6cf8b10c9)))) (q (q (ReplayFast.packedGroup 6 0x266a72ace7d0275199657686650c9938762d184630b95384620d8cec9bfb14dc6e04de39a96049a6cfc499202934fe0ec8e449a6f0b7408f4d27872e0da2691c063049504860058017024133ee67d861a9a330ccc207412181fa048267dc60b133533ce14c824a94f733cc4d64a7594ea106c53d487d85f221f20c9ca031096064c4e04cf385d22702206c3d108e238442d08db7081933c6295837899bb15ec2ba858119f1331e78582eb05f221e206dc0db18e92a5e1758a9690db21b463ec9a705de2112436c2f905d621b207dc0f501f6009a410c16910411416253850498db031485f461382d2184a2cec02f0b39303e1c48cc68b4b16242d24b0988821182296c5070a59278e05389e295db0e1c74d497988fa25e211fc23f1fbd2b461178b08852f031c14b4a1d816231b250dc291181d285604d8aec8e1b0e3c386467787ee19da1ffc50707fd283e289906c940f110c6f149fd829e2b42453c5a1114d04ee0c1813a93e3144c8354047808e31f24f1c30720190676223819c93a707c40f981c71cc1271621a8e78936300fc6794821816620824cdc1711a311d960d1831e8ec708cc69f475f830a38ba113c27109f6089a363c273040d185e19e841b1bf90c5618a8cdc88bb3cdc2d84127824e349a22dc495203a3d244fb419588a233c2093c9c5024e281c3638a1b0eca27c420c858f0b561b34347848108b6117424386cb0bc20c443af87630a92154412e80bb0bee185c4d882ef032924ae192827b1dcd1d9669b8765024e281c20d8e548fb7161c27242b38b2a0aca3b2ce55024e281c2d886cb0d9a1784347848108ae1b1c50d85a12122171a3b0cd231d5d1b1e49586c70f7606a477946c79de624ac28987610eca1b1c4fe84470b7a15cc2b787db08ae41641c78b750b8e3c9c82088d7838e36a23edc1271256144c3ed8a1d160a278c4e989f11be2281a3bdc4731b3d1b1e4e989f111ae049c50384590902274c4f888d712561a343638305133606a43bd8cbb1c39274e0938a0709c628744e9841b1a6d274e495829109be283c77984e3143a144c26d8a1519f61b1434a8e1b03b2094c03e89d31f720fb44f14e559caa287270ec2db143938266978143090537c62c7895d8836337a46bc127140e10642718a1c911703ec1f7412792ba235c0938a1d1c12222a4aec1270b32287246bcdf112ba049c50e8585089a16f428c88d713a537c609389c59d062872427d09d0221051e70e8df0824f3bcc4e2845708c627f423389f10786163c49585ad0d8a1a142138127028e278c224846b08da1d843b28d27213606c4192816100ea422a0a3c3a513a6271423189fd08ce27c41e1858f08ae105c2d786c50cde1a146768d73084e283c0a38587109e113481185bd03624302811c3bd19da109c0729022a18316ec2db895d2182145c4e98fb9141d4306667895ca12b12547e3cfc70a9134862268d20864f1fd41934d2b892a40524e2d095092234ac0db89c4a17f0e4c3124d2ba12a12441888d2aa1670cf47ba8f49096542a6337889a91af145c50785131436137450a84950b32235c70489c50506154444586af1f261a544fb89e2900f1124403508f861639da69bc9e307da3bca695c1ab111524ae695892a8b9f11d469b843b086e06142bc85cea0c336b469bc5bb1a6d36b66d6843aa09f330c056847516e9330e2398d8e8a0b14dc6e085050a1a330a823c0db055140c66e78ed2a027320c1728c8c9f6309cc1044c6398c6172a7c5d0131f16105420882db1f620bc48404fb19f622552809d01308363e2a6a5c5091a95404e497894f85d6253a808c29f0d753f1e358869120293ec672a90609f17247c7c2c2eb127d3d0e20c90289e7f10647574f2988a2059278cc2eb11e13a7e8278a1e9baf0eec2c785e2958f05ac0cb45538aa616f203fc4a1158e14546a5848b007a090403f4d93a116428c0d74d7b89a61ffa6a1c59f08d631962a085c698c70c8c1908e430b911b5e2958ee2883b0e2423f83f70696433c20e46598b3e172a2fdc6d70b95022632c85e906960224029459d8b3a17ec8684c61819a131a5ffc0a9012a364a5fec1610076057a5fdc50d1a852c162898e98826b034c09a4adf80763e12568c0d302f604d254ec03b01012a4e2858e9e94ab10646eb4817902e29545ff820d18c92956108820b17f9205e6318bfb041e318225ac6950c72205c25a4a478a561722297c52f1af527de19e84b28fa316444bc8a510fa23b8c56f8ada92f31f442c785910b161ab42e48a47060a1ff654982e915a11f4652a87d10ffa16445288a9d060a0ba456d47fd94aa150c3e8854113ee1ff47d848a18a32094a3fec58f160a428c4bc87fd0ea23ed445082f913ed2b7e17889f68fa3150c2c887d10f061e0481884671b32102c0c48afa8fa31f4451cc4671e851f462a187d10b1e0ba454947d195be16442338d991472203c18687d30fa22bea51ccd990f061e0451c830915f52c1e5838a669d670c146cc4b0785de220a56fc58f15260bac4f44a558b1e16342c88a5516322c1c233880f15be0ba45504e4180d20e547204e79830e4042167c5790b020b3a739c29106411c1e24a87069c8b145c2604dfb85ee32a26b9c4171ee91c3e28690bf049a14743874d4d8ade16f249bc93705ee2652654c2ed13552b1e1b08d9080ff030403f46d98afe) (q (ReplayFast.packedGroup 6 0xf5c27e45fd80161e74295856f0ae2291c2e383ff0a5a063413785fc89ef224c2b7855f11421cc40e384f70ab708b46d4826f0b9113de00588930abe1f5c39885710ade14ac523852d0442188c2e3442980fa36d40b18353085110c6229879887fb146403e825087cb1784351854a814b363405283fe87b30d543c643d78aee291a198c2eb024d005e1aa833d0d7a005c3c6402180423e42181cfb91e750a862bc83330862363a131cb290d59097e19e870683df002c1eb8759004d066e22084630afa15dc21b84f7023505b62c18133801635b2090c00b08c61cf4594811b88c6171a07ec4450d7d029625487b8814711141b0850b1bde10ec66483d90265028618287d48127118c248404f8a6e31ca021c2c11895002e12f800b05b6002c80680430b69013619583428017002c380800b0e0900662408549002f115c7f8400b81fa028c00b8443214e156c08d825f05aa111c75184450ea21dfc32d85af0d9a1a3c24386f50b5e1b1433783bb1c320f9401b85af0d86190400580930102097c188804f00320be437386f305360bdc19e86f909b21bec0fc8fed057a05b43888d7717d900660a586e0802f03f408d825f05aa010c05187510032005c3b5873f0e4a1d2c20d8cbb0d8a1b34337868f1c2203946f2401b88b237c200cc0a50142024c2278e8508f6171c2aa83b6802f1f1c07e80a30b72046c12f82d5002e0484175879f05f2114c37540178086013400d80170032115c2058f3707b6066a090c25f01fa046c16a875102421e043ef859112b9048612f80a301fa0dc422a81a902360b54090875083370aa42c1849305d61e8c3b890330f510486026811d01ca0bac3d1877108361a8208dc0fd0086046c742825f009a3c5c0d48120823703f4198825f1cfe010c3a8877f023616bc366868f04be013c026812307fa329a08dc751009a106409182630e89028e07e875104be013c026800b003207bc2c482a10336010c0f98e851c6609ec08d8e7f02460c6c2de80a30b92157411782470a3a0c0c17c82630d56106437f419b89be0a842ab819a895b106476c42a183de162407e801b00320a8426d84df0dee383425646f784be010c74282d50b120294050801700320aa42c183cb08f63dba181c76b1fca3b9c3b342a181fa07bc2c480a501263e4c1db85bd0a320c0c15040a384be0c6c0518093052a358c2ae85bd0ade172232dc6f705f21d122adc8030ff107be0f786fd054107be12f81a9066203f405280a1002e002c0f790a7219233f42de838302c107be07e81ef1e2e1f8412f813d014a028c049871b0e5a16f417e855b064a0a5444983b683df002c00c865b03dd1cb612f8311009e01343c3872d18e23134634802d0e211e1e12f8c2518120c5c60a8c208e5b08341078c81062e31ea38dc04f001600646e18b43175208345cb47158a1a13fa07ec3b104be03f416a900c85430a84370465b801600646e18e948337028c049804f0016006414a81ef14e503f607e87950cb61b9c38a87870f2a1c940cd81e51f991c5622687910b0e16f428b85090e361e3c13e8fdf09b21e2a32dc0fd0cb6403416a825e8dfb0bbc17c872c8cb70be43924303827a0c0c17d8714833732bc12f419998622fcc1068c2e81fb097c0508093002e06dc07e83a508c633f40cc8587199a145c3e182a10ed61d9c732876704fa1c520ccc0fd0dfa171412f900d062e029400d8463036e0e941b4847d0622028c049804f001600640f9881709ca130c6298f47045a15c4666851b0496020409e87d90332186c32d8c9b18f231bc6448211182506660cd808703311f660278c871d1e30741058c048dfb03f43ec8eb90dfa17242b7859f199a145c27247d99a92097a37ec0fd04f63ae437e8c530a1a1f6c66646fd81fa16fc28e80a31b8e136407e846304be32bc07283a520d631543ec80f91d46164477386fc8fb320443f387eb0fb2200435e88088fcf16442d68ee70d8a1f9c85487f6902320547538810a0d7115c07ec25f1a42201c07e46fd8dfa0be43b3505584f63802806c25f009a06dc09140fd84be005c00580fd195d311e1068c469feb145c6d24c15809e08441058c149fbf163428f8ee69eff10643b048a180fa22827a1c08700a53436686899a9e2f01340914ea78b223b9a719c04f14e5364e7ca84951fe933761dd8ea698ab119c7194c53809e129c628c5371e8d31061088c14981f06b482a4837906e0be4496477f8b1e16443bf4b2b84de33724b9c353196125ae6c9908b1b6525a64b48973082e25aa58fc41b123d2c4666b8e4109f905de0328f16820b05dc2008105181d10c6218839506650d461c5835095d72cac5888b1f1d1a2baa61fc44907e530f607d83ee868b0f8c01b83449873163c7a143d787b20f5c0134907882e106c48348958932147c44a4b298b9631b42484b17807a07ca43ecf7f05e221f2429c2ef05d6214a581caf116522c5c20a8b02986f30dc0b48171187930de6288c36986b1434255822309fd05ce0b9817102d605d46294173986a05a40b98c3e986b30e461a4c3b98aa31040b48c3a98ab05c40b58c549e6f38cc3f0429d872e0a72777c0671ddd12de24a81e5096d3c2e25484ab01f518be17c82f70c5d0576079815c907321ec17688389d370e2c6de4e438b92390c2e54e559caa057273cc15d02ca111c83b4cd999b2) (ReplayFast.packedGroup 6 0x2b245698ae10776125c8088a68855b16447c982ad051224ec2d586c50452394c03e8acb15aa0eec6f342ad9f260a246ac85910b561b1433786951cae39bc15682eb14c616ac362866f07ae226c5604d2d88b2120256bcd2d15ad3ae617989209d470bd47c448859f0e2212732c29b1cc93a561288f6704a53a464338ef09d1f07e44e147f3841e1fca744c49920213a161788f129cff26941eb89a291eb0be47bc4617892e16441f688f51ac226fc4db8617137123d647b83d711e939be4dd89b71ae626e23fac7f5114136366c689c29ccb0a7c4d0480b88f2202a72acf351381394e81484971c8f07647214bed80ea02b2300c0b10c011d8e2d08bec8bfb106c2fe42c781621d8a06dc2c701b5087612b821c8c0300d43004c598176316222fc39508bd1c2e107870a9c870ff481e8db4912338ec093488f9122106c20c888e9c83407c3574e3385d62a3a717c2ed05ee26ca710c1ab089a34da706cdb308ee1cfa61ecc3d123e0bb44d24c3d85ee3e124adcc3d12b63f0a703c9ed05e22b526f5cf4f13bd37a66f28a71138d37961748e6e9ba32b841788a029ab3313453582eb1381353e1dd90110d8904be04a812e9a6f34dc713815e962311340d5815f1c4e0472524c2431c412906011836a8247048c5888c7491bb164446e41218b3e0482413cd591a9e209a51fca3f1492290251fc41b083228fa6e1c9950836263a6a7c2ed107927ae20d841713d520a617c8d4f105136fe84983248c470e841d9873f0c4611b484b86f29b6f0e441c985c69b5f282420d89e49497163c2c88a4a9b433d1417c8f80962304940688122910f2c447cf88868fe709643f94d8f88f21b426c6c2eb05e229b252dc5910b1a296a6c1c2eb05e229aa524c41714912c2e85181af1b652be65858af89aef16447d24a4d8b1a29326b6ce550239356e17b82ed135933961de8ce491673e8c4f048199166206417b881a91670be417d88b2926324c417682eb122d24c649882f71311251e4a389ad05da249a49dc93b15a2420448d4d5985f60bbc48c4d4f85ee3eba10dc29f043529362c785911499314e629824c9a8f25246574c89991232d2519c99d05d628ca65ac92d05da26ca428c837196a0bec428494785d60bdc4a34d09814e34226a1c18b08f5346e2018d750a7a0da2632ce5118c9339e3a29088859b0b541664cd7807a00fc0b241a7834e0592664c30b0a6a39da65ac2f7106d32be49482ed135d252617b82eb1291329e4ea812706aa27fa644c2f7129932062d786c50cde18e479e82ae98f3029c04a829498db3c6446c4c6598ca080a483c09701560eda47ec90711f931a64dd82e9134d3196133824c98c72a1420c8a8898ab41f44dd428985122b4c20b8ac891233dcc4484c539f1e093a3fcc5a3061a1fe2626c2e905e226b261ec2f11f8530c622085bc985f003c041412f833e111c09787be984b309417582f7116d10fe82e8db7087d309646482ed11653086186830b07470e8c1da80ac95f340dc57c48fd91fa106447f4a6f861602b21f9ca6f024d0f3622783cd01f60fca58bc24d162e093a60ac80f07323b8a050c2d50141304e07c8f2897e706d43124bed88ce1e62090c44102412dd616a8146968f1134594c1a50de5150e2a185410159229e18288a696230bd417c89c095f70cf471a49b18c823fb21b3c36709f914ee03e845302c1051e0d88d31028e3482214c453085114e629c853b015925ae1e18da08437086c78e41a588da0692351c4190d4525762d084710b95229e2d182d50f0120ae6e385c88d031a4c34084ec902b16ec12947998f32171a408c449079637e440684631b5d202e23b80ac8fcf10cc3f3480986361e323f3c7e70b95200e38c873e900311b42a285cc8ff311b42e547f78b4211dc63247eb8b963f742e447e7940e41da3f0c46b08da0c1c39647df8b321e647cd441380fa416a0c4c18908251f6e12682510fb302fc14c47d7834202b40608dbe8f8f114473d80f903561244219815e85270a4c3e345598ab217323bdc8a70ef51f1e37a81af20711ea6690846d0ded002e0058b108f47002c7774177801605da3cfc00b21191e660058b288f2b002c61e479180163c2a3c7c00b13611e360058e4281f7002c07d478b801631b23afc00b0ebd051e00581468f0f002c82747818016318a3bfc00b1c8114be005852e8ef7002c4b547718016346a3b5c00b1055189600586248ecf002c5a341f7801607da353c00b0d4d1d860058fb48eb3002c6f4475180162dd23a5c00b1b051d16005909a8e7f002c84541b9801606e20d7c00b035d069e00581a6873b002c1ce42a580160a92396c00b20a51c9600590268e37002c6a347118016202a383c00b1a9d1c160058e2e8e03002c72346ff8016381a37ec00b1ba1068600581a08df7002c6ac46f98016335a37bc00b1ab51bd60058ce6815b002c05646f380162bea013c00b004d1bae0058cb48dcf08a434f46e185061542131c00b0b32119c13146ab8952400a351c4590ec11a8600584470a56141c3ce8e0d0ade15c43bd8a470b8e13f48458435035a39346078e8902c1066e29584630236066c6b385790b460ffc712880c8cb712542c9903a8c47002c2cf8d4316e917f619e86170ac2158c72984b287af3ee46f543af83ca3a421cfc00b0d9e144429585fd0b7a0ebc1cf837b2116))) (q (ReplayFast.packedGroup 6 0x31ea424cc8b188231c240fc81f118a1264461481f918e22f445b88b5117629346a785aa8c670c1c3b342b59956313c15a8c9682470c6c091462182460c8a000c0b904b20a1c31985eb0c420002274cc07181613a460047e78a2a36aa3d3c8fb06aa2442378cff90aa11b9613585448cdb0bf472f90148cd73eac2d643cf879e1f9a30bc5a302351776561833d15910fce13a85c8801300241f984eb93160bac510440d944a28ac51685fd14450fce17882e91311024e220809287df04541e6c3d10b424292144c4c10afa0fba130c56707d1002600483f28253152424384810aa2306412e816f1a1d039e20b83d6801324ec00481290512039c6bf82611d86164417882e9134a26cc1e689aa8817136450243df99da039421443cd8836226219dc06700c60942073c129001202d42c880e71ab10a8e222840c81cf16b436282290d2a0f7a004c93b1d2204a4229855702520a2413082a30012112c28c83850ec500262c888851caa125c65b851907ea16a42d68e35197e1b1436580390d2a19bc11483e51bba147c6bf887f08360cec76a82dd0dca23d45838cad0e66232c7088ed703ba039c00442a3851204a42c883cd05450f7e24b8e471cad0f362c885ad0d8a08a47328d59092e38d472983df0d750a8e1f685dd159509861d3812982520a8c41641298b2209842d686cb0bc20a24094840b079a0bc478d90910d590f360948acf04c204a41448d8105460f32205c3b102510f3643f887d0b2216b4362869505763a12156cf5108150986151826110fa0ab472a84d909be16442d686cb0d3a0f32156c87f0b222bea151c289025211340d5866c84c304a46c08288825304a4416812905460a241f689530836255a094c2ad045e0a8c2c8887d02520bd417882e91d4616b420d86cb10fe1a74130884b09b2368426f881b202e3c6a130c5910b5a1b1411486950dbe125c71a88491cad04a6156887d05460a242c885a9110a106c43f85890792222c0948e551bee136440f80e501ea368416e84990b5a1b1431c82290f4e0d5427587750a3a16842e382052002324c0fc84df11f104a615682a3110a106c43f85910b5a1b141308e351c1e04a2130c2eb1e2904a643e83390d2a395c01c822f11ea08a4342883f0e6626f41aa8261078e04a458742ad8b220a8c14483ed055a16b4362822905e20ba433586170fa6136445986f1083626aa378c9db06aa1dd426f8dae8cd7272c20d89ce8c2f16442d686c50d2a185c20d82bb1ba1185e17482f113490ab6151828907da164433585ad0fa6136436182ad083626fc30b8ae2855b1b2c34e83ed055919ae2c88b210b5a125c36286950bba106c4fb8ac28bbb3e644dc42a39276177415185910cd60bc4751889909be3c6a335c5dd045e0a8c65d86c50452164417a82f105d221f444386df092e1bc43359029109300e419c8e0f108e0d5481082608bbb177415182f11091177626f82a30512222417482f10bba268a444c2e905e20fb44d245dd8b220f5c62642a3927617742c885ab0d961a7415184d909be0f3240fc4431d01185e24c8fa7077a2b6a2eec5910b561b0c15182890c2e39943e9881f077a177424c84d91b19220e4db82eb14c1207e7ac89bc8fa7145c57b47a7937a1f4c7a987591a7d185e1f69064854724ec14485910546185c72a86f190fe0f5c43e46178c2e3562151c22f05120fb443e88871c1e16443358339205200e42d586c50452125c36186f105f20bbc39989bd06aa09841e382a30bb91bc62c8866b067240a401c85ab0d8a08a424b86f1107e220c1758fbb06aa0f1c130cddd1fc237541308fee8c0b15ec6d48b2b0b910a2647b87a70c0a0a2440f888d11120bd443f84171089222640f85870b2216b4362868513d6105c7f185172085207e4ee8f93103d1e9e56683a5159a18142c882890b5a1b1411487a711ee137c17a8f1b10fa2224220884706aa13643ba884c8f4f2b343d388f715a616442d48e2101ca16b4362866f1fc6226c4a94ad38c0a2b34567c51720ad2b36566860505120bc426c82e9136616442d686cb0bc242f444c8a04959b137c30248898b0e3a4c41647a78512223447b82890f4e21262c882e91bca22644d547a78c0a1e9c2278d8a8f4f181428788f705123e4c17a85910b5a1b143428849108a210474c87a7108d18161448889159a0bc430289ed082e277a302c5910b5a1b141148695092e38d465f8ddd00720764567841713ee27343028e431fc52b3e2c88497197e38d401c85ad0d8a08a46ee86850c0a27ae4ec89dd0356113424883a508ae118c4e58e8d13b527764f589d908322772566c88905122b3447b8f130b2216b43628229092e19ac8148ddd007218162c885ad0d8a19bc36182f510fe1b7c3028844959b2b346ac460587760cec44d86050bb92b364448591051216b436282f120520764114849705d224ec7218e7e91ef0bc41444899862a3802446c7c7016922261448f930169207e17a8ea3083221121e6c81f05f223dc4e3437d91320df41e685e485130a24748481f903e223480b888891ef232c80b89c285130a242c885ad0d8a19bc47b844d035616a469b80e51136315247bc7c720c90a261448f9320ca31541dd84d911ee0eec4e18e651d9523de26c829b05d63b2c53642ad89be2b3c47b84d9202e2b32144cf93055a164414485ab0d8a) (q (ReplayFast.packedGroup 6 0x16b476583c5078e07e43618c6f0c82078c0ed85d890c3106c5938b1b1ee22c8a42bc7f71205038e1448d4b001207d428b85870d4e16442d586c30c82137c14d85bd1c8a15f42bf8577094a127c2ad90870a9a09340aa815b10ae0a2c0718a491055217e26c88c10836289242bc517094a1d6403d908689d313a40fa462385d62012274c7d3051107d63538d4b03ea13a417582f7128a24fc20d885689d3137c64441f58c460a246a5800909be1a9c17b85911a4240044a685ad1c021b0c13d86411a52341417e81f50b8a3fb4105820f09d1217617589428c471a9c17b862309be352c3538c8910ae3b544b448578b2234a447785ab0d961b342f0868f128a252442ac59f0031188e1448d4b0012118c31147c38a12415a353c6a71f260a22353cd4b024e137c14485910d4e2b3c3e988550b561b1436586cd0bc21a3c26c8a950f8627944ff89b3142e0ef4744485589b22a5420d89e511de27823e1c8ef003212044fd85a108b227ba353cd4b024e137c2c886a7196a23bc657859f106e16b436586cd1c021784347827d163e0062353cd4b0512002422681b11a62415c5188d210d4e11b458883b301e633f43e14851923a0bb44d14837995224921bac6cb0bc21b1433383748513137c6638d4b10aa0a2442882f9131a049c17c88370b0e145c618899306aa1364774899890a3218c41d88571052161c28b8c3110ba0d5426c8ee910c10a2642a828910be21444c7485f90be21546a582f9132a049c20d85b10d96178485e84d91331217e42a8d4b10c6217c20d85b10d96178485e84d910c1215642a82f9104e352c77988550b2216b417c86cb0d3a405c17584d910e92166175887490ab352c093881911de215426c884c90ab0bbc26c89ae90a30be442c483785f6245a41ac2f910670bac42a481b90760bbc4c4481990360bbc464455992460bec4234289906620dc2ac8d4b09be206426c8e0f0e6a290420c82890b763a04816428989820a2425184a50e3203ea39ac99d131a266409387351325206640c84d91a96137c5478833106a21444778948951f13646a584df10662a3a40cc833103120de41b88338a2e39142be84a3094a20ca54aca0911de2812419c88b10661e5241bc4df1a962a5440c88370b76136454783eb07723eec4a4849910692a564148faf122d20de26c8587098215f42bb82051a96137c40c884904f616442d586cb0bc22a3c17b8551106d2a3e093885111de32ba524c2fd193d290617c885e947b1b8c36f8128904f0bac40e4559904e137c709857d1c8a2142149c29308da1562413c4491df2201c0db83911d020ecc709857d09b239145268e0104f6200c192462f8c5e209a518c1b70125288e0d181b308111f6e0c380ac86eb0dd42a48353144507fe72881ff0fb504ce03a807b0a7204ca511c51d1a2108b62328a9d012e08b247fce51109123ee04a9004821f168c08741d5849607542ad48eb894e14dc7b4422b95060d545534225844a08aa276cefd0a3a13b2471c06700c6024404e8cf29067019c232430d8b46029c186882a881311bc46e410f861a043c16942ad855a1022412c39307221732036c82511f601b44634831990e30441058c1c89db3ce427646818d02395a417c833106212b441748e195622a4420a8a9a857f0afc47048dd8a7e14f405645c38b8623fa15fc8dd05da0afa470c8e311d623a42fe88e091832304555490390161d42171c68504520b8c7db468b8d161abc00c46239a6206c431183b307620e8443f88031a0a173429f8294918323bc55648bb807a292245cc59f0a6e013c2e48a3d216d170e366868f0d96178400c8902857f230445c88bb01ce22f211fc46b0aee170c682823f1c46004c15f42e385c6330245aca29144622d45208a30944b2894545473589321cd2512ca8d151e23bc5124a859c9e156a540c307212d29de25385370a0a3da252fcaaf15022adc2fe8a8e8e6b147c1aa87348dcf0d5437348b78b3e143429b88b71bf929762cf850d0a6e37f402785c9072a0c2423d48b7916e16f252bca85060629da521c97112ee10544c048dd8b1e237251ec537094e0e542828f4691e329745218a570bfa28f2373c7750dce405a336c4990cda0aca477ce5b1f56405a476c8f111de42f44764673877610543394a4186aa376a4b5cf7715f9244e18383090745165e2cb8a4f0b26297a2cbc5950b2e2c52485c35508b225aa455c8fd1226242c20a8904913f22ac44b8415113d27ae13e8ee69003029c0548309100126fe4f18e3e93730f447b5495784e62c2a461c52b1186291a1f9c50309fa14fc71f420984123ec41f9491194821b6a27accc503ea17220ebc4470af242142bb904308c641640f784f503ad23e63dc85c6844b0894670853f0b9123de83b8cfd030e17320c2c4ff0a0212a41b44137826e061467b48f588ea2bca1b1c363118b14f427e45cf8b9e4182461cd870b8d212e2df87b909f914be1cb8dac86cf14bc27f41339096019c0998367004d22de21685c6916b306c515480598c6105c20d8a948ff7142c760446588ca09323f6cae908362b923eec7dd0fda201420a87fa86bf0d7c6c84899872a171a446c24b04a6143467c4889804a41e22d2c4a70b49221e5f7820b17e1221673c832490ff1cfc6df487d989635ec201484b89fe14040348132909321247458c09041e) (ReplayFast.packedGroup 6 0x251a0ebc04101e207740eb823f0a3614847aa85c918f23f642b79043201108fe2d4804101e207740eb823f0a42158445c84e48ac316a402080f103ba075c11f8561060e13942bdc4a714ee3da485887b88ac3013c298c5a903ba2a52290c719060e2d1a230c0c11bfe1b640079076847f3d542e48db30b9a31e47ec856f08f63d9411f904283af077402080f106f2075c28d8da50f6215bc08d82bf857e04f418889470a4611820ebc04101e207740eb894706f204f41888de108c20bdc15f896903ca0bac7588a57127e24f42b080e688c33f942d686cb0d9a178434789f1123e0bb4397872b100a04a44d543398b5201040ee8aac83af111c0978d3108c6046c02785cd026215e42bd856f0d8e0c1c23081d701ee1f5a0eec0f1014203c40ee82910d9e0aee4898f5483bb0ec407881dd0a3a14ac29888b5057629344988c250b5a24943658127195e1a746cf42bb8a5614c42a685330ef602541f687250cda17146128d77057507761d8804101e2077419c88b50d021a8417b82eb128a252c75085208d433f9409384971262214441b8c251f2e24644908923053e242a340c3ed0bbf177c336c2f705d6251449e85fd127d177e093891f126240d46124339808203c41d881dd06f2251c19c8c250a47079417b82eb128a252c290cc3912810ce60938c251fca3e5c6f0891e8577049c4988caf0b5a3e5c36586c312321a74320866c83bb03c43ce89130a0e1a847aa85c91ace15dc4258889014903c607881dd104e1c0c45341dd81e23b8c34081dd0576079428e82eb1f520be466388750a6e15247208ef285771a040788ee30576147418283391e0a177c79f8f9518fa0b54453810d0eba0b3c72c43398ed2229a15dc1dd01e23b8c28e8c15060a1a0431787f91d660aec0f282eb1f520be443a86ef1502286a15dc98d0b1e31f20eec0f1008221cc0ee41e78bc2152455b41dd8eae229a078c81903ba20d43178681057624a40ee81e50b2216b47d48cbf0d8a1b2c24984970c721c242f082eb1ea60be46638ef301ca21d46fc85370e1e03c452e41dd90361a0415d89291292049c24b85910b5a38d465f86c50d961b0c4e88cc703ce077434289990bc2190477f85490aa20ce42918521050a082c56482fd05720adc2b5829f008e2c3c70789a895931a0456449498c5e1a042d480411596252461a8e2d159a3f944758d76959b143402085a90b5a1b14365866713321784663855104f6094c0358377216a1392565cac90b163aa46bb4ac98b5201042d686cb0bc2331c2a48ac38a3a2ab679885c893a327444cc49f193e22752547c745151d290620d80188577206431789290576079452085ad0d8a1a543848e57129a3bca520c59110690aee34082bb0a3a26342c8881a931b16b436586a798be331a15dc62f0d5a3f9449486810b5a1b1434a8a41024e331c63e82bb1dfe415422486a7060e329459442bb892e0aec542898d053e268a54ac04109c92906356894d1fca16b4362866f1dfe31f46b989988d4f401c2a686a69437339c05649498a6e1392494c04111ff21cc77d46a78b9a11ac23687451a911a063178a0f0d020c144078c1519921a9c3dd46818d02206641388188d0318bc50d821911fe24a40f289490a3a14ac3408ef292931b3c50780c10ef60ec450d8c4b0522212448987bb0b9a334c58286229253290447fc62f0522283c3678a1b076203043bd8f0518fa106447f482785f2209a492c1e51f52252248fc925123a17f448f4917922e24644948921123e0a7c24a8a84951f06cc1924a85882e3372384c70910d30bac17c886894931b14384c69505f20bac435881d1dca0cf43844a41808221ce17582f910e525362c4894c91ff136c47f4a2585de21324f8ca090bfa27924e8c5fd1e09266642082ef1345263e1a98376929b143470a4943867a417c1eb4903896a039461f48e393a20cf44f048b5808233d40208d5a90bf09f42a847098ace1c223acc33d1c6d15fe3e3862e840f081c139832083ff09dc192415590260cd2083c0410b521392071c06500d210ea020c041116a127c722404189be217c45a851709a2038c47181ff0aae391425285770afe15f46a5851700821d640838d5d05a605548348250808301ec07b804083ff07fc63248b589a224ea116c03b045921861e4879490bf134477c47ed990e20c460244d181c60284071830509b2038c16a83210c5e145c2688e448fd316ac36585e10aa2331a3dfc4511f811cd66178f648db306c422687be89a3134436c46a783021bf20fac6cb0bc207d4644453988e2203a18fc1b705aa0c7a274c0f9035222121e7c88f05de20121e3c54b198d0f161828ee3182a1fe467388dc85130c142d1878081c70a247c980e2840b15e41e740e381c60a246a583c509be08143e98a3309b21cd417588b5145d0f161448587089a3a4c102c0e31261078e2508c5081c70a246a5800903c6038c28b8587040a347472284d90afa15dc5738a851f1a3f7a102c5170b0e16f46368a0f18fe05644f841f583ea0bac17b8949217a252a0fac127217a32ba0f1cc2501c70a247c980e2826704cc29c8c3481c7137c35382890b0e07d428b8d4b01c6078c82182eb10bd078e07181f50a2e13a46a590730512137c353829b0b22161c722857d0aee127c82182050fda2bc41fa88610fd22c0457a8aff06aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2a041358db303c223f429189dc83c3148417b81e1197a049a290ca4d0b52207c291891683c30784612451b9a9a358c2e443ef88a6142c6718d4d20f6291c14a401d828604cc2d48323095e058c192827b08a63b240b080e5003a03cc274851118f233f41f7844f0b621b2c2f08c891586152a274cd4d0b9617240c3826b0ded12ee0ce878e889f23f479689dc848301f4117813d11262d0c3528b52847f188c4ee4163874a04ce0a184af01e20e7c76e81330b1211446d28249048a13a2099c4af01e207640ce85610266058c1758a75047e12bc2068591197e38dc24b833d151908fe257839f01e207640ce85610266058c07881d905d63ea4257840d100a15942c883f5000638dc28d833d1515058e6e189dd1f5216444598cbf1daa1fdc24b836914ee049a099c561095e03c476e81d9073e050c2d88cbd0d8a1a540b184b505d6039470d823f14fe06a453e81330a3614dc21188f71c9908fe22785b10d8a03c40ec81630d2a386c17586cd0d1e1b2c2f0866f0ac2250c2908a8b10aa2a220b1c5b10d8a1a5407881d9197a1584257839f0286049c25d8e1b0a1a312c1118241047e07cc28d804f11d637f401f85b9138a058a2b0c143095e14b61cf8247848e14b225dc1270976386c28690bb11c514c67c98142833b009479941338a1a1c7c0d48a7914fa111c0ce8e7d16e604ca296c1b11a62348468280930fc1148625782eb14bd13b6366868f0d96178436286671bbe04a2249c6d90e6a33f2227c143095e03c41cf87cd05220aea209c1c70ab50f9618483070e7e1d9c2bb852c873f07c407841098a16237408443039356106c4d241439df20c0c0a1814b889e1624667862e82870e7c0a1841305f2164424b82eb1ac220720a1c4ed0c5e0c0c28c839f082616442498f051dfe0bbc2d686c50d9619bc34283a7198e0f9428e851f135e31cc22b90ab0286052c71c8e19135211c463e4493873e104c2c88497060620f44218493053e16b436286bb077a0a8c42344939fca20f441d8843108a0a7c542439f860618bc28c8dab0c5e0e7c77984930b22104a249c4ed060614642d686c50cde148417c8f05106a0bac435841b053621bc67683bd1cd21aec43a84930a610e7e3178127073e15822bdc2ef1351158618185192142156625385318a6e42ec6258f468a431464222836101fa122c62d856f0ae201e428182210f0d0e7e1cf830289db0e9418144a98ab20be47de8558882720d440d4303895e104c181886888272664181c30305e23bd418143e985fa26c2181cef908260be4209833903b20bbc1f483030b1207c4276851b024e125c2548cbe8a372a040278537116e15ec52e44ed9f5226ba181c33903b20c0c6e185911c6e0cf477f430386063bfa1f4c33903b212a465f85ad092e1b14093869509760cf41f444a98b2226221f4c3e91dfd104e77c84130672076441a8591095232fc24b8ef289530ce40ec8413095213b441a8fa90b220bdc2d686c5096a03946fc8df7105e2974454889d095a2292276c33903b213b42c885ad12061b12276c1d91b02216c2c784ed1c76218a276c94d105112a64198591149216b2209c83f1076164419c81d9112220ec2c8833903b213b42c48fa90b5a213436286950976104c31784a9116e2972276c33903b21d6442144a98b4a37dc0e48dc888270cf442183e9929a07c2116c22d1d29039e2c780e686c71fe42d188dd0b8e39dc2358a6e86bf0cf41f4433981e23be215fc8471c1e210a153c47306ca173a11fc9e111c6117210ec945106d074e0e98604821f0a9c08742198b123f6a0f7c4a906c50776254835e83af2dd458841d58122339a0d3cda7034d04be229841281c7038c0f7410781720872078c0f1014203c4083812f047e07541478e3d0a6214dc2a0852083ab04bc11f85c50b820c1c08381dd008203c465285310a6e150439f81ad1e4e01d40eb82bf0b6e16ec73e824b111a075476a8b4901ca086462583b9067207742d888490d8a3b442e143398b522be44028af109da0cc211fc12f0612041c078823f057e0ce471e85310b3e31cc28d8db70a430c2439f806500c632843a1451b8a1a1c4c8258744867304bc07881070a62329411f82bf0e7e167c6db42bf835a3c9c03a85bb194205940699076847f04bc08381dd008203c42d48447047e0a3c71e84e518e611cc39f80651b9908fe0788447025e0c1c0838ca50a62167c63984730e7e3c9c60780750b6e10cc44641d780ea1efa097c10703ba01040788f5504f60a3c14581d70672147415f851b0a42167c32c823f025e164420688f10ac2202c1758fe48ac31e0c3be8789002e1de2290c1d7008203c40ee81071eaa0a2c19c82bf0a3a09ec6e3823f0b1604ba28dc51b0cb2150423a87610c7e1f5228dc5451b8e0e5c1cc84618af2416215fcf55048f0a2c69887a8847f369412387be83af041c2d4804101e23d54145828f04f607742868da5155a147429b854d11ba428c5268b47025f3b9c52f82eb13e22842083c1dd008203c40eb851d025e041c11f8309057e309428d8da5126232244a3859113d619b448f42bf88c23d92097c1d703ba0104078812f088e041c28d8da50f6215cc00a823f060e171421b8397015a2d2476a82be847f14747aa827b12623a9c644410783ae077429b810683af077402080f1047e146c6d281d70bbe) (q (ReplayFast.packedGroup 6 0xd4606808b98ae00ec23e8a1d0bda187441080f8806b01bc62480d1027a060c0a78c67006a0dcc6498c0d0b3a2f5c64b4035806a0154606406f80de0fec64840718356319a037c03b028e04f4038865d00de3242038c13d007611f4306861d13362b1c62b814f18cd01be195803508fa19dc1a5864d192e022c1c58c93091a32646338ac71b62186411785f3052e01c4642837104662f64641403b974201bc1bd803a80ab28740588d948077015409e806f071e00a41db803b1852157c6068c8501b21a92067c9dd089d00ee037838f00750156037802900aa0dfc54e4055981a30a402d806f071e323c0148045143a02c42f385eb0cae325464880cf076e157c2aa8c85193209741c580551afa059c1fa83fb0ee2312466481131af1033e50e85e90be602c4647803506e21a8417f406f819e325201dc03b0706351403740cf82d630346478c93065a32441c380cf185228741b981910bce0fd41fb8651192e0d5c1c8818b1d79033e6498c91070e323c014816b181a00bc022806100c6033c09e815702a6319c62b80b721a216740b485e7192e17dc1c8818b04aa02b2067c03b019e35040b5cc93191e00a46248c95192230341fd802f02d606443268c290cba198454e860d0be20dc44cd90d10cca315c633842302f60c020b5cc8f005e04f43008c2902ae054c6338c571a1a434209aca9d185103e60898c66819f323c09a8c93065a033c1ee802901f22a74614803506e60d0c32a85f1143a303209acc95019e00a41c783b707ba383c1b4833306520fac648816b07ea0fec09a8c4882d735146148c91191e15546068c99143a0e2c2f386571af9040e867841e819f324464a837107ba05ac6338c8f0bca383c19583c9083a325c1cd847b02ce06340c3818b0596315c62480cf07f6040c304860f0c3e193c1a08131083d06466a88a1c82d7325464785e51c1e0f2466989fd0226325c62b8c4907f2336433b41358226319c20e8d43192d0366117823b0b9e31aa057c7cd097501be5d085bc80670504211813518ad00a605780c11852303401480530bd217cc60680c518ce030461480c7190a025c0198c3302923ad46e282c702d631aa019cc950bd217cc2f386570066326460680c1185200a40628c67018e3214057809501b232446478677192e1c7c0378d65058e08bc0c8471f827a050462b80d31d75089e6f98c56832331ac1138c8281b3324c6488c950bce195c0198c99181a01140608c2900b6031463380c7190a0e1c3268c5907ee32342e28c968067031c642825d181a01140608c290052016c0628c67015e43442f38033192e0e340b785f6806702bc06380c1185203146338c8f181a00a486880330bd217cc642809701b2315c0a082c700de05ae641822f1c7d03662f485f30bce323c0638c8504ba303402280c1185200a402d80c518ce02bc0c88c590bee32340b58c4901b239241b98c930d9310d409d419187163242019c5ef0c6a17a42f985eb190a0974606804514e631ac75a80331aca08ec6198373027a05041438c9318ae06440698e751be60e3464b43ef8ae22a4a03dc50d04a61b2403d83ee8e2701ec129470f9142235c39847098e0a1e8c2e446fd881215122adc4530b0e333a27ac7091575098625c867504c1074e7878cc903a63054407855b09ea0b4c0c581c70f761bf4507470985d62862381c86501d229122b2c56510911bbe21a87b88db316346c946c780be3622350c2fb00e1077e6cb86a103be3f2449746a1922a077c4c1469d8e8e100a340c5871f9d19b60f681eb004d1816447889e8393072482345df803a00222e9c4c90e15173e26f81f086c30be4432420386c236d410145c3946a0bac4cf45a592720bdc4cf4401812e025418740058c0e195c2008389000a3ada010c02103950dee1bd903e8acb15942d285c3041620c41fd8bf68b8730141fd8bf48b4b321c108820f18850a660bf81811e0d029e05382988acb15941fd8c45188e2fe214cc095053115f606182988adb09a46744565906231da2b0c6c70ffe33a21ccc39909a915766488389192d148e23d85c6894b145c25281eb098114862be84690dd5080e28a84a11a960d841f941cf840600840e7436f8aba139219ac33506dd146e60a847b101d144642989b505f221ea283c507125e0bb44da450785ee253a274c6fd049d11961dd85930ad9113e5058ef713cd104e7278464859f04fc697410d821a0c1416785a686cf141c1b342458a32091419c43ef8446038a1adc06700c6093a128c06500ce018c65082508607019c6914131874a050c7c98303028604c42d4801d05ba01f4117837118560bfc6114303803a07860f0841b1eba3d8418141e19e463c7c1814131803a24ea071c4470262038a0b1cced13d104ce239835a803b050c099801d0ba6050c0d48143003a162409981e1064a114c6c28c7902c507860a1801d02660c240b1c45301f2057c83f8ec6803b050c0998163003a07840d4824188a6146462d8ce3199601f470f816101a609042748324848341dc54985c51bdd078622985191a9a316c667807d07de0a3c40481610482078439f84e887df1cc420988a08483387c072844f048100760a181a90039078623b8e7102763b1200ec01d0e320c24183871b026501de239854118e500760b181430266114c192801d00ee0fbc28d8511052a) (ReplayFast.packedGroup 6 0x19bc7ba89d502620b540448a1100e227cc4f284171d5e1b143378f7513aa04c43b4828880e328440388a091bd23acc00e407180fa285c0388a11011227942fe89d51f2a1b141148695092a049c72b81d9016501c60388a11011227942fe89d50262142c4d982ed010624b2038ca11017a271c04489e50bfa275450b8f950d8a1a14337841b05e601c4496407d816202f404489e5083628442d886c50d0a19bc2fe89d5127601c665c807100fa122c4ff40bd8112279420d8a110b621b1411486950bfa275409384971cae076465c8e4312bd02c604489e50836284400e85fd0b6227543628229016242bc0938497016732247218cc68163284404489e5083600742d886c50d2a076472b90af024d022e2c485a10432035445382a881133e4c663408783f20012041ce63114d02061d28af880773f6401d4071877a0f7a037c58d0cd6132a02ac0b91c5200b435c405385b60012026c50d1189012e1488513060a305440785a319921b5c3dd818103a613a201ec27f04fa232a01dc2950e7e367201bc8c705ee236a01ace0d0da100c6249862e805316340fa85ac801f06a4317400785d628ba002cc0d000a30cc0158029027a003c0038c9319220cbc025803118ce01845d081910c9a022461486611a0e05442f88c5700ae300c06680b90baa03b464281db0d6a31ac01e86d28053003c0038c9319220cbc0028c33005230340158c95032230a432680890cba187c6478653098a0f8c1b88035083d003e0188c67006e05f4648800500520fd401d8c9507ee325c02681bb19a637e420887dd0c0a229c0188c6702fa001c0028c33005203740888e27001e315c6e58145010230a2026cc91192a0fdc64b8031091a319a01dc03118ce06a41fa8c910062319c01b817d000e00ec06e8e27009a111c21e404d992a0fdc64b83f50062334c633403b8062319c1fa8c91192a0fdc64b803b181a013470580531852018c18586fa80a700c46338007192632441978387005228741c88cd30bce1c4421185c50ca21ca41ac404d992232541fb8c97181a0014619802b027a0fd40188c670052013461480550722334c1b88447210a0edc66486fa809b00c46338c91192a0fdc64b83f5000e054405e843d19a500ee0188070806f00146198c49000e324c6488387191e303401b83fb192900de01b8d7d0cba198430685f11e8641ba019c045016e340c0194031831e00140924007809a325c0038c57006230a464a8c0d00a602e4642837f11763244037813d007501be1fb800518660ce464783e3020619da026c0d3072a0014619800718ae03340188c29192a00a4647804d010a020c09e8013181a34cc63083690bfe021c2118d68809b00146198c8f006e0e540038c57019a01740188c29005208bc0268013007a0da47fb8c0d18d6108c27380450c26319c3bf82550442320c0df821f0c62175c1958c90809b323c1ca80051866001c62b80cd006230a464a8029010204f469985ff0c220134633815901160db4211812d010e131c606404d800a30cc64a800718ae03346998603009a062c037408b9742380a003c031185200a45d0838f06fe02c4217808b027a020400380131c060daa045c0b1085e00146fc8029006230a41bf838f192a30cc0458081000e3e3c0098c8f06720dac1f18bfb112d022e0188c290116325c0a88c67181a02dc02940b1806230a40458c9706fe0e3c64a80051866101c1b48151191e32441948c6707c61072045c37f086a061c377802319f900c664a8005186600c40458c670166052406b8c97071e02c462b8435191e0f8c3648c49019603bc2fa847d06e227142d08d188163022c0688c66809b186c026408b992a00146198c0d0162036462b8145011503666068c95192228742f686530bd2187c2f3865701ae325c0028c33086a334c64783f507c60cac6be8ed7083e0d141c586d881af3034058805281a72e841bd4053981a32540028c330056323c02985e70cae19dc64840d1800a30cc09f8c9501a23032026c0290ee20e3c0028c330c2a35bc0268c850e0e09a4809404d800a30cc06681690c2a04b421180290ee2013464c80bb032e325423e8c8f000a30cc066838f1a6611fc2ff8c970cae11ec1fa8c91071635f2026c26b04ee32140268c8c81a3001461980b701173184647406f831e001408f404d8176355a01dc0051866033464786771ffa34ca01acf8f067100160028c90806700bc8684005992a00d401d847d00660f7422483eb01ae013462483fb193a19ec32b8607000a19344cd8c97044e324a026c03b0066383c1ee8c8f006a11f401481131e82319c62b8c0d005e02dc02985e90bda187c30e804d10420dc409a403380660e9401d4033992a323c01a8029153a30a40378c9306e6022c6248c0d0c0228740c885e707ee19440898c9715da319c0c58032811701bc6498387005200d454e8c29191e0dcc64a83fb1afa199432e84230c1a266c62b80d3027101be0148035153a30a464a803b08fa022c62483fb00de15742468c6701a242e462b40d199f62082045cc95191e00d46068a1d0bce195c33b8c97099e022a037c035192a323c01d847d07f635f432e860d0ca6266c2108c570672034c7694035991e00d4614815718ce054c62b8169007604f423e8c0d005e02dc2d98196806b323c01a80b1181900d664a806f1892))) (q (ReplayFast.packedGroup 6 0x3cfc05082d5021a21120bec5a9003a0bdc11a81591dc6147436286cb0d2a08a42f08fff0a9605f485782391f52235211cc01d1dc6147417b85a9046a056436585e10472152a0bec127205e05f211ac01d05ee3b8c28e86d7024e125c14a85b11d621b141148234852b0684130c2d50219094e2228cce845b003413040f59a72094a045cd7f079216241f68e811bee383c2dd80f501163efc14a835b052e218425285bb045a1684057422d8b4208b214bc5bb044e06746a28252852b35fc6c0855f1c960e4c1c886d0811735fc707808b04570094115408b9bee0f244458e81051209843c8808a84c3007c237826084571434255822304550a261f68ef8845b08b4008841284c316ec12ac1f3067508fe7418ef8845713fc6938502844f128c19b421f812a025c04883a2806b027c2d08751006a14fc4054219833e0c92103cb5b0b79080e17c886e83eb366418483070de5076e82489ae816302c450b41d583ca0cf4157863b0c7a1a6413041d385d62a620ddc51707a60f543368713004d06d614d85950c823e9c15e83b901fe103a0d2c2f910b1051e380878c810306840408147036e201c3e38391034a0b5431f857f036a0ecc39f41b599b6091419241a5834a02040d081470f8e399c1228cda834b02040d081470e321bfa0a3c1a101021f1c77c4081810206d420b8f24810306840da81a5028e105c4ef808101e207c41238f7c828f06840da84170bbe0b540a38f00836b0684436844d0356124422b81b515ae06947038023033627644f486bd074a27320dac1a110da06940a382d50bbe020429641a5834a21b40d284171e0106960d0844d0aae24ec22683b3074a155c0d280230925068611f8f931e0a1064436419b85d60bc453240dd848e03720ccc4f90a8906460cc88870422083c616418384d615b20bece57024d027e04c809f0a7a00d20bdc2cf090505ae226876280ab084402a41698fc60d9a099c4450265059e526859682b301c450f4157870a1c6a0a8c5771095053e20b8dd68003083c0004149812a075209fc495067a176a09cc2eb00a504d624c8464825b0bc4571411f964a296208dc05300df0bac07c405380de014c26d8a0880df04e45058f6300a6282426f81351405014e0298a0509ba04b2029cf6300a6280c03782d70236191c4ca88d301f2047c092c2fd0565047e0298a030ea63d8c037859905b61e02037cf63141601bc00e40539ec6047c50582d7024a049c08f8a0b11a63d8c4ca887d00a5047e08d86cb1f29046e7b1862d0236282c0378995003a280c0968a0501f2047c26881d911a607e47ca82130d8609ec32082b305fa3d54782411f823601bc7b18a0b003a280c08f821c825b04940938a0b00de3d8c00e8a030b3e14dc34e406f941604940938f6300de42bc502406f9ec6130c037812d1405046e0928127023605244e7821d024a049c34c850d027e27dc8318da51e0504fe24a84dd1409049609f81251ec504fe469814f141604fc501899511de102a0a7c13f02931384501413f9ec6007450581399d063d8a029c1f900a504d6037801c825b2814771851d101e0c142c380f90b1a419c28b8e9300962824773827b1e0a0c947e886b503021e8c730406f940a0874771851d092a163402588d314123b9c037820b1f5104960508f0482431284284801308d2346c6a58e3f07e602ac1b4411390261aaa080c77f0a0a0e6207cc0f902022ac207cc0f91356040c0898aa88207040c07cc9ab01f20b543d982888227044c474411f8ab63c1208dc4311e09044e2d4811309b22aaa089cab101f2007408d8aa902262aba08dcab1145607e410e88711f2a0a4436183e91ea9044e5588a2b03f2130c72d88c11a961b2c361887d03b218b4320800504263fb416e887104f60bf47aa41019d060402081c9ab003a03e2080c9ab01f30bc453440939dbe081a011c1210126008c70e861708c61fe439e8441035614bc5f9402381f2008c080802301f21cf42998bf2820305fc518819b08c6110408d8579086e203418780ab075606ac4884023946203e40cd873d08c611042e585cd0af215bc2998535086e20340d086db004636141b540f981f2118c0808f0709c904060da873d0f1605fc518811b0af2203471281010156046c2bc880d0882118c21b8577146206ac36d802312761c541d2836a8203046c2bc873d020503e65188463088203e421d843702f615e42fd40f994621cf423180f9023617342bc817f101a389420181b50202040e58480ac820306ac05586db00463b0c1b540f98762161c220839709e611042ab8463213214fc518800912c103be0d8862e81db36dc1db40dd902234842368dff1ec903666958e171d2d035e6258d010499034e795812681a31c0c4cf40cd84562af2065ccff1a6a3b6a05ec1df171902ce5978b3512022d0a058c99d03f22362044c59306920402038cde9196a01c405e85090b0e02cc03880890d02331a044c0891b5e01c42ab80b1008211540ec88d90b621b2c361862d0c82136450b89b3014206a44ce81f905663bac10940bd824e26cc04489e5016227fc1de80710b0e38bc663892d0d02145c4ea8ca7208628246d785b10d8a1a1417184251962147422b86d113e502ce8218cc6816301c4644807f8a2e161c3d88cc680fb080c03f40719bd2284403889f30112279420b8eaf0d8a) (q (ReplayFast.packedGroup 6 0x94e02581f08477094c4fc423993fe0bac55242339eb63d5a0a7c239029e08ca101c09701321cb20a7c203029e08ec1788a668407053c10182eb0f5e2a7c453801c8407080c0a7823b01f20be43d5831110de3fd42ad8a8714f2106c27685b08407053c15a820305d61ebc54f83c50039080e15a87c304050ad655182b50aae1134101c2eb04050ad64bc82eb153e125c6b088e684a70be4451423384662a9c11dc2eb029d08e60a781d785ee21720a7c233140223440a789bd0506075c3e88e0083af26f48058fb3083610644ed808b13d1053e0a783dd1f2615ec15f414f8e9e28044ed814f114e264a0a7c05906221d243a78e5b0d961b342f0868f047227a420b814f03ae014c2bd812883af03940eb857b108d08e62d0823703ea014a11bc6cd0d1e1b2c2f08a4084673a0c7ab8e831eb508160aa836883b7000c5af41af835e08dc11d8bae835f2e241198b8a82630c24701850d051e08b439f88dd0e2a14042bb8898825b1edc272411f8b3222c2043c2eb11c101fe01181310886111c1e785a3004615bc04382530262111c2c58085025a01fc188859f034a047c06841a58b5e3c1436585e10342049c0d282ef10821b7c27641a5a17a26ba0d0c5af0d96178417588ed106a21dc47781a4825b02140964131810e02142cc859f0aae139203fc59902b2168c00e82eb00fe2ada043c087010a04c40bbc59f005300a46a341318ade03f4078813103e1034606885cc826315bc28487b10c5d047e28e8a23125503462848d11085a16f2049c51f1f41021e2cc8506810b168c2cf854d0ade02143dd8325010e17342a984470c5d021e23984750de9021601185a3001e167c2a6858b023206a40d981a31bf206bc2e6845709be00dc00e8af900db337c08d40378b321442007c06109be018401b859f0b46024c0028323064201b42ab800e80db008c13d818f0b32168c2cf858b0886111c0368085147e1fa2042c11f149e03445228e19082a3afa036c27b088e167c03681f9034a167c22385a3144a076a036c4470886008c2cc8c6d115638c42884061806e167c2d18093000a0c8c19080c30b3215bc03081a9010e16f4222806d1ce604b2036c08503e203c427a81df03f201b461340878b3e0c842cc836e80c3168c2cc85c3003a265c1758a2c806f0c8c0db803706460c8422b85cd0b3e168c2a681a30ed500de2cf85a301260c8c190859900c205dc01b859f0b461664049800502ee0c8c0c7832100c2021c09881f90b4905de191818f0642167c2d1809300c2021c7bf8323031e0c842cf85a301260184043813102ee00140fc893682ef168c2cf8323031e0c840498061010e3dfc02983230642167c2d1809300c2063c0438f7f117d04c62cc859f09ea04c410e86a313f504c62cf859909ea3f2c351897c810f024c043897505ee27ba043c005010e22f417b88ce810f07e449a82f713210186739813102ee04b40c7859f0b16021c58680611a3e17345118080810f00142d18087132207e4467408785d6289c04388e482ef168c098818f0b3e05dc7bf8a51121a021c58c4177831e04c4351811a826339cc2cc859f025a0a2c06185a30a9a04c411e882502ee357c66882b51956328c62e82e5146904c62bb8e44825b166479840dd950201dc0564061831e115c0d08d1e80bf0e443ed405d82aa0daa02dc1b1089a15e42c0833501ba08145fe405980b20bc41658059825a01642d6812d00b608e402e806100be158c2c8858d0eb604c4393874d1dc6203c857851d08ae0b1c0934131825a1644175877305d608e4098812d0ac6016c02e806100be1eb43de8ee3101e147422b82c7a01e10aa098c12d0b1a42bc3ad405b825a016c09885910e4e0bac3b9405b825a016411c82c7215e016a163c539010216c2098c0590b5a04b202dcf950eb5016611c86c500b2016c09882c7025a00741148ddd0dae0b5a098c12d0b521f04175815880b71b1402d813105d60b6a098c71d05ee1cba02dcf6d0a2e1a1402e80611b4a1f4c02d82eb0f4a374c3d6405b80ba018417940598d8a1a143338239025a01740308059003a016c11781310e460b1c7b682cf1b4a1f4c17582f2826308a4030805f09e23f9c27785670ad21d6c28e812d003a1a14325805d00c2017c2cf8c730b92115c17e842b05ce1eb439787b50fa61bb202dc12d003a1b1402d872105da1ed202dc05b05c61c5c340813085c70bec17b86810dc5016e171866700c2016c17b83770e750bce3a08dd30e99016602c823885c71c74175871685b70bb438b405980b2229a167c55b1bbe1e82096c12d059d0b5e19887bc859f3bb439b82cb85d21cba163c7b505d61d5211cc79b05d61cda0bec0231fd104c617c86dc825b3a0c3b682eb0f9104360968531021a04c400e8883003a039c832410d803a043462a812d82863e4c17482f10262014c16389a281c730d403dc44700f6335c071410d8262177c00e817d021a022c11c8053025a0bc42ee412d8fde04b211cc10d011608e4163c2c705d60b2c2fe801d14c50b2e17882c7803a17f47904239803a04c411c8297936e0a5617489a284730074098823585d60bc4530410d803a04c40868235003a177c0be82390262050c086896512fe1fbc19e83ed20c508e60a1801d0bfa0fb44a9423592a224720bec5590a1a24ea086cad11bf60bec00e82f702fa) (ReplayFast.packedGroup 6 0x4443f3807b2062030c08e407f801a006c26f805d1a9626fc2018c7900f717041a1800c80ef00343408041003601744df804b99fe346a00dc62f0b4200340bb830b0b46167c02e86811262351c10e8c3d0096049c428807705da269c00d89a880ef248c490835514a9012e0eb82eb05360bdc1de8ecb1295007644d8c8102c500360258077003a0034184819f00f6251c29d8893030e15bc2e5407b809600340cf830900ee00748518a4b043209ec03d805d073e1eec04887bf15f216bc36286cb0d0a178404182bf0b3e19642e484570a3a01fa041ca5d057d01fe2a58aea801b01dc00e800d128d01b60b08e0502c9004e01a88dd0212148a006c04b00ba01b428680a3060e00342b785771a9a170444984fd045a41d43b8838f0e8a004c03a89d31e4d003603680a3060e1434025805d1b6e01fc115800d03521d1405680f10106372403a888480ff114c12081ad00fd0036006825480db01ec03b804b00ba01b417e80fd0b1616842cf80810b56046c3618cdf0652190411c40fd809601b40d480fd01e209440a485bb026501b60d4882500da0c920a4c3071b6e344c820873e8267012c0d4808300ba33f4128807b02c2303c04880ed0c660c9207ec04b00ba06a429d8e051c3d003e2d0831d001d031e7ea85ca8147012c02e850d0146094419282410e8a14f40f785c902a21732051c1a90095024612180f081073b74078407b8096091c0258d31073e020c03d8307073901ee2d4804b073e020c03d8d311a0a0a4c55640839a620c2410c829318f101ee0d8807d1a620e7203bc0a1009701ec130804b00f601dc1d2850b0dae0c1402e851b05aa020c11d4077818e01ea025c07b0096024403b805d061a098428d404b80f6012c3174091812201ec12982b4812301dc03d8c15060a3b8c372831e80ef028c03b90a3010219640c0859f0b92147432483250b6209ec36585e1078d01de2cf85c90c5e024403b8542812332943e68245067501de2cf85c90a821964540805d0122052403b847a81470c1403d407d84d607fa03bd0a3151e202a02ec07d00ee028c02e851901050176051805d00fa031e19c87cd114d028e03e801d00ba23fa03dc01d11fd01de02e862e80db09443a2405d80ba11c403b808100fa028400e8a4b08ae008c0364077888e017423a847300f601dc03fc50d18b6353446e873f0b9101de02e807700fa0e7a03dc05d00ee01f403d850d073d01ee02e81ad00fa01dc03d83250b8a111c23880230f6215c427e89c5181e0e7a03dc28f073d01de223847508e611c401180fd0d7e14fc2e28a15015a031c7e8405d80ba01dc0998095014601f402e807700fe04cc1cf81ad012a39b4286874500ea03d403d413380fe39b439f87510b9a15e447a88dc80ff0d942308cc280ef203c00e807d11fd017602e807f00fa203c00e80770af215bc2c585a10b3e02042d586c511fe08a422390591d560d4c175833280ef017403f880f003a01f42e585c70a3a23fc22380771cda04ca03bc51d00ee0e5c6dc853314b602042d586cb05d6079a099c447003a01f439f81ad00ea2dcc07282eb145a164414d85ad0d8a1b2c31c85e1055e15240ec8a0f156d017603f880f003a01f43ab805d088a333c2b9856f026610e42e585c70e7e0a3c715870f1e110176407801d00fa26b44cb829f0b22049c011805300ba277c20d85ab029a3b544f6414d8d8a277c1dd86bb0932283426d859f046e01c202ec12700fe203c00e807d0b122c14503808b00e20d4c0408ddb141a167c03b805c80ff01f4407801d128d01f62c3807d0a720de41e68471087e01fc0208df5039226e203fc681054501f62c383410f6201f426c84df066a161c04087b100460c44222807f060a29340d28cc680ff11142c387b100fe1724415809704e209ac629862e80fb008c19b858706821ec41e7831109be16c403e86cb0d9a1784347814d00a628f4038414d8b621b3434786cb0bc20bac43c8023062221c4374812880fb137c01183370b0e0d043d8807d079e12842d886c50d961b3433385e10d1e0be4029807105de1524243851d029a263c27e42ef85de0be44d1434394460c921a0c515097e010219bcde108860cd62ab862e86672adc559877515690cc62aa85c8865f3d7402943218642232a196c99f03f2236a194c5a902ce16b4361864105d60ca425681d311ca33ac51343299452239c6758aa084730c8c22c82388647074c4d388cf056626420e9c1d313dd062623c8189214504d64bb813513090c86747898a861f33242d187668617143c6d2862e85f733fc6e783da85e7341431742e791921b844d0419b833616b42c782e70b6202042c689ef215e31a20cdc5b105ce02042d6858f05e642bc0cd42f385ce16b42c6858f03a50b9e7a685b1147209840f0405983da427c020403380b200ca094c05902510b9602c8c5885c701642ec42db80b21b0216bc0590ba1023e02c808e859f01642fc42cb88d61c2207ec3ef01f9075619e81e503aa15a42b584b91e920d7a128c7cd04a10b1e2528d4b20d10afe74184e4847731e43b24239932627ec46882b3135108ce56e89f8829f1dac3a54125829e08e40a7812509c641c2092c2390466137c092823b003a012c254423b8476049605081a9003a243c5298e5b13f21b0c32082f712f6136c3dd8b1d024a2a7a15ac3a50671)))) (q (q (ReplayFast.packedGroup 6 0x24c2858a9309fa25cc500405991b609f427a867d0c561a447708213202e0164509405b84fa116c42f8a130d6218ac3488213202e01660ec8de28053166401388db0b3e13d402989e70b4227d42d1899f0036162c4da8029142600dc3e98a0108b201366f6848105be1a3432282b2805326d414f83bb092a116c32d901113ae076428886af0fe9009e03785990a0e00dc0108029004e006c28b87d30b32168478681250b3215dc22c8fd30de20bac7978353019a09ec27e85c11ea900c614d86970d761aa434f8775202e1e9a014c5990a0e00842ad8036804f009c2cc8e9e804f137c010c0210b322ae2010c027004216642cf84f5075e00a41dd8f5e805316642d08f0c804f16642d185c280431664826401b8b42166400d85a10b32188c067401b810e033a009cf25082a2b62007c00f0366167c29b85c90632208c02784a7150204043cf400f8036004c00784e50f3a087c3bd80210f3a0f92010c061148d006e009800f063213943ce8a47043e1dec6b3808519a5004e00780130a560afa009cee319d23e6c2a683070df5003e0d9800d001e102414c819f0a21003e0db800f1a2211bc28485570f2630d43bf85c70b9a15e439f836503de06a43ca8454801f06dc2848587001e1ec4153880301a1003e20189bf1a95003600d800f0026003426f85a3060a3b8c26c807d1055006e006801b0016145c2c38ccd001e004c006800b07660e8426c854d10fd004e0db800a801f002c0db800f0036003400584d908de0f1456784df03ea29341d983a10e7e0c942e6827b0a3a3b9c663400f801a006c00585170b0e3332005c00f0042003400d84df0b0e00a4005828f062e0c6c00981eb03da099409880270102420c147830710160ab2013c00d0016006c14784df001e009c663868101d9009e014800b0b621b2c2f0831b062e0c9a009c00d0036002c00780290612145c19d8db70e89002e014800d0036002c02082c71ad5002e00d800d0a2e0d6c0148309001e155c02e80270062128400584550752004a005c00d00621284010801b001607ac28b835b0052003c2c385210116160c40980db01f60472018c027003600340f5851706b600a4184800f0aae137c02e9069049e00c439f807908aa022c040847b0b62171c365851d0d4d00c60078db6804f003400d80290a2e0d6c0078149001a006c7fa86810042002c0f681eb0052145c06b835b06120bf4007858700ba12840f180310e7e01d408d8125040a0134154802702da221411383b9095a0ca40728a4d13ba178c4ec404d82ba34ec07040318a7a07bc47c804c801700a400d800d03da07ac28b8557001641a41c0824e8017003c014801b001a145c1ad800d09420c1c00d85170366288c00585c68053003c00d805d0b9600a47aa8325031e1fac045845700623c1420d8f0080633a7478240298052006c147828b001e1724063800d09be428c26c86fc8053003c02e87eb001a006c2e580c708f6062c08e809b0b92137c252802909b21b92014c01b051e003c010800d09be161c2508d4b00b20354132802702aa35d2007c00d0036137c2c385770b42167c0148031051e099400780810e2a35d4204837b17fd003e010800d0036167c2a68031051e137c2bb802904ca161c00783170236016c2e6876b1b762ffc1bd8d7480b716c4366868f1fe5003e0108031001e1684310400f9c7a003a025c317024500c602e81250b4200c47aa8325031e3c14351886c806301740928031001a006c2bb859f0042168417e85c10e2a02042d886c50d861a14320804b0d023fd408d8329024e0c8c11c8e8d1be2272a025c01b0aee00c42e087150b4202042d886cd0d1e0174010859f0d861904362868505fa0494782804b024e0c8c70483c31bb2213441e82e11d49012e010800d0036137c2bb80310b821c542d080810b3e331c2c581a08063017400685a10036137c01085770b3e00a44f18d130a2e049403d84fd06a6162c0188f5505fa046c52a85ad06521b0c32083228063017400685a10036137c2bb859f0052278c6898517024a01ec27e83530236295443640298b5204b40204021801a137c02e8031005213640104029801a006c014855700ba3d3405084548063003423788a68053203c18285a3001a006c26f858700ba0df413084d90a361fac684809b061a0c940e78d4b047a043c0ee866c8037003400d86810c5d0086186851a8037006c006858700ba010401080290a1212841f982a102aa072c1128d1a8053008438c8029001a010400d858700ba00c4224862f0362335c02d81cb00ed00c6014805d009602640548030809700a438c804b03720c24006805d008218bc2268f6519ae37fa025c00d00520ec401080410036161c02e85c91b32012c24f807e8043003401483b1182a0c1477184d90042012e37282f2804300a4759805d003600342c3804101060084112804a8107003401484d9060a30541d8804100360174041882b0242032a041c4491dc60c1404e827519fe0b342c08fc5054901fe6e7807e8053003426f800d008201744df8cff1a361364014407f80420bec73540778b0e369422886eb097a0fc406a8e6a803718bc03f800d00ee010400d83b10b3e01743e1844d19ae20046ff806c80ff03bc00d4077801a3b0c00dc077001a006c2d185a100ba352c67f8dcf137e346c201807f0812) (q (ReplayFast.packedGroup 6 0xedc1b88b4317b62e145f082ff016e36f45a983870e1a2f9a01fc4db0062007401b8589003a16142c3803f019e2c0c13d83b70a9e1abc25a82f901ca387c302403f95f225aa01ec03b0b0e15c42b78585051a099c1358efc807700ec1338d2480773494135856f0ae2161c2c2855f1df900c62b7803b006202ac0a3403b863a2cec0d4831d0b72161c2c485b700762e341ae81f11dba3b4c5a8822f0db6081c352814516f100ee0db831d003a2f3401bc5870b0a162406788ab0216079457c8b128063157c2be40298cc2023a013c15701e100862c3858503e202f200ec01d002a0084004828b051e15bc42b4021803a157c2c3858503e200840ef8b8d062e0c742c381f10b0a077c5bd8c79003a00542dc856f12ba00ec05f8b4b00da04dc41c814116ed00862c48006803b008400c801d0abe16dc00485710ae609a43ec86b31ed217147a54021803200742af85b70fe234f40048659212e1bda00ec58505ba161c2c481f1171a001c0ef40198ae6169a006c5710ade1dac26a40098b0e16142af84e4800f006c0108019021a00346ac80070fa60072003c0310032002400e855b045600a410081e3001a16a416e80050042009c09e81e1009216a400385910b5e1b2c2f0832f006e056417382e9064100de2c885af0d9a1a3c36585e105e204a46f44007800e16bc3658a3311be178437084ea800f16340038d768063008400c810d001a3562014c019001214fc0138021120e00742ad8c3504420ff40f98edd007e04ba013c01900120034005852b148e171c461826f004e0e9c0524027801a008400c810d0012137c005852b148e230c137852914b616b4366868f0b8e115c6788af90902046a00cc0210032007427b84df001a00a200cc027001a0084197841b0016066c366868f0d96178400680191bd100a66ac80290272040a014cd591e4a17f411a82968043006c1d8801d0f0a00f40cd86cb0bc21b14342866f005200dc018844d03562ca4248908f08ae14742a49023004100f600d801d0f0a0024286844d00462ca41d280ab0a7e08840c2403782d60202018c023024900a63fc802304060d8a010ce3300e10076006893a8037003477c400b8ade002c0148031001a006c8228ef8803700c4006800b005215bc00d8509208620b200dc031001a008400d801d0b4225647d680e71fc500c600d8021003a002c01185a30b3e16842cc858b09ea0eb401889d71426267c4da829f027d00c62cc800b00521f0c28840218052002c2b787fb0042003400e800b0046168c2cf85a10b1600c401b8417024a074c1de803d12b20bc451b8ac1053604fa01ec021003a00dc20b80310052002c2d185a10ade41140a18a96806f00c4010800d0052002c2d1856f006e41140a18d82806f00c4010800d003a168c2cf85a10b1600dc006895903d20f5c22e8963126612c4819403799022564734895a806300a4005856f0a12410c010800d10cd0086005856f005200842849043006d006e00d80298b32168c00480291e620ec40054009801a0022014c0290b32002c1d88159130e16641d88159159e047a014c0291d86002a014c029001616640188127130a2b3c45740318b32002c01180290b420eb42cf84f50b46162c018899f1402275c37388da80631264011803112722b3c1b040298016008c2cc85a1075a167c27a85a30b160bdc4cf8a01024e126476189d706aa086c4da401d8b3200747ce801d001a254a00ec01d004f0034792401d8016007456785991f05007600580230b32168c2cf85a1003a13d41d689e7148a2bf41d78904803b007400585a3001a00240a1844d0ade380c4a9401d801a37aa00dc00b0ade1fea005c0270016007483282f10036009c0058599003a162c2d785a320ca04344ef84df02b21b2c2f086e1119900762d18027021a002c004801b0b42162c01485af0d961b342f0868f007a007402989ed138215242a88481090e147413d827f08ae11640c78193024a038c493401d804e002c2d1810d007a374401385a3021a00f417c80290b16006c2d7801d00820bac20686c30c820a6c60b82f109d9010600582f1158900f62c5801b004e002c01485af003a168c2d0804100a6002414b86cd0d1e1204243816f0d961784362866f0cce15242a8851d1832097405d83151a221ccc4dd8353059e38641bb803d1ff5010600e80270b16006c00580290b5e1b0c32086c50cde168c00485a100820f9c07482f105d60aac5308059182e13b4197405985e21ddc2768a3a808301040ec83bb19020f841788375158100a62d18027021a00a4005807109be29ea014c0270b460434178800b1b06002c26f8a70803b168c013800b001200a4086801b0b42162c02c85af0d9a1a3c00e805b1a5a381a02dc5a3004e04340058232803b01642d18027001600242858029003616842c58577098216ac0ec805b003a12b4092401d8b561b14337801d01ca1ff42d586c50d0a0ef402e82f111020bdc214895480bb21144dd84291d71016e366868f0d8a1a1433782f9003a016c0bd8c6880b73ab44de4059804e002c19740298aee15e454985bf1bdd009e00d8599004e279c014815900b2137c50940598b32167c27a85a113ea125485983a713ad00a62cc85a30b3e13d4013832d11b6279c2d089f5133e014c2bb8029125e09f402d89d700b21a1c358854b0a3a) (ReplayFast.packedGroup 6 0xb7458b802080330074006801900020ec44e2401d801a006421a856f0ae604ec207401980020064006856f07220ed42aa875f0b9100660008555001a0194000800309b6151c00485850b120ed402f8279000e423c1838b2d12120b7401780211776001411787f2802b0e2c2e9401197c200540ed40038b1200041d883a70012161c2b8856f0b0a16dc00c8007003a136c1048cb309ea00440e283ff049a37fc001893912e2259c4c1892f14860a6c19e8134803b006400083b50ade15cc0c484db0412007c4ab83a2803300041d883b5001a15bc0098019142a0c3c0c685c8802b04545e440138aaa0002006c56f1ede0002001c009035e2d3c5a58231169900062b78db70002161c2c28003172e00e42724003802a000c0008009003a0034013802b0052004c2f3802d1716342c5c3402d801200dc5cf820d00ad004e00485b7049a195c68a802d006216142c4821103f6004c5d18b9d1dae19dc02a823107ea2eac2738f8b091a02044c0402d80122e2c5c38b89041e0702015c02b0bce195c68a802d001200ec018cbbf173e2ef4195820d006100ee10881fb00262e8c1958677069a2eac1c585c51759009e0008003002a00740068027039a345c014802b0bce195c5bf80b717922f1c6de867707162f3c2e28bd0805700248688b7d006e2dea014c0c50e21009e13980090b6e093401585e70052434400485b90b0e16142db803716fa05fc0ef8027127500de1088346805700242db824d0cae00b40158bb3176a19dc1958bb7069a0e2c2e28bb8805b2e4c5c8832b0cee0d345cc838b0b8a2e6a015c657008a00240df802b177e2ef41958ed705ae0fd41fd80c916d20b2463a402b842202e412b823100a217bc31a9051050d00762618d52802b16142c380150986139200acb3f167a000459a8b4300122ce400185870ae215bc2c28015166e3bf413b801d0416197a00eced7193619dc0858b41168a0ecc0c68770802b000459a80030012161c2c285b7003a0e9459d80430582093400a82dc803b16142c384e500022cd45a18573006e02cc72c81151675004e0048bbf03f62e92001cd530986000400485850b12000c5c58b3517262e3c5cb80b9008a096c0068b910656004c5cc80290bce195c68a8c9b1dae0d345ca83f507f60e2c5b28b9b09a62e1c107801d038222ac1588b89074a13ec22f4029801207445c5401382f20e2401486768007354c004856f00062ce4009820b007e2cda009c003167a354c59f8009167200e426185710ade004c26a8b3703f6189c330867719363b5c5a28b4107f6042c0348b31076600ea009c56f007d000e6a984c3001200b40018bbf17aa084405c825b00a2179c2f78d150c6a07ec5d284d317ca041c0098bb517c6019c13686fb064a2e0c168893a800700b40228d530072130c004800317a62ef412d8211017201442f386571a2a00ac5ee81fb1746134c5ef838b06a20b94085848d170100ae0bc802a800700b42618009065600f4020820d17762e7c2698bc507160d3433085f121a22df408c8b591202000c24683f71785010601684c30012015c2f386571a2a0d34018838b173e134c5e2403d865600b4261856f042202e402885e70cae345433b8c9b069e0fec08583b3006200f401fc4d30b9100f62b8856f09aa2e9c5d58b6700d200ee0c585428073130c0048b4317822f84016821101722f6c028832b0bce195c68a834d07162fac2698ba9006306f4046402b87120b6a009c179071a0b6a006c00d167a00e459a40018076161c2c284e5000203fc261858703e21f3401880090b6e004c08e803d038a2c5c625826d05621bec4b68105005500f607f811d018a15c42b785750b0a13541c9862505a60b740d1854280572fa45778b608027161c76e81f10f9a00242dc85710ade15d42c285890b6e3fac6e48ed30232135407a81c70e620e4c06083b709221be416988ac800316142c3803109ca130c0f8822f1dba1f3400485b90ae215bc2c485b700263fac6e48ed3022a046426a8b6701ea071c3988b6916c60e4c00080c1076e124418986f916d5004e2c285870062139426181f1045e00242db801316ba2d545ac802f00560b7408b8311064a000406b8b56805700245ac82b1058a00745ab40138b0a161c01884e509861f3400485890ae600ac72c8b7116de2db45b4811d07c6000c062896f091a060466988ab1606418c06e82830832004a015c02b0b0e3b740f88009022e00fc15882c5007a2e8c00e8bbc807f08bc00485850b6e0b7401f8311064a0fd406b8003175200045e0403d8056002415882c5007a2ea400e8bc0807b0f8c01e403f8012161416e8c75064900f62c4803c807700c42c385850b122cfc59e832b1dba13945a184c300762cc408a8b2f07c6000c1fa83f7168a062c088803d85aa3c9201dc5871dba07c400485890b6e0fec001834f165e19746e48ed30c1a03d44cd8153166500c65e380090b0e15c42b785850b1206745dd8b3b005e13942618bc9179a00c400284d5041e342c38585e7070e195c68a8bcb1dae07041fa8bb111560e9414e403180122eec05c8d551d362f4200ec20f04b207f46854015873e077a006c02f005a2e42004c0150012229c01d400980123b3401d801d0ade012c2e44009801200f42dc8b2909b6003463c822f0152025426180310ae215bc26a851d007e))) (q (ReplayFast.packedGroup 6 0xac003802900c200b4006802f0002005c02680430072322c023804a8003130c13d8005002e010c02980250002002470d81d9109100060018017004a001402984af04fa008413d8011082a00c484a851d0a3e00ec01e8d8f024e11dc61a80010a1a2c5a000c01700920002004c6930d3619fc3478d2b0a3a3fcc01e40038012000c00b8061000a00d403983eb003223ec005400f85e2003a00bc017006a008a007c2eb003d002e007800a8003009c0004005800a0002026c00f0641012e0a780008093003c2004047801e029a021c561000101060078d58807f003c49d403d9f36000201dcce9000100e60078738806f166c00040358b320002018c00f18a900be00789c2805b003c4e3402b801e232a014c00f13810096007898a804716d40004021801e246a00fc00f144100760078a6a8037003c536401785b2000200ac00f11bd0046792800f9d060002006c4dd0001002e2fd80770daa3af2001c4510005001e2708000800708fc000c0510002004c02a40018006012402a800107ea015c006847d0142001c00d801d002a01a402c8017001a000422c83f50046000c01b8ef7003e013401c4007801a00041fa8023002e00f401b8ef71fae01bc28b902b000d000602d80550006009400182eb00ae008c0058061007a010c01b805100521b4440785cb0a3a0c2418380010036003c286809f006a013c01090411e4e1d14031805900ba088c12f80070cda06ec00880df02b9000602b8029101e00e4368851d0046014401b8043007a000402c84991f8e007a000c4e700ae008c00585cb060e0c24368851d0fee1d1403180010056001c85685571a263982015c33d07b10006407806700d20002014c023006e00f422b805f077a00a400d8ce5112a1a2402c866909b201c4677402988f2010c02b84770e8a008c01b805f077a0144001800f0a1a00d41928f27060a17140ec802100721f3c688829f1b82001c7438058804b0bac01f40239f260124001400d80ae015400b800d00a5005e175800380aa015c006800300c200bc00d8051002e016424c851f00c200bc050802d1f8e008a00bc003003600c4028802500e600ac3fb8a810b3e1364011803b000e0cf40f281d5002e1e5c072806900d6069a012c59f0006006c018805100c200bc07c803b0082009400380290056008c78886950d5e152428e85c71cf606a42198194805319cc0034025808203e42ab8ff500d2012c7eb400380ae003428680790062015c007807b000601b4286807b000600a40508025009601d401a802102b603cc07b8f27051e19b44e940258a1a0184017813d01f201ec0058311004a1a2c31c80470d1a1ac40944075805201d40254047814200b4286807b00560ef401d8671008e0d7c00384a11a7e3d4a023c023014200ac01d802901ca03ac0238075806a01d46b640478cf21914016806101f200ac1de803b005e0054020804b02ce016422c90251bda022403286f1080a126c24e825b050a011a03dcda500a101e6286800300d2014203bc0c71d7901ce1f680511d060a22038c33d000d01be034800280c7018c5f6400d848e0142000c59f0b8e00342a0800080db108c22a4069888e0492033c3d10249009e033802680cb1654675405d84e2066202dc05d00b5005600a8a5c80c3138c02e405f88e2049202ec05700aa1b3c14882bb00a1001e0038ece80b7001c74f4059800e13d202bc00713910156003850680a3001c288404b800e2382024c00710a5010e003876e8083001c54d403f800e27d201ec00713ad00ee00389b48073001c4cf4037800e279a018c007150500be0038abe805b001c51a402b800e2a42014c0070f95009600387c48047001c479401f800e236a00dc00701a50006000836a80330f2c092400780363e4c003400d886e0492002c0051d0624ea002c019000a018c012800c800b007c3568f9b19d206340118cd31d06001200fc02b0912155c015846700323b740ce80291d06008c2cc802d003e33546098ef8805b0064015846708da3b744278029023900ae0148555072600642088e830b32172c84c84911b4616ec07a87f109c237241d98d9b023900a62aa839300320a64246848f018a42643ef87cd09ae1bf200cc01903063a0c69240198b320c0c00c824b102a00a43cc846d059500a674183030132025404b80230e5a3be200cc01906060092013c0ad0e0a4062012c44d0896166424780c115be12242e58f9b1ae2047200cc4dd0606098c3ef846b08da009404b823f0046166438483fd003205f409e847d19a6427401380e502be04ec08e40278ac2104474188df0322045418085611d0616a4014827711be1fb42b2802703a630dc2648c3a8053158474185a902e6237c013c8490fda159440b8c55084219ec33186570c3619340cb80730502307a012c0c101590006000815480430004089401f800202ba00ec0011c0500660009044802b000445b40138002224a008c0011ed50036000824880133e4c0a540059cba3be2001c5bd0003003400e8019000215bc2c2857300260ed42078003058607dc16e400380122cec5dd856f003215cc20783f5000600445e880150009007600c80010aaa36ca00cc0010ade0cc40068001076228541d383b50722006400485b90b0e15c42b785850b1216dc2b9818d184218cc382847b02d2001c21e8f7b004a) (q (ReplayFast.packedGroup 3 0x84c03287e5057a0b8c69584cd0172182c0ba81c307161b1a000c015000e010401f8001001a0ba44d78001000a0a0c004800a800b000c00082f505d201840028053002e002400689e5016226746638a170b2a03640098e970a3a2754349869b007600f434186410cea0bf422b901d056e0ae44f9812b0ad6109c02f400ba0363a5a004c009016a0002004c0010026002419e82948013000c0084001800600ac003802900c200b4008800d005e000424a8017009a009400280530012105401890950aa2147429385250d5e1ac435b803b007a1a54342862b0c8a1a3c17e845700be12cc71c8217090a0adc0b880328013) (ReplayFast.packedGroup 2 0x105e2000400182eb001a006a001c005000e000c00082eb0039001617880008007000c0088001000a005c00740058002005424a83af03f20eec00284b70d260bc40188037036900161d783bb077e0f040fc81e50b2a0a6c24a833f07c23d4c10a84b50c6e011431486430d3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23144 : (runProg 6 (evenMask 217) (s23144,get4 s23144 0) p23144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h104 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23144 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5395 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2207,(R Z6794 u68 68),Z2207,Z2207⟩,Z3413⟩,⟨⟨Z295,Z4982,Z295,Z295⟩,⟨Z1199,(R Z5539 u93 93),Z1199,Z1199⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7535 u108 108),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3732⟩,⟨⟨Z509,(R Z5151 u84 84),Z509,Z509⟩,⟨Z1556,Z5783,Z1556,Z1556⟩,(R Z2769 u125 125),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u71 Z740 71),Z5296,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1965 104),(R Z6318 u98 98),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2963 121),Z4338⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4912 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5418 u93 93),Z1053,Z1053⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z6835 u68 68) u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3498⟩,⟨⟨(R u71 Z327 71),Z5029,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z5561 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2538 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3787⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),(R Z5199 u90 90),(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5841,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2828,Z4231⟩,⟨⟨Z788,(R (R Z5327 u90 90) u93 93),Z788,Z788⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6410 u28 28),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4941 u90 90),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1108,Z5466,Z1108,Z1108⟩,⟨(R u126 Z2377 126),Z7201,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5067 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1372,Z5599,Z1372,Z1372⟩,(R Z2611 u98 98),Z3854⟩,⟨⟨Z654,(R Z5226 u93 93),Z654,Z654⟩,⟨(R Z1733 u36 36),(R Z6006 u68 68),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u127 Z2868 127),(R Z4275 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5346 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2093 57),(R Z6518 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 Z3255 127),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4961,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5510 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2429,Z7398,Z2429,Z2429⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R (R Z5104 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1453 30),Z5632,(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R u116 (R u100 Z2706 100) 116),(R Z4058 u90 90)⟩,⟨⟨(R Z702 u94 94),Z5245,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1905,Z6158,Z1905,Z1905⟩,(R u57 Z2939 57),(R Z4298 u90 90)⟩,⟨⟨Z877,(R Z5377 u90 90),Z877,Z877⟩,⟨Z2145,(R (R Z6638 u99 99) u108 108),Z2145,Z2145⟩,Z3335,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5400 u90 90),Z969,Z969⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z6802 u68 68) u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3424⟩,⟨⟨(R u7 Z306 7),Z4986,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1205,(R Z5544 u93 93),Z1205,Z1205⟩,⟨(R u104 Z2482 104),Z7582,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3738⟩,⟨⟨(R u76 Z523 76),(R Z5159 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u127 Z1589 127),Z5794,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2803 126),(R Z4150 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5313 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1995 7),Z6354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4348⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4922,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),(R Z5423 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3509⟩,⟨⟨(R u71 Z331 71),Z5037,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5566 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2550 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩,⟨⟨Z606,(R Z5203 u90 90),Z606,Z606⟩,⟨Z1659,Z5850,Z1659,Z1659⟩,Z2852,(R Z4256 u90 90)⟩,⟨⟨(R u76 Z796 76),(R (R Z5332 u90 90) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6434 u108 108),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3071,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z5474,Z1121,Z1121⟩,⟨(R u126 Z2386 126),(R Z7217 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579⟩,⟨⟨Z387,(R (R (R Z5074 u84 84) u90 90) u93 93),Z387,Z387⟩,⟨Z1384,Z5610,Z1384,Z1384⟩,Z2632,Z3861⟩,⟨⟨Z663,(R Z5230 u93 93),Z663,Z663⟩,⟨Z1782,Z6042,Z1782,Z1782⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z4281 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5350 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2112 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4968 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5514 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2434,(R Z7419 u108 108),Z2434,Z2434⟩,Z3675⟩,⟨⟨Z459,(R (R Z5108 u84 84) u93 93),Z459,Z459⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5735,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2735,(R Z4065 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5268,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1919,Z6190,Z1919,Z1919⟩,(R u57 Z2946 57),(R Z4304 u90 90)⟩,⟨⟨Z882,(R Z5382 u90 90),Z882,Z882⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6690 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352,Z4579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5405 u90 90),Z982,Z982⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6811 u68 68) u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3441⟩,⟨⟨(R u71 Z318 71),Z5014,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5549 u93 93),Z1223,Z1223⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7590 u28 28) u99 99),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3763⟩,⟨⟨Z545,(R Z5170 u84 84),Z545,Z545⟩,⟨Z1606,Z5804,Z1606,Z1606⟩,(R u126 Z2812 126),(R Z4182 u84 84)⟩,⟨⟨Z761,(R Z5318 u90 90),Z761,Z761⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6370 u98 98),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z3022 57),Z4358⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4929,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5427 u93 93),Z1077,Z1077⟩,⟨Z2332,Z7096,Z2332,Z2332⟩,Z3521⟩,⟨⟨(R u7 Z335 7),Z5054,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5570 u93 93),Z1341,Z1341⟩,Z2570,Z3828⟩,⟨⟨Z632,(R Z5208 u93 93),Z632,Z632⟩,⟨(R u1 Z1675 1),(R Z5962 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u127 Z2856 127),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z800,(R (R Z5336 u90 90) u93 93),Z800,Z800⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6454 u28 28),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4949 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),Z5481,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2393 126),Z7294,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u65 Z415 65),(R (R Z5080 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z5617,Z1392,Z1392⟩,(R u116 Z2643 116),Z3866⟩,⟨⟨Z680,Z5236,Z680,Z680⟩,⟨(R Z1790 u36 36),(R Z6062 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z4286 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5368 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2121 121),(R Z6566 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317,Z4438⟩⟩,⟨⟨⟨Z269,(R Z4972 u93 93),Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5518 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u127 Z2439 127),(R Z7497 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3710⟩,⟨⟨(R Z466 u12 12),(R (R Z5112 u84 84) u93 93),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5758,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2744 u54 54) u61 61),Z4069⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,(R Z6218 u108 108),Z1924,Z1924⟩,(R u121 Z2951 121),(R Z4314 u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5386 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2187 u98 98),(R Z6735 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3359,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4904 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5410 u90 90),Z1023,Z1023⟩,⟨Z2248,(R Z6817 u68 68),Z2248,Z2248⟩,Z3470⟩,⟨⟨(R u71 Z322 71),Z5022,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),(R Z5554 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2518 57),(R Z7596 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R u76 Z584 76),(R (R Z5194 u90 90) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1638,Z5818,Z1638,Z1638⟩,(R u126 Z2818 126),(R Z4192 u90 90)⟩,⟨⟨(R Z781 u12 12),(R Z5322 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4935,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1087 30),Z5435,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2344 u125 125),Z7179,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R Z5062 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5575 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2585 u54 54) u58 58),Z3833⟩,⟨⟨(R Z650 u93 93),Z5220,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1718,(R Z5986 u68 68),Z1718,Z1718⟩,Z2863,(R Z4264 u90 90)⟩,⟨⟨Z804,(R Z5342 u90 90),Z804,Z804⟩,⟨Z2083,Z6490,Z2083,Z2083⟩,(R u126 Z3205 126),(R Z4402 u93 93)⟩⟩,⟨⟨⟨Z194,Z4956,Z194,Z194⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2402,(R Z7353 u28 28),Z2402,Z2402⟩,Z3644⟩,⟨⟨(R u65 Z424 65),(R (R Z5085 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),Z5623,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u116 (R u100 Z2695 100) 116),(R Z3911 u90 90)⟩,⟨⟨Z693,Z5241,Z693,Z693⟩,⟨Z1897,Z6126,Z1897,Z1897⟩,(R u104 Z2914 104),(R Z4294 u90 90)⟩,⟨⟨Z864,(R Z5373 u90 90),Z864,Z864⟩,⟨(R u121 Z2128 121),(R Z6606 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323,Z4546⟩⟩,⟨⟨⟨Z289,(R Z4976 u93 93),Z289,Z289⟩,⟨Z1177,(R Z5534 u93 93),Z1177,Z1177⟩,⟨(R u127 Z2446 127),Z7516,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3719⟩,⟨⟨(R u76 Z479 76),(R Z5124 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5768,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2758,Z4098⟩,⟨⟨(R u7 Z725 7),Z5285,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6254 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2956 121),Z4328⟩,⟨⟨Z926,(R Z5391 u90 90),Z926,Z926⟩,⟨Z2196,(R Z6753 u68 68),Z2196,Z2196⟩,Z3384,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5397 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2210,(R (R Z6796 u28 28) u68 68),Z2210,Z2210⟩,Z3415⟩,⟨⟨Z296,Z4983,Z296,Z296⟩,⟨Z1200,(R Z5540 u93 93),Z1200,Z1200⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7568 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R Z515 u12 12),(R Z5154 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1577 u63 63),Z5786,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R Z2770 u125 125),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1966 104),(R Z6322 u99 99),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R u121 Z2964 121) u125 125),Z4340⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4914 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R Z5420 u93 93),Z1056,Z1056⟩,⟨Z2295,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u71 Z328 71),Z5030,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1251 57),(R Z5562 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2541 121),(R Z7649 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),(R Z5200 u90 90),(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5844,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2829,Z4239⟩,⟨⟨(R u76 Z790 76),(R (R Z5329 u90 90) u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6418 u98 98),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4382 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4942 u90 90),Z88,Z88⟩,⟨Z1114,Z5469,Z1114,Z1114⟩,⟨(R u126 Z2380 126),Z7202,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨(R u71 Z368 71),(R Z5068 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,Z5601,Z1373,Z1373⟩,Z2613,Z3858⟩,⟨⟨(R u30 Z655 30),(R Z5227 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1734 u36 36),(R (R Z6014 u68 68) u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u127 Z2869 127),(R Z4276 u90 90)⟩,⟨⟨Z833,(R Z5347 u90 90),Z833,Z833⟩,⟨(R u57 Z2095 57),Z6522,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3256 127),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4962,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5511 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u127 Z2430 127),Z7400,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3661⟩,⟨⟨Z436,(R (R Z5105 u84 84) u93 93),Z436,Z436⟩,⟨(R u30 Z1455 30),Z5633,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u116 (R u100 Z2709 100) 116),(R Z4059 u90 90)⟩,⟨⟨(R Z703 u94 94),Z5259,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1909,Z6174,Z1909,Z1909⟩,(R u57 Z2940 57),(R Z4299 u90 90)⟩,⟨⟨Z878,(R Z5378 u90 90),Z878,Z878⟩,⟨Z2151,(R Z6642 u99 99),Z2151,Z2151⟩,Z3337,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4700,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z5401 u90 90),Z971,Z971⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6805 u68 68),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3425⟩,⟨⟨(R u7 Z315 7),Z4987,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z5546 u93 93),Z1210,Z1210⟩,⟨Z2484,(R Z7584 u108 108),Z2484,Z2484⟩,Z3759⟩,⟨⟨(R u76 Z526 76),(R Z5163 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u127 Z1597 127),Z5796,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u126 Z2806 126),(R Z4154 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5314 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,Z4350⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4923 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),(R Z5424 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2321 u61 61),(R (R Z6997 u28 28) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3510⟩,⟨⟨(R u71 Z332 71),Z5040,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1294 30),(R Z5567 u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u121 Z2551 121),(R Z7738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩,⟨⟨Z620,(R Z5204 u90 90),Z620,Z620⟩,⟨(R u1 Z1663 1),Z5857,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 Z2853 127),(R (R Z4257 u90 90) u93 93)⟩,⟨⟨(R u76 Z797 76),(R (R Z5333 u90 90) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z2070 104),Z6438,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4389 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),Z5475,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7220 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R Z5075 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z5611,Z1388,Z1388⟩,(R Z2635 u52 52),Z3862⟩,⟨⟨(R u30 Z664 30),(R Z5231 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1787 u36 36),Z6046,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4282 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5363 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2115 121),(R Z6546 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4969 u93 93),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5515 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u127 Z2435 127),(R Z7491 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3677⟩,⟨⟨Z460,(R (R Z5109 u84 84) u93 93),Z460,Z460⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5740,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2740 u54 54) u61 61),(R Z4066 u93 93)⟩,⟨⟨(R u7 Z710 7),Z5270,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1920,Z6198,Z1920,Z1920⟩,(R u57 Z2947 57),(R Z4306 u90 90)⟩,⟨⟨Z897,(R Z5383 u90 90),Z897,Z897⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6698 u108 108),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3353,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5406 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2241 u99 99),(R Z6812 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3443⟩,⟨⟨(R u71 Z319 71),Z5015,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,(R Z5551 u93 93),Z1228,Z1228⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,Z3775⟩,⟨⟨(R u76 Z573 76),(R Z5176 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1614,Z5805,Z1614,Z1614⟩,(R u126 Z2813 126),(R Z4184 u84 84)⟩,⟨⟨Z774,(R Z5319 u90 90),Z774,Z774⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6374 u99 99),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3032 57),Z4360⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4930,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5428 u93 93),Z1079,Z1079⟩,⟨Z2334,(R Z7097 u28 28),Z2334,Z2334⟩,Z3547⟩,⟨⟨(R u7 Z336 7),(R (R Z5057 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1353,(R Z5572 u93 93),Z1353,Z1353⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3829⟩,⟨⟨(R Z646 u93 93),Z5211,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5966 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z2859 127),(R Z4261 u90 90)⟩,⟨⟨(R u76 Z801 76),(R (R Z5337 u90 90) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6462 u98 98),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u116 Z3106 116),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4950 u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1128 u94 94),Z5482,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2394 126),Z7298,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3633⟩,⟨⟨(R u65 Z418 65),(R (R Z5081 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z5618,Z1393,Z1393⟩,(R u116 Z2646 116),Z3868⟩,⟨⟨Z683,Z5237,Z683,Z683⟩,⟨Z1871,(R Z6086 u108 108),Z1871,Z1871⟩,Z2908,(R Z4288 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5369 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2123 121),(R Z6570 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318,Z4440⟩⟩,⟨⟨⟨Z270,(R Z4973 u93 93),Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5519 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u127 Z2441 127),(R Z7502 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3712⟩,⟨⟨(R u76 Z467 76),(R (R Z5113 u84 84) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5759,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2748,Z4078⟩,⟨⟨(R u7 Z719 7),Z5278,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,Z6222,Z1931,Z1931⟩,(R u121 Z2952 121),(R Z4315 u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5387 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6737 u68 68),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3373,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4905 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z5412 u90 90),Z1032,Z1032⟩,⟨Z2254,(R (R Z6829 u28 28) u68 68),Z2254,Z2254⟩,Z3471⟩,⟨⟨(R u71 Z324 71),Z5023,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R Z5557 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2521 57),(R (R Z7614 u99 99) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3782⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5195 u90 90),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1640,Z5820,Z1640,Z1640⟩,Z2821,Z4194⟩,⟨⟨(R Z784 u12 12),(R Z5323 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6398,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u121 Z3047 121),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4937 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5436,Z1088,Z1088⟩,⟨(R Z2345 u125 125),Z7187,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3568⟩,⟨⟨(R u7 Z342 7),(R Z5063 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R Z5579 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3835⟩,⟨⟨(R Z651 u93 93),(R Z5222 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1720,(R (R Z5990 u28 28) u68 68),Z1720,Z1720⟩,Z2864,(R Z4271 u90 90)⟩,⟨⟨Z808,(R Z5343 u90 90),Z808,Z808⟩,⟨(R u57 Z2086 57),(R Z6494 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3207 126),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4957,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2406,(R (R Z7358 u28 28) u108 108),Z2406,Z2406⟩,Z3645⟩,⟨⟨(R u65 Z427 65),(R (R Z5086 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),Z5625,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u116 (R u100 Z2698 100) 116),Z4054⟩,⟨⟨Z696,Z5242,Z696,Z696⟩,⟨Z1899,(R Z6130 u28 28),Z1899,Z1899⟩,(R u116 (R u104 Z2916 104) 116),(R Z4295 u90 90)⟩,⟨⟨Z866,(R Z5374 u90 90),Z866,Z866⟩,⟨Z2131,(R (R Z6614 u98 98) u108 108),Z2131,Z2131⟩,Z3326,Z4554⟩⟩,⟨⟨⟨Z290,(R Z4977 u93 93),Z290,Z290⟩,⟨Z1182,(R Z5535 u93 93),Z1182,Z1182⟩,⟨Z2449,(R Z7518 u108 108),Z2449,Z2449⟩,Z3725⟩,⟨⟨(R u76 Z481 76),(R Z5146 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5771,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2761,Z4102⟩,⟨⟨(R u71 Z733 71),Z5286,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1952 104),Z6294,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2957 121),Z4330⟩,⟨⟨Z940,(R Z5392 u90 90),Z940,Z940⟩,⟨Z2198,(R Z6779 u68 68),Z2198,Z2198⟩,Z3385,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5398 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2212,(R (R Z6799 u68 68) u99 99),Z2212,Z2212⟩,Z3417⟩,⟨⟨Z297,Z4984,Z297,Z297⟩,⟨Z1201,(R Z5542 u93 93),Z1201,Z1201⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7578 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R Z518 u12 12),(R Z5155 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u127 Z1586 127),Z5789,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2771 u125 125),(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u71 Z745 71),Z5308,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1975 u98 98),(R Z6334 u108 108),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 (R u121 Z2992 121) 126),Z4344⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4919 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5421 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6852 u68 68) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u71 Z329 71),Z5031,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5563 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2542 121),(R Z7674 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),(R Z5201 u90 90),(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5845,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2831,(R Z4254 u90 90)⟩,⟨⟨(R u76 Z791 76),(R (R Z5330 u90 90) u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6422 u99 99),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u121 Z3058 121),(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4943 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z5471,Z1115,Z1115⟩,⟨(R u126 Z2382 126),Z7204,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5069 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1375,Z5602,Z1375,Z1375⟩,Z2625,Z3859⟩,⟨⟨Z657,(R Z5228 u93 93),Z657,Z657⟩,⟨(R Z1736 u36 36),(R Z6018 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2874,(R Z4278 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5348 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2100 57),Z6530,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 Z3257 127),(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4964,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5512 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2432,Z7412,Z2432,Z2432⟩,Z3663⟩,⟨⟨Z440,(R (R Z5106 u84 84) u93 93),Z440,Z440⟩,⟨Z1461,Z5714,Z1461,Z1461⟩,(R u116 (R Z2714 u84 84) 116),(R Z4060 u90 90)⟩,⟨⟨(R Z704 u94 94),Z5261,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1911,Z6178,Z1911,Z1911⟩,(R u57 Z2941 57),(R Z4300 u90 90)⟩,⟨⟨Z879,(R Z5379 u90 90),Z879,Z879⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6650 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3339,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4702,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5403 u90 90),Z973,Z973⟩,⟨(R Z2238 u108 108),(R (R Z6808 u28 28) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3427⟩,⟨⟨(R u7 Z316 7),Z4988,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,(R Z5547 u93 93),Z1217,Z1217⟩,⟨(R u104 Z2489 104),(R Z7588 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3760⟩,⟨⟨(R u76 Z529 76),(R Z5165 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u127 Z1598 127),Z5797,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u126 Z2807 126),(R Z4158 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5316 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),Z4352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4924,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u93 93),(R Z5425 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2323,Z7082,Z2323,Z2323⟩,Z3512⟩,⟨⟨(R u71 Z333 71),Z5045,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1305 30),(R Z5568 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2556,(R (R (R Z7750 u28 28) u99 99) u108 108),Z2556,Z2556⟩,Z3823⟩,⟨⟨Z621,(R Z5205 u90 90),Z621,Z621⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2854,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z798,(R (R Z5334 u90 90) u93 93),Z798,Z798⟩,⟨(R u104 Z2071 104),Z6446,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4947 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),Z5476,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2390 126),(R Z7223 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨(R u1 Z392 1),(R (R Z5078 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,(R Z2637 u52 52),Z3863⟩,⟨⟨(R u30 Z666 30),(R Z5232 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1788 u36 36),Z6054,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2901 u40 40) u52 52) u54 54),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5364 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2117 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4432⟩⟩,⟨⟨⟨Z267,(R Z4970 u93 93),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5516 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u127 Z2437 127),(R Z7494 u99 99),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3707⟩,⟨⟨(R Z461 u12 12),(R (R Z5110 u84 84) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5754,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4067 u93 93)⟩,⟨⟨(R u7 Z713 7),Z5271,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1921,(R Z6202 u98 98),Z1921,Z1921⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4307 u90 90)⟩,⟨⟨Z909,(R Z5384 u90 90),Z909,Z909⟩,⟨(R Z2185 u108 108),(R Z6718 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4714,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5408 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2243,(R (R Z6814 u68 68) u108 108),Z2243,Z2243⟩,Z3445⟩,⟨⟨(R u71 Z320 71),Z5018,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R Z5552 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2509 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R u76 Z575 76),(R Z5181 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u30 Z1620 30),Z5809,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u126 Z2815 126),(R Z4190 u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z5320 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2018 71),Z6378,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57),Z4362⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4933,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1081 30),(R Z5429 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2336,Z7173,Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u7 Z337 7),(R Z5058 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5573 u93 93),Z1358,Z1358⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3830⟩,⟨⟨Z647,Z5213,Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5974 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2860 127),(R Z4262 u90 90)⟩,⟨⟨(R u76 Z802 76),(R (R Z5338 u90 90) u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6466 u99 99),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R (R Z3120 u108 108) u128 128),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4952 u93 93),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨Z2396,Z7306,Z2396,Z2396⟩,Z3641⟩,⟨⟨(R u65 Z421 65),(R (R Z5083 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),Z5619,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2665 u99 99),Z3875⟩,⟨⟨Z687,Z5238,Z687,Z687⟩,⟨Z1879,Z6102,Z1879,Z1879⟩,(R u116 (R u104 Z2910 104) 116),(R Z4291 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5370 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2125 121),(R Z6574 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319,Z4444⟩⟩,⟨⟨⟨Z287,(R Z4974 u93 93),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5532 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u127 Z2443 127),(R Z7512 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3713⟩,⟨⟨(R u76 Z470 76),(R Z5116 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5765,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2755,Z4082⟩,⟨⟨(R u7 Z722 7),Z5280,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6234,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z2953 121),(R Z4316 u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5388 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2189,(R Z6750 u68 68),Z2189,Z2189⟩,Z3375,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4907 u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5413 u90 90),Z1044,Z1044⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z6832 u68 68) u99 99),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3472⟩,⟨⟨(R u71 Z325 71),Z5024,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z5559 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2522 57),(R Z7627 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3784⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R Z5197 u90 90),(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z1649,Z5823,Z1649,Z1649⟩,Z2825,(R Z4199 u93 93)⟩,⟨⟨(R u76 Z785 76),(R Z5324 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u104 Z2058 104),Z6402,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 Z3048 121),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4938 u90 90) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5460,Z1103,Z1103⟩,⟨(R Z2346 u125 125),Z7189,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3569⟩,⟨⟨(R u71 Z362 71),(R Z5064 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z5582 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2593,Z3837⟩,⟨⟨Z652,(R Z5224 u93 93),Z652,Z652⟩,⟨Z1729,(R (R Z5998 u68 68) u98 98),Z1729,Z1729⟩,(R u127 Z2865 127),(R Z4272 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5344 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2089 57),(R Z6502 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4958,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5495,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2408,(R Z7359 u28 28),Z2408,Z2408⟩,Z3647⟩,⟨⟨(R u65 Z428 65),(R Z5093 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5626,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u116 (R u100 Z2700 100) 116),Z4055⟩,⟨⟨(R Z699 u94 94),Z5243,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1900,(R Z6138 u98 98),Z1900,Z1900⟩,(R u116 Z2917 116),(R Z4296 u90 90)⟩,⟨⟨Z868,(R Z5375 u90 90),Z868,Z868⟩,⟨Z2136,(R Z6618 u98 98),Z2136,Z2136⟩,Z3327,Z4556⟩⟩,⟨⟨⟨Z293,Z4980,Z293,Z293⟩,⟨Z1195,(R Z5537 u93 93),Z1195,Z1195⟩,⟨Z2454,(R Z7525 u28 28),Z2454,Z2454⟩,Z3727⟩,⟨⟨(R Z491 u90 90),(R Z5148 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,(R Z2766 u125 125),Z4110⟩,⟨⟨(R u71 Z736 71),Z5287,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1953 104),Z6306,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2961 121),Z4332⟩,⟨⟨Z942,(R Z5393 u90 90),Z942,Z942⟩,⟨Z2200,(R Z6780 u68 68),Z2200,Z2200⟩,Z3390,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4679,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5399 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2213,(R Z6800 u68 68),Z2213,Z2213⟩,Z3422⟩,⟨⟨(R u7 Z304 7),Z4985,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,(R Z5543 u93 93),Z1203,Z1203⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7581 u99 99),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u76 Z522 76),(R Z5158 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u127 Z1588 127),Z5791,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2800 126),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u71 Z746 71),Z5310,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4346⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4921 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R Z5422 u93 93),Z1072,Z1072⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6949 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R u71 Z330 71),Z5036,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z5564 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2544 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3803⟩,⟨⟨Z599,(R Z5202 u90 90),Z599,Z599⟩,⟨(R (R Z1658 u94 94) u128 128),Z5847,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2832,(R Z4255 u90 90)⟩,⟨⟨(R u76 Z795 76),(R (R Z5331 u90 90) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6426,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u121 Z3060 121),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5473,Z1118,Z1118⟩,⟨(R u126 Z2384 126),Z7216,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3577⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5071 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1379,Z5608,Z1379,Z1379⟩,Z2629,Z3860⟩,⟨⟨(R u30 Z658 30),(R Z5229 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1779,Z6038,Z1779,Z1779⟩,Z2878,(R Z4280 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5349 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2102 57),(R (R Z6538 u28 28) u98 98),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4966 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5513 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u127 Z2433 127),(R Z7413 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3672⟩,⟨⟨Z447,(R (R Z5107 u84 84) u93 93),Z447,Z447⟩,⟨(R Z1473 u61 61),Z5719,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2719,Z4062⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨Z1914,Z6182,Z1914,Z1914⟩,(R u57 Z2945 57),(R Z4302 u90 90)⟩,⟨⟨Z880,(R Z5380 u90 90),Z880,Z880⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6658 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3351,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R Z5404 u90 90),Z976,Z976⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6809 u68 68),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3430⟩,⟨⟨(R u7 Z317 7),Z5012,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5548 u93 93),Z1222,Z1222⟩,⟨(R u104 Z2495 104),(R (R Z7589 u28 28) u98 98),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3762⟩,⟨⟨Z531,(R Z5166 u84 84),Z531,Z531⟩,⟨(R Z1600 u93 93),Z5799,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u126 Z2809 126),(R Z4180 u84 84)⟩,⟨⟨Z758,(R Z5317 u90 90),Z758,Z758⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6366,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z3021 57),Z4354⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4928,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z5426 u93 93),Z1076,Z1076⟩,⟨Z2330,Z7084,Z2330,Z2330⟩,Z3517⟩,⟨⟨Z334,Z5052,Z334,Z334⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5569 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2560,Z3827⟩,⟨⟨Z629,(R Z5206 u90 90),Z629,Z629⟩,⟨(R u1 Z1672 1),(R Z5958 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2855,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z799,(R (R Z5335 u90 90) u93 93),Z799,Z799⟩,⟨(R u104 Z2072 104),Z6450,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4948 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z5479,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u126 Z2391 126),(R Z7254 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u1 Z398 1),(R (R Z5079 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5614,Z1390,Z1390⟩,(R Z2638 u52 52),Z3864⟩,⟨⟨Z679,(R Z5233 u93 93),Z679,Z679⟩,⟨(R Z1789 u36 36),Z6058,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z4284 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5366 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2119 121),(R Z6558 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R Z3263 u125 125) 127),Z4434⟩⟩,⟨⟨⟨Z268,(R Z4971 u93 93),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5517 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2438,Z7495,Z2438,Z2438⟩,Z3708⟩,⟨⟨(R Z462 u12 12),(R (R Z5111 u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5755,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R Z2743 u54 54) u61 61),(R Z4068 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5272,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1922,(R Z6206 u99 99),Z1922,Z1922⟩,(R u121 Z2949 121),(R Z4308 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5385 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6734 u68 68),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3357,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5409 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2245,(R Z6815 u68 68),Z2245,Z2245⟩,Z3469⟩,⟨⟨(R u71 Z321 71),Z5019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,(R Z5553 u93 93),Z1232,Z1232⟩,⟨(R u57 Z2512 57),(R Z7594 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R u76 Z578 76),(R Z5193 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1637,Z5814,Z1637,Z1637⟩,(R u126 Z2816 126),(R Z4191 u90 90)⟩,⟨⟨(R Z780 u12 12),(R Z5321 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2019 71),(R Z6386 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57),Z4364⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4934,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z5434,Z1082,Z1082⟩,⟨(R Z2342 u125 125),Z7175,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3563⟩,⟨⟨(R u7 Z339 7),(R (R Z5059 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),(R Z5574 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2584 u52 52) u58 58),Z3831⟩,⟨⟨(R Z649 u93 93),Z5215,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5978 u68 68),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,(R u127 Z2862 127),(R Z4263 u90 90)⟩,⟨⟨(R u76 Z803 76),(R Z5341 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z2080 104),Z6482,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 Z3204 126),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4955,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1132 7),Z5490,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,(R Z7322 u28 28),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u65 Z422 65),(R (R Z5084 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z5621,Z1427,Z1427⟩,(R u116 Z2694 116),Z3881⟩,⟨⟨Z689,Z5240,Z689,Z689⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,(R u116 Z2911 116),(R Z4292 u90 90)⟩,⟨⟨Z859,(R Z5371 u90 90),Z859,Z859⟩,⟨(R u121 Z2126 121),(R (R Z6602 u98 98) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321,Z4464⟩⟩,⟨⟨⟨Z288,(R Z4975 u93 93),Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5533 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u127 Z2444 127),(R Z7515 u99 99),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3716⟩,⟨⟨(R u76 Z477 76),(R Z5117 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5766,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2757,Z4086⟩,⟨⟨(R u7 Z723 7),Z5283,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6238,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2955 121),Z4317⟩,⟨⟨Z917,(R Z5390 u90 90),Z917,Z917⟩,⟨Z2194,(R Z6751 u68 68),Z2194,Z2194⟩,Z3382,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4908 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5415 u90 90),Z1046,Z1046⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6833 u68 68),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3477⟩,⟨⟨(R u71 Z326 71),Z5027,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5560 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2535 121),(R Z7643 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3786⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5198 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1653 u94 94),Z5825,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2826,(R Z4200 u93 93)⟩,⟨⟨Z787,(R Z5325 u90 90),Z787,Z787⟩,⟨(R u104 Z2059 104),Z6406,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4939 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5464,Z1105,Z1105⟩,⟨(R Z2347 u125 125),Z7193,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z363 71),(R Z5066 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R Z5584 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u116 Z2599 116),Z3840⟩,⟨⟨Z653,(R Z5225 u93 93),Z653,Z653⟩,⟨Z1732,(R (R Z6002 u68 68) u99 99),Z1732,Z1732⟩,(R u127 Z2866 127),(R Z4274 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5345 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2091 57),(R Z6506 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 Z3254 127),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4959,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5501,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2428,(R Z7384 u108 108),Z2428,Z2428⟩,Z3649⟩,⟨⟨(R u65 Z430 65),(R (R Z5102 u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),Z5627,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u116 (R u100 Z2704 100) 116),(R Z4057 u90 90)⟩,⟨⟨(R Z701 u94 94),Z5244,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1903,(R Z6142 u99 99),Z1903,Z1903⟩,(R u116 (R u104 Z2923 104) 116),(R Z4297 u90 90)⟩,⟨⟨Z875,(R Z5376 u90 90),Z875,Z875⟩,⟨Z2138,(R Z6626 u98 98),Z2138,Z2138⟩,Z3333,Z4558⟩⟩,⟨⟨⟨Z294,Z4981,Z294,Z294⟩,⟨Z1197,(R Z5538 u93 93),Z1197,Z1197⟩,⟨Z2461,(R (R Z7527 u28 28) u108 108),Z2461,Z2461⟩,Z3729⟩,⟨⟨Z493,(R Z5150 u84 84),Z493,Z493⟩,⟨Z1554,Z5780,Z1554,Z1554⟩,(R Z2767 u125 125),Z4114⟩,⟨⟨(R u71 Z739 71),Z5293,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1954 104),(R Z6310 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2962 121),Z4334⟩,⟨⟨Z954,(R Z5394 u90 90),Z954,Z954⟩,⟨Z2204,(R Z6782 u68 68),Z2204,Z2204⟩,Z3412,Z4630⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23144 ok23144)
