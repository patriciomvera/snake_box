import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s33533 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036977159) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 9150666019036560490540) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1035940071595622476) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 1130534359763107882) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 981868287690801176) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 8486511179185817124916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 186922681532436) (lf 9371972933313251541088) (lf 186922681532436) (lf 186922681532436)) (node (lf 69826438225983) (lf 90166933094408) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230220957885309074) (lf 7527091322972686172188) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686353) (lf 1116992771199942710) (lf 16174686353) (lf 16174686353)) (node (lf 69825364451407) (lf 1103478675124649996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 738672809240461334) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 9372026939125384740892) (lf 15944730714125) (lf 15944730714125)) (node (lf 532525) (lf 1144046255204073530) (lf 532525) (lf 532525)) (node (lf 62129454243941) (lf 1130525562596212762) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277151) (lf 855777393057972266) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106663500726404) (lf 7526974227183351070744) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148056227) (lf 918833285130829876) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 1035944469642133588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 138002266783818) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 8265105198911463276568) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 918834384642457654) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761431) (lf 1117019159479009382) (lf 1761431) (lf 1761431)) (node (lf 17248952545) (lf 675616914483101708) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782161559) (lf 1080949679992553500) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557072917) (lf 954875276826345530) (lf 3557072917) (lf 3557072917)) (node (lf 140202699579551) (lf 1130493676355878932) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 738675005847797786) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 819749694476828716) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 116555346772032) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676909) (lf 1103492970118201376) (lf 15906676909) (lf 15906676909)) (node (lf 3391851) (lf 130854232637544) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 9150359763266782461976) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1026919677798383668) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8855446079352376918102) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 1130534361105285182) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080947480969691160) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 1026920777310011446) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 134700912082952) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 675621314945531924) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527685128) (lf 8486421093999130017820) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107957927) (lf 1117009263874179130) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181475939) (lf 1103469879702585366) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 828755800662294560) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 918828887084367916) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 1117012562409111616) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 110621361574202983892762670) (lf 1130514568150859812) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 8855256894083166552088) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508069) (lf 8412670159695316156468) (lf 12416508069) (lf 12416508069)) (node (lf 5839151171) (lf 9371954915616207143002) (lf 5839151171) (lf 5839151171)) (node (lf 16712130745) (lf 909804095508938760) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321931657363) (lf 9150359765465805717532) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446959) (lf 8412679167994082541622) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101305037) (lf 16442327048) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 101165002522644) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 9371927859933582409756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 123152416636986) (lf 12416639129) (lf 12416639129)) (node (lf 1603336999258325028) (lf 1103503964563554326) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 855774094523088932) (lf 3244369) (lf 3244369))) (node (node (lf 87046200935750735069642768) (lf 8043744281021662281772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953868503918561476612) (lf 131948912394304) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856716849) (lf 137999850012710) (lf 62129856716849) (lf 62129856716849)) (lf 85766202163207)))) (node (node (node (node (lf 286727) (lf 7114063879) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 819754092523339828) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1080976068272013388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 1130507971886301232) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 83569997774872) (lf 1695919) (lf 1695919)) (node (lf 11678351531) (lf 8486529193584326639668) (lf 11678351531) (lf 11678351531)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 140204310388959) (lf 96764002959368) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 8486322014807327686684) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 9372062982216054931510) (lf 3959857203) (lf 3959857203)) (node (lf 105785658228184424664121374) (lf 134699570298892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 792716004769005590) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 7527082324569524437036) (lf 88521223397517) (lf 88521223397517)) (node (lf 368669) (lf 1008918473160097856) (lf 368669) (lf 368669)) (node (lf 1621361843598311524) (lf 1103472079396962336) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408225) (lf 855780693203468336) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 8486204919017992585240) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 1008905279020417076) (lf 125906229436579) (lf 125906229436579)) (node (lf 129756131049612) (lf 1080980466318524500) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007269) (lf 138003608961118) (lf 2007269) (lf 2007269))) (node (node (lf 96767761850508) (lf 8412724187497681911832) (lf 96767761850508) (lf 96767761850508)) (node (lf 792728653582860428) (lf 1008906378532044854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843415) (lf 1117024657037197418) (lf 1843415) (lf 1843415)) (node (lf 3195139) (lf 828750301761896460) (lf 3195139) (lf 3195139))) (node (node (lf 819742003801809042) (lf 954848888547180572) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101716973625493) (lf 1035940071326974010) (lf 101716973625493) (lf 101716973625493)) (node (lf 9371954918371161129118) (lf 1130500273425743892) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 101165405077530) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 94562295431212) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 981902372551442496) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 62129856929895) (lf 1130525562998865952) (lf 62129856929895) (lf 62129856929895)) (node (lf 3285391) (lf 909831585313407038) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188959098322862084) (lf 7527082313574408159256) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 1116991671687970868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 9150611998930776129622) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 134703731245130) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 1116992771199598646) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 134701314785288) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 720657309608706068) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 8486457122796149047324) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 1026938369496236090) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181459523) (lf 1103473178237517846) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935))) (node (node (lf 18144022470681) (lf 1008900880973955116) (lf 18144022470681) (lf 18144022470681)) (node (lf 6644342851) (lf 123152416636992) (lf 6644342851) (lf 6644342851)) (node (lf 140203907735759) (lf 134701181108260) (lf 140203907735759) (lf 140203907735759)) (lf 3539321))) (node (node (node (lf 112711552835717) (lf 954846689523875864) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882275492) (lf 9371900851529957670964) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916739) (lf 1035947768177016922) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 81370839941128) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283283) (lf 7527082315773431414812) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446929) (lf 9371909859828724056118) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832738461) (lf 16442523656) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 855765298430066708) (lf 3277077) (lf 3277077))) (node (node (lf 120407194837147) (lf 8855446047466539712540) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 125351439925306) (lf 16711622809) (lf 16711622809)) (node (lf 134155788370084) (lf 1103512760656707606) (lf 134155788370084) (lf 134155788370084)) (node (lf 3424597) (lf 828759099599880230) (lf 3424597) (lf 3424597))) (node (node (lf 123705863938201) (lf 963864885371519020) (lf 123705863938201) (lf 123705863938201)) (node (lf 1761475) (lf 1144046255204073536) (lf 1761475) (lf 1761475)) (node (lf 1657386792259289136) (lf 1103512761730449446) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 98960341893131)))) (node (node (node (node (lf 548899) (lf 1144034160575987719) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8043600170231632674868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532354) (lf 8412679184486756958292) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056439) (lf 138000521101360) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 7822338305145354944536) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 1035926877456089140) (lf 26941055131685) (lf 26941055131685)) (node (lf 1540295949585891350) (lf 9371981942711529554020) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445881521099733975230) (lf 12348686344) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47832447000599) (lf 85766202408988) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 119852807749690) (lf 12282405043) (lf 12282405043)) (node (lf 140202833862871) (lf 137998105378828) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178789) (lf 101165136740374) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 8264952087519248678956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956091) (lf 1080976068271767616) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030076604459) (lf 1103475377931894816) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 12348686404) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 6641602569237720039448) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 1080962874132086836) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 138001460527166) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 9150593950447406153752) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 1080963973643714614) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 2040021) (lf 134699569741832) (lf 2040021) (lf 2040021)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675))) (node (node (lf 963870386419851410) (lf 1026906483658850332) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1098977826827436180) (lf 1144026463994478650) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332689952801) (lf 1130514567077117972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 101165405372442) (lf 3260721) (lf 3260721))) (node (node (lf 10805829787) (lf 981879282807029804) (lf 10805829787) (lf 10805829787)) (node (lf 139650796011694) (lf 117654858416192) (lf 139650796011694) (lf 139650796011694)) (node (lf 69826572574823) (lf 1103473179177041956) (lf 69826572574823) (lf 69826572574823)) (node (lf 3482023) (lf 1071961172301643838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 8486313005409049673752) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 8265060178308352278580) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192721) (lf 1117010363385987158) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 16442523728) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 7527046286976412385308) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 9150503894947532996662) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029609626) (lf 138000520839176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 747678907372978196) (lf 3195149) (lf 3195149))) (node (node (lf 10805780629) (lf 8265105201110486532124) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 1144031961552699450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 1103478675795738646) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 101165808025632) (lf 3227973) (lf 3227973))) (node (node (lf 18143888220177) (lf 1080958476085624876) (lf 18143888220177) (lf 18143888220177)) (node (lf 14161633475) (lf 125351439925312) (lf 14161633475) (lf 14161633475)) (node (lf 1144046262788341934) (lf 1103478676869480486) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3359103))) (node (node (node (lf 918828891648401540) (lf 1035911484024504344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12349472932) (lf 8486466143189543338036) (lf 12349472932) (lf 12349472932)) (node (lf 14698569923) (lf 1117012562409242714) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 82470351585288) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190661) (lf 8412526031313100505116) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678096) (lf 9371954895824997842998) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332690034767) (lf 1103464381473275916) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 81370840432660) (lf 3277079) (lf 3277079))) (node (node (lf 981871590655615122) (lf 8855464061865049227292) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959775259) (lf 126450951569466) (lf 3959775259) (lf 3959775259)) (node (lf 61029942616103) (lf 1130494776270176282) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408215) (lf 101166210482214) (lf 3408215) (lf 3408215))) (node (node (lf 1008894837821472912) (lf 8486529189186280128556) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1892567) (lf 8412679180088710447180) (lf 1892567) (lf 1892567)) (node (lf 1153054011731837104) (lf 138001058709546) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1144014369366392843)))) (node (node (node (node (lf 1597573) (lf 6641530511643681980440) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 819754095341912116) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 138000521297968) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 8486457120597125791768) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 9150666023434607001652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 9150666049822886068324) (lf 14430134423) (lf 14430134423)) (node (lf 17249067249) (lf 104458973855752) (lf 17249067249) (lf 17249067249))) (node (node (lf 84023517546408279848181766) (lf 981870486714007580) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 7114063930) (lf 12282388627) (lf 12282388627)) (node (lf 140202699612375) (lf 1130488178797658132) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162407) (lf 855766399552307222) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489035404) (lf 8855247897879028072492) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576148511) (lf 981901273039798336) (lf 34638576148511) (lf 34638576148511)) (node (lf 16175177957) (lf 134702523744288) (lf 16175177957) (lf 16175177957)) (node (lf 3506533) (lf 999910180299456586) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 7822194189957278826520) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 954862082686713908) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 1130525565012131902) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 9150611964845915668504) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 954863182198341686) (lf 4228259887) (lf 4228259887)) (node (lf 2039961) (lf 134700240912392) (lf 2039961) (lf 2039961)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 1116978477548437532) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 1026937269984591930) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321377) (lf 134700107366420) (lf 15101321377) (lf 15101321377)) (node (lf 3506485) (lf 8191093047033168429088) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 94565114003500) (lf 10671579287) (lf 10671579287)) (node (lf 4362592305) (lf 1008926169741606976) (lf 4362592305) (lf 4362592305)) (node (lf 61030076833839) (lf 1130500274499485732) (lf 61030076833839) (lf 61030076833839)) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 819738698957897752) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503646887) (lf 9150503893848021368884) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1103512765488545886) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46731190509573) (lf 8412490002516081475612) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040452263) (lf 954863183674900534) (lf 16040452263) (lf 16040452263)) (node (lf 14832853205) (lf 138001460477960) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 792714905257377812) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 9150548916650155622428) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1117012562409111610) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139264581) (lf 1130507970141470742) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260747) (lf 855771897110446112) (lf 3260747) (lf 3260747))) (node (node (lf 35736342700049) (lf 8412670155297269645356) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042086981) (lf 126450951569472) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144045712428351662) (lf 1130507971215212582) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473791))) (node (node (node (lf 385055) (lf 1143997876692008984) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 8265123228703135580212) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 9372063002007264231514) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 909815090625380360) (lf 2007261) (lf 2007261))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 9150611981338590085174) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701911) (lf 1130491476795719692) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 720658409120333846) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 1080949679992946716) (lf 1286173) (lf 1286173)) (node (lf 483381) (lf 131948912394298) (lf 483381) (lf 483381)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3391835) (lf 8781505954281794551846) (lf 3391835) (lf 3391835))) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 140753663525040) (lf 138000118448170) (lf 140753663525040) (lf 140753663525040)) (lf 7114014731))))) (node (node (node (node (node (lf 155653) (lf 125351036977163) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 9372026947921477763116) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8855473095452583051340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 134702523875376) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 1008889885857677336) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 8855446060660679245876) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916693) (lf 9371981940512506298464) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563640414) (lf 101166210138120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822230218758660702340) (lf 7822239228152575868956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328720) (lf 1144014369366818870) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825364451359) (lf 1130500272888872972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293467) (lf 828753600967917590) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 6715425585324827770924) (lf 18143888187405) (lf 18143888187405)) (node (lf 532509) (lf 1144050653250650170) (lf 532509) (lf 532509)) (node (lf 66527500755045) (lf 134700510019610) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 8191210146121038413866) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 7895909108658213191704) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 954862082686664756) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104460) (lf 8855473099850629562452) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 16443179088) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 9150548914451132366872) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 954863182198292534) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 1144040757645885542) (lf 14967038103) (lf 14967038103)) (node (lf 1157564758855909600) (lf 675616915288408076) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 100615985488019) (lf 1116978477548388380) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 963882476215304250) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9371954918371161194702) (lf 1130494775867523092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162411) (lf 828753601236353050) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 7822239236948668891180) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1080980466318344256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906480301) (lf 1130514567882424352) (lf 15906480301) (lf 15906480301)) (node (lf 3441003) (lf 104458973904958) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 6715425574329711493144) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 1035926877187342388) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 9150593984532266614870) (lf 16040714443) (lf 16040714443)) (node (lf 17114800375) (lf 138004682096708) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 1116976278525526040) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1035927976698970166) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 137999446966280) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 693635711844433940) (lf 3178761) (lf 3178761))) (node (node (lf 1261025489527668744) (lf 8855355975473992138780) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107957911) (lf 1144030862041055290) (lf 101717107957911) (lf 101717107957911)) (node (lf 6778806339) (lf 1130491477466808342) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 7010528447911373914144) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 954857684640202796) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1144034160575987776) (lf 1597507) (lf 1597507)) (node (lf 140203907735783) (lf 134701180911652) (lf 140203907735783) (lf 140203907735783)) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 9371765728147973521432) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 8486457135990288580660) (lf 12416589991) (lf 12416589991)) (node (lf 5839151123) (lf 8855464095949909688410) (lf 5839151123) (lf 5839151123)) (node (lf 17249018041) (lf 792714901499052040) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516071190675) (lf 6715425576528734748700) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605713) (lf 8486466144289054965814) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101304989) (lf 16844980232) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 999900282278887444) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1080987063388209210) (lf 16711622839) (lf 16711622839)) (node (lf 1603338648727093284) (lf 1130525562327777302) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342673) (lf 855774096133701668) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919820304) (lf 8265105209906579554348) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940561512599404548) (lf 136347495776320) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454063665) (lf 1130525563401519142) (lf 62129454063665) (lf 62129454063665)) (lf 85766202163211)))) (node (node (node (node (lf 286731) (lf 7114063883) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1144026463994724428) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 134701986119728) (lf 2007267) (lf 2007267))) (node (node (lf 113261375897744) (lf 1080947480969347096) (lf 113261375897744) (lf 113261375897744)) (node (lf 11544125602) (lf 8855464075059188760628) (lf 11544125602) (lf 11544125602)) (node (lf 52232641470487) (lf 1035953265735155812) (lf 52232641470487) (lf 52232641470487)) (node (lf 140203773386943) (lf 104465953177608) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47830433718291) (lf 819740901202378780) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 112155286831162) (lf 3959873587) (lf 3959873587)) (node (lf 105785658223678075989245982) (lf 137998105182220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 855785094336987158) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 7822230229749414133804) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1026932871938015296) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 1130493677161185312) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440993) (lf 104465953521726) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 702645111867277336) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 1026919677798334516) (lf 12148121765) (lf 12148121765)) (node (lf 1062970472097464460) (lf 1117009263874359380) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007253) (lf 16443179112) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 8486511163792654336024) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 1026920777309962294) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2040023) (lf 1144046255204073578) (lf 2040023) (lf 2040023)) (node (lf 3219847) (lf 7453205258689818394636) (lf 3219847) (lf 3219847))) (node (node (lf 963857191877664914) (lf 963856087936139292) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1098979476296319140) (lf 112157300195386) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9371954918370892693662) (lf 134702523645972) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178801) (lf 909828290133966874) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 918828887084318764) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 1008923970718318656) (lf 140200551833775) (lf 140200551833775)) (node (lf 69826572574827) (lf 134700912672800) (lf 69826572574827) (lf 69826572574827)) (node (lf 3309935) (lf 999903577189777470) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1188963496369373188) (lf 7822230218754297856024) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 1144013269854847028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192783) (lf 9371972927815693402198) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783959) (lf 138002266128458) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944596496403) (lf 6715389547731715719196) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702695) (lf 1144014369366474806) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 137999849668616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 720657311219318804) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 954848890023739420) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841239) (lf 117654858416186) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 1130494776001740822) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 101165807730720) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749209) (lf 1026915279751872556) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663171) (lf 1080987063388209216) (lf 1663171) (lf 1663171)) (node (lf 140203907735727) (lf 1103512761596231716) (lf 140203907735727) (lf 140203907735727)) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 981868287690752024) (lf 112711552966797) (lf 112711552966797)) (node (lf 11812520100) (lf 8043744285419708792884) (lf 11812520100) (lf 11812520100)) (node (lf 14295916691) (lf 8855473103149164445786) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 792716001010696200) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657349) (lf 7822230220953321111580) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265136760400524181660) (lf 16845176840) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162391) (lf 81369229721620) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116994424628740248) (lf 1080989262411497530) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1099008066820260004) (lf 1130534358420930582) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473749) (lf 855785095410728998) (lf 3473749) (lf 3473749))) (node (node (lf 123705863938193) (lf 9150548925446248644652) (lf 123705863938193) (lf 123705863938193)) (node (lf 1892547) (lf 1144050653250650176) (lf 1892547) (lf 1892547)) (node (lf 132507192107185) (lf 1130534359494672422) (lf 132507192107185) (lf 132507192107185)) (lf 918833285130780679)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912394247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 8486466160781729382484) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023651) (lf 1103503966308384816) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 918817893981454360) (lf 3288473613) (lf 3288473613)) (node (lf 3288703019) (lf 8855473082258443518004) (lf 3288703019) (lf 3288703019)) (node (lf 1540295950055694358) (lf 1080989262411546724) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 9445881521099197104318) (lf 122058139484168) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832446984211) (lf 918820090991296540) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 123151745286202) (lf 12148170915) (lf 12148170915)) (node (lf 140202833862863) (lf 1130534357749841932) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 999900282413105174) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084564) (lf 8412526040109193527340) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356211759) (lf 1117004865827602496) (lf 35738356211759) (lf 35738356211759)) (node (lf 1630363545429098570) (lf 1130496975696117792) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391845) (lf 122058139484228) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 774702702684110872) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 1116991671687921716) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 8412697199984778100822) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 1130514569895690302) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 8486529178191163850776) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 1116992771199549494) (lf 1433647) (lf 1433647)) (node (lf 1745049) (lf 137998104625160) (lf 1745049) (lf 1745049)) (node (lf 3285391) (lf 101164465553420) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 1035913683047809052) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 963886874261880890) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 193520556818512) (lf 134700107169812) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309873) (lf 855768596964950042) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 1008900880973905964) (lf 10805829783) (lf 10805829783)) (node (lf 139650796011678) (lf 1080981565829988416) (lf 139650796011678) (lf 139650796011678)) (node (lf 69826572574799) (lf 1130494776941264932) (lf 69826572574799) (lf 69826572574799)) (lf 3506545))) (node (node (node (lf 352267) (lf 810731502924365848) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 8412634130898297126964) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502292496) (lf 9150666042126304673878) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 134706147213392) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 9371864823832450269238) (lf 12819226795) (lf 12819226795)) (node (lf 9224362949183415074970) (lf 16443179016) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 765693305882492948) (lf 3244301) (lf 3244301))) (node (node (lf 12416393365) (lf 8412679153700431380508) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1008926169741606970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 1130500273559961622) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 1071957877122252832) (lf 3162443) (lf 3162443))) (node (node (lf 35736342732825) (lf 1116987273641459756) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 1080989262411497536) (lf 15235375299) (lf 15235375299)) (node (lf 1080995317645164718) (lf 1130500274633703462) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 83569997725720) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1400875) (lf 8855401024664405458996) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1144034160576118874) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 101165404733448) (lf 2105581) (lf 2105581))) (node (node (lf 117110136316053) (lf 8486313007608072929308) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333661712) (lf 8486529194683838267446) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 69825498701915) (lf 1130485979237498892) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 1071938082557263892) (lf 3293463) (lf 3293463))) (node (node (lf 119857371906203) (lf 1035913683316555804) (lf 119857371906203) (lf 119857371906203)) (node (lf 34638576050203) (lf 1080990361923141690) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012188368994) (lf 1130496975293464602) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424599) (lf 999900283486847014) (lf 3424599) (lf 3424599))) (node (node (lf 1008894837687255184) (lf 9150611975841031946284) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15503843523) (lf 8486466156383682871372) (lf 15503843523) (lf 15503843523)) (node (lf 132507124990128) (lf 1130507971483648042) (lf 132507124990128) (lf 132507124990128)) (lf 4295442439)))) (node (node (node (node (lf 1335443) (lf 6715317487938654404632) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8855256909476329340980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921925) (lf 8486529211176512684116) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 1103512762401538096) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 954846691000483864) (lf 5435957257) (lf 5435957257)) (node (lf 3020251149) (lf 9372026952319524274228) (lf 3020251149) (lf 3020251149)) (node (lf 1827031) (lf 9372026978707803340900) (lf 1827031) (lf 1827031)) (node (lf 17249067233) (lf 104460584468488) (lf 17249067233) (lf 17249067233))) (node (node (lf 84023517546408279781031942) (lf 1008892084880883740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 819754100241744018) (lf 131948912050234) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245099679) (lf 1103469879568367636) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 909809593067536406) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 9150395803058917769260) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1008922871206674496) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175177933) (lf 138001058627616) (lf 16175177933) (lf 16175177933)) (node (lf 3359079) (lf 111063023288394) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 8412490000317058220056) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 963869282075672628) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 134702925938750) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1035911484293300248) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 963870381587300406) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867253227672) (lf 137998775795720) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3482023) (lf 6493929535256949604372) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 1144000075715313692) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 1035944469373550650) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304993) (lf 137998642249748) (lf 15101304993) (lf 15101304993)) (node (lf 3359031) (lf 738678306798600224) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 1080958476085575724) (lf 12819095707) (lf 12819095707)) (node (lf 4362592289) (lf 1026940568519524416) (lf 4362592289) (lf 4362592289)) (node (lf 69826438324303) (lf 134702523777060) (lf 69826438324303) (lf 69826438324303)) (lf 3252619))) (node (node (node (lf 80999653353768227677749252) (lf 819738699360550936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 9371864822732938641460) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 8486511200076538052698) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 1130534363252768862) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 8855392018564662329398) (lf 16040583343) (lf 16040583343)) (node (lf 14832853197) (lf 16442228744) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 9371909845535072895004) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639157) (lf 1144034160575987770) (lf 12416639157) (lf 12416639157)) (node (lf 57731139018789) (lf 1130514567211335702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391821) (lf 828753601907441700) (lf 3391821) (lf 3391821))) (node (node (lf 53328528744465) (lf 954857686116761644) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412128261) (lf 1080990361923141696) (lf 46734412128261) (lf 46734412128261)) (node (lf 1974385) (lf 137999849914406) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 647215) (lf 918817891968090136) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 9150566944242804670516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 186922681647172) (lf 8486529217773582450784) (lf 186922681647172) (lf 186922681647172)) (node (lf 1941725) (lf 87966299193352) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283269) (lf 9371756723147742019612) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 9371972910223507357750) (lf 11879686289) (lf 11879686289)) (node (lf 53332690001951) (lf 1130493675819008012) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 720658410730946582) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 1116978477548781596) (lf 18143888236565) (lf 18143888236565)) (node (lf 483373) (lf 136347495776314) (lf 483373) (lf 483373)) (node (lf 16577847527) (lf 137999044608026) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 792726999885283370) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 8486529206778466173004) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947)) (lf 117653516058635))))) (node (node (node (node (node (lf 286725) (lf 126450682822663) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 9372062976718496792620) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 138001058758704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 1026904284635594776) (lf 1433759) (lf 1433759)) (node (lf 95669055742114) (lf 9150593965840568942644) (lf 95669055742114) (lf 95669055742114)) (node (lf 14832803989) (lf 9150666047623862812768) (lf 14832803989) (lf 14832803989)) (node (lf 1720444884563640382) (lf 101166478606344) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230220957683957892) (lf 7896026204447548293148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 9150666024534118629430) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 1130507969470382092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 828755799991205910) (lf 3326235) (lf 3326235))) (node (node (lf 2214830101) (lf 810742494819418156) (lf 2214830101) (lf 2214830101)) (node (lf 434221) (lf 954875276826345536) (lf 434221) (lf 434221)) (node (lf 66528037642343) (lf 137999044902938) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342687) (lf 855777394668585002) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 8264843990133075312664) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 963869282075623476) (lf 99517413499043) (lf 99517413499043)) (node (lf 129757137707210) (lf 9150621005030519259220) (lf 129757137707210) (lf 129757137707210)) (node (lf 9224480056518695862450) (lf 16845832272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 9150566928849641881624) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 963870381587251254) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761493) (lf 9150666050922397696102) (lf 1761493) (lf 1761493)) (node (lf 3162371) (lf 828747003226963980) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 1144000075715264540) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 1008918473160097850) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265145767599913156766) (lf 1130496974890811412) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195179) (lf 765696603612069914) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 819749697295401004) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 1117009263874179136) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1080994217999302828) (lf 134700912476192) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3457387) (lf 999903577189679166) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9739988966106397196292) (lf 810731499703140376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 98963160563764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1827023) (lf 8486529212276024311894) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 138002265931850) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 9150666008041444212760) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 100062672191542) (lf 7449468967) (lf 7449468967)) (node (lf 1558295504352788506) (lf 134701180551176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 828750302298767380) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929301) (lf 9150503880653881835548) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091751) (lf 981902372551442490) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806307) (lf 1103472078725873686) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 7010555469509138186272) (lf 3277119) (lf 3277119))) (node (node (lf 8191210140627843104918) (lf 963864884029161516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 1026943867054456896) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058063) (lf 137999715794980) (lf 132507192058063) (lf 132507192058063)) (lf 3473785))) (node (node (node (lf 95118293049477) (lf 83567179153432) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589989) (lf 954862084163272756) (lf 12416589989) (lf 12416589989)) (node (lf 14430150867) (lf 9150612001129799385178) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284664) (lf 101165002031112) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626131) (lf 810733698726395932) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 8855401025763917086774) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804045) (lf 134705073340424) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 101165002719252) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 8486511165991677591580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 1117015860944044090) (lf 12416622745) (lf 12416622745)) (node (lf 134156258156770) (lf 134700241584150) (lf 134156258156770) (lf 134156258156770)) (node (lf 3375445) (lf 8781505953182282924068) (lf 3375445) (lf 3375445))) (node (node (lf 87046201075363972919787536) (lf 8412679162496524402732) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940565911115702276) (lf 139646433312832) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1657386792662138960) (lf 134701315325990) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 98959939239947)))) (node (node (node (node (lf 286739) (lf 139646432968715) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 7822239241346715402292) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 9150666036628746534988) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 1130514568956166192) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1116976278525181976) (lf 1187857) (lf 1187857)) (node (lf 11678343330) (lf 9150611980239078457396) (lf 11678343330) (lf 11678343330)) (node (lf 1540295950055694418) (lf 8855473108646722584676) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 9445881521099734106334) (lf 12348588040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30238650343447) (lf 8855256896282189807644) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 116553870213178) (lf 3691405347) (lf 3691405347)) (node (lf 140202833862875) (lf 1130525561656688652) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 101165136642070) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 7896017206044386557996) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 1035940071326974016) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076801099) (lf 1103473178908606496) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490145) (lf 1071961177267748926) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 8855139800492854706200) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 1035926877187293236) (lf 11611185285) (lf 11611185285)) (node (lf 1062970472097464460) (lf 1144030862041235540) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007221) (lf 134706147819630) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 1008889886529028120) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 1035927976698921014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761433) (lf 1144050653250650218) (lf 1761433) (lf 1761433)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 963870386017198226) (lf 981870486714056732) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1098979476296319124) (lf 1080976068271767610) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9371950412022486253726) (lf 138001058529300) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211569) (lf 101165405175834) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 954857684640153644) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 1026938369496236096) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129856929871) (lf 137999447556128) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408241) (lf 104460584615998) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188963496839159814) (lf 8264952076524132401176) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 7822338320538517733428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192781) (lf 8855473100950141190230) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783927) (lf 1130534361910591562) (lf 17114783927) (lf 17114783927))) (node (node (lf 29138736029715) (lf 774704901707366428) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 7822338321638029361206) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675210) (lf 138000118136840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 738671708118220820) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 8855392004271011168284) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 1080981565829988410) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 1103475377260806166) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 909828290536620064) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 1035922479140831276) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 1117015860944044096) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 1130534359360454692) (lf 140203773452495) (lf 140203773452495)) (lf 3219847))) (node (node (node (lf 774704907479523460) (lf 1008889885857628184) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12349391012) (lf 8265105214304626065460) (lf 12349391012) (lf 12349391012)) (node (lf 14698602707) (lf 9371981937213971415130) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 101165136265224) (lf 2056429) (lf 2056429))) (node (node (lf 99516339658901) (lf 7896017197248293535772) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 8412697182392592056374) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 134706147213320) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 909808493958610964) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 8486529180390187106332) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341803) (lf 1117018059967332410) (lf 4228341803) (lf 4228341803)) (node (lf 134156258156708) (lf 1130491477735243802) (lf 134156258156708) (lf 134156258156708)) (node (lf 3490133) (lf 101166210383910) (lf 3490133) (lf 3490133))) (node (node (lf 725166411895472272) (lf 9150566939844758159404) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1761487) (lf 7896161338824648720460) (lf 1761487) (lf 1761487)) (node (lf 141303419363505) (lf 1130500274902138922) (lf 141303419363505) (lf 141303419363505)) (lf 100059853537287)))) (node (node (node (node (lf 1204357) (lf 139646433312779) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 8412535051706494795828) (lf 55528894275619) (lf 55528894275619)) (node (lf 119860459299010) (lf 963886875604074580) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 9150503878454858579992) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 9150620987438333214772) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967038163) (lf 1117018059967381604) (lf 14967038163) (lf 14967038163)) (node (lf 9408965512754617893054) (lf 12348882952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 84022336846697872777953286) (lf 954848888547131420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 125351036977210) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862815) (lf 1103464382010146836) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227941) (lf 101165136936982) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084556) (lf 8486313016404165951532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 69823350956087) (lf 1144026463994478656) (lf 69823350956087) (lf 69823350956087)) (node (lf 1630363545429098538) (lf 1103478676466827296) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424613) (lf 130854232637508) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 774702703086764056) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 1144013269854797876) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 8486484176279750525014) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 134702925742142) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1026904285038542872) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 1144014369366425654) (lf 3288719403) (lf 3288719403)) (node (lf 2040033) (lf 134700106678280) (lf 2040033) (lf 2040033)) (node (lf 3293443) (lf 909828289194442764) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 85769021030428) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 981901273039798330) (lf 1499191) (lf 1499191)) (node (lf 193520556818464) (lf 137998642053140) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391797) (lf 84667764604954) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 1026915279751823404) (lf 12819112095) (lf 12819112095)) (node (lf 139650795946142) (lf 1117010363385823296) (lf 139650795946142) (lf 139650795946142)) (node (lf 69826438324327) (lf 1130496975964553252) (lf 69826438324327) (lf 69826438324327)) (lf 3359091))) (node (node (node (lf 614411) (lf 8855247886883911794712) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 8486421107193269551156) (lf 12282355879) (lf 12282355879)) (node (lf 12396716465226540220432) (lf 9372026971011221946454) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372063017957162926262) (lf 138004682096720) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29138736029701) (lf 7895981168451274506268) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040452267) (lf 8412670160794827784246) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956382669815962) (lf 16845832200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 828759098391920660) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 8486466129995403804700) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 119853881704506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1035953273856082082) (lf 134702523662358) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 855771894694527008) (lf 3195211) (lf 3195211))) (node (node (lf 53328528777241) (lf 1144008871808335916) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150531) (lf 1117018059967332416) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144046262788145326) (lf 134702523793446) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3408255))) (node (node (node (lf 918828892453707908) (lf 1080947480969297944) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 58827831877675) (lf 9150548929844295155764) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 9150666044325327929434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105565) (lf 84666958954504) (lf 2105565) (lf 2105565))) (node (node (lf 99516339626117) (lf 810733701947621404) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 1026920777712959542) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034719) (lf 1130488178260787212) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 828747003898052630) (lf 3326231) (lf 3326231))) (node (node (lf 119857237680274) (lf 8855473069064303984668) (lf 119857237680274) (lf 119857237680274)) (node (lf 32439015923739) (lf 1117019159478976570) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118798886) (lf 1130500273828397082) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 101166210678822) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 9371972904725949218860) (lf 1335331) (lf 1335331)) (node (lf 15503909059) (lf 963882477557563468) (lf 15503909059) (lf 15503909059)) (node (lf 1153054011731837104) (lf 138000118349866) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 4295442443)))) (node (node (node (node (lf 1597587) (lf 702645108646051864) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608674) (lf 9371765743541136310324) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535388921869) (lf 8855464092651374805076) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 1130534360165761072) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 8855392002071987912728) (lf 3288604689) (lf 3288604689)) (node (lf 3288703013) (lf 9372062981116543303732) (lf 3288703013) (lf 3288703013)) (node (lf 14967038103) (lf 9372063007504822370404) (lf 14967038103) (lf 14967038103)) (node (lf 17249018097) (lf 1071961172301299720) (lf 17249018097) (lf 17249018097))) (node (node (lf 100615582834835) (lf 1026906483658801180) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 136347495432250) (lf 1482805) (lf 1482805)) (node (lf 140202699612319) (lf 1130491477332590612) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 82468741349398) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 9371756731943835041836) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 1026937269984591936) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175177901) (lf 1130507970812559392) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 122058139484240) (lf 3457383) (lf 3457383)))) (node (node (node (lf 90169886736517) (lf 8486276976612030644248) (lf 90169886736517) (lf 90169886736517)) (node (lf 125906229436549) (lf 981883680853590068) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 8486511197877514797142) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 138001460822078) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 8855473066865280729112) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 981884780365217846) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 134700509380616) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527685140) (lf 7896125283639350624284) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512784544503578646) (lf 116555346772026) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564941984) (lf 1130534358286712852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 828753601639006240) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 1116987273641410604) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 119853881704512) (lf 35738356162593) (lf 35738356162593)) (node (lf 110620845065368920025317422) (lf 1103486373316771876) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375481))) (node (node (node (lf 81000833945388945089052676) (lf 7527091320773662916632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652258) (lf 7896161325630509187124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107603027) (lf 8855446081551400173658) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 134706147213416) (lf 25233924214) (lf 25233924214))) (node (node (lf 83417800140907063963435012) (lf 774704904928591900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 9371900852629469298742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832853149) (lf 134703730999304) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 101165002424340) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 8486484144393913319452) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 1026943867054456890) (lf 101717107974297) (lf 101717107974297)) (node (lf 1603338648727339076) (lf 134700241387542) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178833) (lf 792723701350400036) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293657) (lf 8855392013067104190508) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505150469) (lf 1117019159478976576) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129856913489) (lf 1130514568285077542) (lf 62129856913489) (lf 62129856913489)) (lf 918817891967762439))) (node (node (node (lf 81605370723245044590002182) (lf 954846689523925016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 9371927873127721943092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 186922681647124) (lf 8855464099248444571744) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153058959936815324) (lf 87967909806088) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 6641530511650192507012) (lf 819740897981153308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 1035927976967716918) (lf 16174686381) (lf 16174686381)) (node (lf 52232909938767) (lf 1130494775330652172) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 828752501456273430) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 1144000075715657756) (lf 18143888236557) (lf 18143888236557)) (node (lf 483357) (lf 139646433312826) (lf 483357) (lf 483357)) (node (lf 16040911015) (lf 1130514567479771162) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 855785095679164458) (lf 3473755) (lf 3473755))) (node (node (lf 3422904355) (lf 9371981911925203976236) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 8855464088253328293964) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 134701583761450) (lf 974931) (lf 974931)) (lf 119852807749639))))) (node (node (node (node (node (lf 548869) (lf 126450682822667) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 819754092120686644) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 9371981929517390020684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 1103486374122078256) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 1035911484024553496) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 9371954894725486215220) (lf 95669055742114) (lf 95669055742114)) (node (lf 1098999269653364884) (lf 9372026976508780085344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563509310) (lf 101166881308680) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7822230220957885309060) (lf 8412535038512355262492) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 9372026953419035902006) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 1130514566540247052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 828759098526138390) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 810742495222071340) (lf 88521223397525) (lf 88521223397525)) (node (lf 434205) (lf 963882476215304256) (lf 434205) (lf 434205)) (node (lf 66528037642341) (lf 1130534358689366042) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375457) (lf 8781505956480817807402) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 8412417942723020161048) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 981883680853540916) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960038027404) (lf 9371981933915436531796) (lf 120960038027404) (lf 120960038027404)) (node (lf 2040053) (lf 134705074077790) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 9371927857734559154200) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 981884780365168694) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150809) (lf 9372063008604333998182) (lf 14430150809) (lf 14430150809)) (node (lf 3187075) (lf 693631312992616460) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 918820090991345692) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 1026932871938015290) (lf 99517816152213) (lf 99517816152213)) (node (lf 9371954918371161194654) (lf 1103478675661520916) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244331) (lf 792718203792261146) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 9371765739143089799212) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 1144030862041055296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1957999) (lf 137999447359520) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 1071961172301348926) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9739988966106397196292) (lf 810731500105793560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1080962874132135988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1958095) (lf 8855464093750886432854) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 1130525565817438282) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 9372062965723380514840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 1080963973643763766) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066955) (lf 137999715434504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 7010483405318030360596) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 8412670146501176623132) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 1008923970718318650) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 1130493676490096662) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 792721502327144480) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 981879282807078956) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 1035951066443415616) (lf 5570601027) (lf 5570601027)) (node (lf 132507192058031) (lf 1130525563267301412) (lf 132507192058031) (lf 132507192058031)) (lf 3506553))) (node (node (node (lf 112710479093893) (lf 918817891968040984) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275492) (lf 8855392017465150701620) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698586323) (lf 9371972930014716657754) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 81369229328392) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670547) (lf 810733699129049116) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672337) (lf 9150548930943806783542) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832803997) (lf 138003608223752) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 855765297624760340) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 1008892085552283676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 1035953265466703930) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 137998776467478) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391829) (lf 828755801064947750) (lf 3391829) (lf 3391829))) (node (node (lf 123705863954589) (lf 8486466138791496826924) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695939) (lf 1117024657037197376) (lf 1695939) (lf 1695939)) (node (lf 1657386792662138928) (lf 137999850209318) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 98960341893127)))) (node (node (node (node (lf 548883) (lf 119853881704455) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 7896026217641687826484) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300482) (lf 9372026965513663807564) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007219) (lf 134701986218032) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1143997876692058136) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 9371972909123995729972) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 9150621013826612281444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445881521099734106302) (lf 111063023042568) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47830836387863) (lf 9371765730346996776988) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 117653516058682) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195679) (lf 134699570495500) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 909828289865531414) (lf 3326241) (lf 3326241))) (node (node (lf 121506572181645) (lf 8043591158634331406380) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244511) (lf 112157300195392) (lf 35738356244511) (lf 35738356244511)) (node (lf 61030076801067) (lf 1130494776672829472) (lf 61030076801067) (lf 61030076801067)) (node (lf 3514795) (lf 111063023042628) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 9371648634557661675544) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 98963160514612) (lf 15369347237) (lf 15369347237)) (node (lf 129757137707148) (lf 9150666041026793046100) (lf 129757137707148) (lf 129757137707148)) (node (lf 8523817079) (lf 138004682702958) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 8855446045267516456984) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 100062672142390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843413) (lf 9372063014101892137072) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 792710507210866700) (lf 3252619) (lf 3252619))) (node (node (lf 963870386419859607) (lf 1008892084880932892) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9002839869819446395028) (lf 1117004865827602490) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 1130507970007253012) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 999900282681540634) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 963864884029112364) (lf 6375858207) (lf 6375858207)) (node (lf 105015575691422) (lf 1035945568885194816) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929839) (lf 1130534359092019232) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457393) (lf 999903577860980798) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 8412526029114077249560) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 7896125296833490157620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395921) (lf 9371981935014948159574) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 138003608223824) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 774704902110019612) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040468655) (lf 918834386655871030) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029675162) (lf 134701985955848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349909) (lf 9371900838335818137628) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010591510958326464662) (lf 1117010363385823290) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 1130496975025029142) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 101165807829024) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293663) (lf 94565114052652) (lf 53330676293663) (lf 53330676293663)) (node (lf 1859779) (lf 1035953265466703936) (lf 1859779) (lf 1859779)) (node (lf 1144046262788341966) (lf 1130496976098770982) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3416479))) (node (node (node (lf 918820095555379332) (lf 1026904284635545624) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12349472934) (lf 8412679166894570913844) (lf 12349472934) (lf 12349472934)) (node (lf 14430134419) (lf 1080983764853407834) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 82468740972552) (lf 2056413) (lf 2056413))) (node (node (lf 117108525703317) (lf 8264952078723155656732) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 9371927874227233570870) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690034775) (lf 138004682096648) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 999880487445594132) (lf 3227927) (lf 3227927))) (node (node (lf 86871888846994) (lf 1026906484061798428) (lf 86871888846994) (lf 86871888846994)) (node (lf 4228341787) (lf 1144039658134208570) (lf 4228341787) (lf 4228341787)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 909828290939273254) (lf 3359063) (lf 3359063))) (node (node (lf 1008894837821505688) (lf 9371927868729675431980) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1892559) (lf 8486457149184428113996) (lf 1892559) (lf 1892559)) (node (lf 140753663541484) (lf 134702523826218) (lf 140753663541484) (lf 140753663541484)) (lf 100059853537291)))) (node (node (node (node (lf 1335429) (lf 6346382606463792283672) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 8486322028001467220020) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593516738) (lf 8855401042256591503444) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023603) (lf 134701986414640) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 8412670144302153367576) (lf 2214731785) (lf 2214731785)) (node (lf 3020251173) (lf 9371981916323250487348) (lf 3020251173) (lf 3020251173)) (node (lf 1761491) (lf 1144039658134257764) (lf 1761491) (lf 1761491)) (node (lf 17249067257) (lf 104458168549384) (lf 17249067257) (lf 17249067257))) (node (node (lf 84023517438318590189256710) (lf 963856087936090140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 126450682822714) (lf 12282388643) (lf 12282388643)) (node (lf 122610245099727) (lf 1130485979774369812) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309861) (lf 855766397941694486) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 810742498040643628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576148527) (lf 963886874261880896) (lf 34638576148527) (lf 34638576148527)) (node (lf 1630361895557480490) (lf 1130500274231050272) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457381) (lf 111063023091786) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 7527046284777389129752) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 918833285130879028) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 8855419057754612645974) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 138001460625470) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 8855464059666025971736) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 918834384642506806) (lf 3288719399) (lf 3288719399)) (node (lf 1843353) (lf 137998641561608) (lf 1843353) (lf 1843353)) (node (lf 3318163) (lf 101164465651724) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1080949679992602652) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 1008922871206674490) (lf 34638307680279) (lf 34638307680279)) (node (lf 193520556703776) (lf 1130525562193559572) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473717) (lf 828752502127362080) (lf 3473717) (lf 3473717))) (node (node (lf 14966595743) (lf 1035922479140782124) (lf 14966595743) (lf 14966595743)) (node (lf 1144019320927797406) (lf 1144031961552699456) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61030076833871) (lf 1103478676735262756) (lf 61030076833871) (lf 61030076833871)) (lf 3391859))) (node (node (node (lf 1155085) (lf 9371756720948718764056) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 8855355988668131672116) (lf 15503581351) (lf 15503581351)) (node (lf 12396716473473078771728) (lf 9372062999808240975958) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 134705073422430) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 8043555121041219354652) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 8486457137089800208438) (lf 12819226791) (lf 12819226791)) (node (lf 15101305051) (lf 134702925594632) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 792714903646765076) (lf 3293453) (lf 3293453))) (node (node (lf 828750302635278484) (lf 8855401011470265925660) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 1080983764853276730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 138001058545686) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 855771895499833376) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293661) (lf 7896161321232462676012) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 1144039658134208576) (lf 55531042021443) (lf 55531042021443)) (node (lf 9372026984762097385646) (lf 138001058676774) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3441023))) (node (node (node (lf 385035) (lf 1116976278525132824) (lf 385035) (lf 385035)) (node (lf 32438747488291) (lf 9371909858729212428340) (lf 32438747488291) (lf 32438747488291)) (node (lf 1744981) (lf 9372026973210245202010) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 101165807435784) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 8855247889082935050268) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 8855464076158700388406) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690001999) (lf 1103469879031496716) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408153) (lf 828750302432985110) (lf 3408153) (lf 3408153))) (node (node (lf 119857371898002) (lf 9371981903129110954012) (lf 119857371898002) (lf 119857371898002)) (node (lf 532539) (lf 1144040757645852730) (lf 532539) (lf 532539)) (node (lf 13208400238713586335782) (lf 138001058578458) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067))) (node (node (lf 2617548835) (lf 1035922479409578028) (lf 2617548835) (lf 2617548835)) (node (lf 126458200178882) (lf 8855401037858544992332) (lf 126458200178882) (lf 126458200178882)) (node (lf 140753663541424) (lf 1130514568553513002) (lf 140753663541424) (lf 140753663541424)) (lf 126450682773515)))) (node (node (node (node (lf 1597603) (lf 702645109048705048) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 98960341942324) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 138001461477438) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 9371900836136794882072) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 100059853570102) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023639) (lf 1080990361923174502) (lf 2023639) (lf 2023639)) (node (lf 17249018081) (lf 828744804203675660) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615985504407) (lf 85769020981276) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187621) (lf 139646432968762) (lf 3557187621) (lf 3557187621)) (node (lf 140202699579599) (lf 1103472078591655956) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260711) (lf 828750302701420570) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 819749694074175532) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 1035944469373550656) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676941) (lf 134700912377888) (lf 15906676941) (lf 15906676941)) (node (lf 3309929) (lf 1071978769453793374) (lf 3309929) (lf 3309929)))) (node (node (node (lf 73735) (lf 774702705905336344) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1008905279020466228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695947) (lf 1008923971389489238) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 1103512763341062206) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 9150620972045170425880) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1008906378532094006) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 137999044263944) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 675621313334919188) (lf 3547567) (lf 3547567))) (node (node (lf 1261021641035644936) (lf 8412634117704157593628) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512780695877238806) (lf 1080980466318344250) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 747685504442744864) (lf 3522871) (lf 3522871))) (node (node (lf 12819095703) (lf 1144008871808286764) (lf 12819095703) (lf 12819095703)) (node (lf 4362477601) (lf 1080983764853276736) (lf 4362477601) (lf 4362477601)) (node (lf 110621361578709332299202606) (lf 1130507971080994852) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408249))) (node (node (node (lf 81000834017446539126980612) (lf 8264961083723387158552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 8265096207105371308084) (lf 11879637157) (lf 11879637157)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 25233924200) (lf 101164465094664) (lf 25233924200) (lf 25233924200))) (node (node (lf 83418980840616371454885892) (lf 8855211860285916020764) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 15101305045) (lf 138002265882632) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 909828289731313684) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 9150566931048665137180) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 1035951066443415610) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603338648727339044) (lf 137998776270870) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211601) (lf 1071957877390688292) (lf 3211601) (lf 3211601))) (node (node (lf 87045020344130017658339344) (lf 9150539918246993887276) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 1144040757645852736) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856913457) (lf 134701315129382) (lf 62129856913457) (lf 62129856913457)) (lf 810733698323546119))) (node (node (node (lf 1302673) (lf 963853888912883736) (lf 1302673) (lf 1302673)) (node (lf 90068884532267570048622602) (lf 8412724202890844700724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1531270608053633044) (lf 9150612004428334268512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 101166075904008) (lf 2089087) (lf 2089087))) (node (node (lf 7822122132367603810436) (lf 819740898383806492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833297) (lf 9371981917422762115126) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451415) (lf 1130496974353940492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 7010501420816051503126) (lf 3244315) (lf 3244315))) (node (node (lf 2214830107) (lf 9150666010240467468316) (lf 2214830107) (lf 2214830107)) (node (lf 532533) (lf 1117024657037197370) (lf 532533) (lf 532533)) (node (lf 1108016365720846502) (lf 137999044706330) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 101166479114282) (lf 3162463) (lf 3162463))) (node (node (lf 11208532131) (lf 1144008871808679980) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 9150611993433217990732) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 138000118644778) (lf 811091) (lf 811091)) (lf 123151745286155))))))
set_option maxRecDepth 524288 in
private def p33533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xece3ac8e54829f422c0999057206e36bc8448d8707660cd4677803f06120a9c70e82a51c020ad40a786a70dd61c6482d8deb069a35ac81e9059834a04520a7d08b02660ecc82b8309054e38746778099007e40dc6d786670c3a1844361804520b2009c69e83b5029e423616b8354a1170ecc19a905706120a9c70e8cef013200fc81b8daf054a380415a90810cce0ed40f682d7031a37ac69e905b004e1c6435386c3008a38bc09b83471ad542260c48fc4a0b300fc0998145008a009c69e503799de411416b8deb0cce0ec482b8309054e38741528e0103f60ad419a903720b142163e58718a0af344c184908320f236bc048804f0cda421470082af2112070c0df81bb1cb635ac6c3817d20ae04e467750578082411c82a905700fa0af412f8deaa1130c2483b9082a10f1f3437e50859a260c2484190791b5e024482a82cd009e0a3c334866705420a346e6801b003e00bc81f8d8702fa016c36786a70df60ed404381c3037e105c72d8d6b1c9a02c425f8162a10719b415682b105a641ea840c66720ff01fc04083b4a0fb0ac483dc201051941e60da90778cce41d616683b486130c2471750578162010482b5073813a41be0ef807d11ae1c1a7e2c66902e50c2682f8e010cce3f148218daf061238741d88335068e0d146b58deb008207ec15e8265048e373467787190052025c09c86a70d860112821c667206b06d41da4309a0be380418482911b9a0a546898039056a3f143348daf20aa33bc837817900da01fc8218173066a0d1c1a28d871ad637ac05881fb206941be01f809d20aa0ad40299045038606fc0dd8e5b1ad6361c823813920cf02c403e90578db61b7436f86a70d561abc38386fd0dde07840b184ef022d411633383b4a07f06ec81d4fc58cce0ec4040905f1c020c241668e1d0522373414a8d13007201b416b8deb03f60acc19a83471ad633bc81b8daf031206347e250378086091c38c86a70d86026482a90350272000c0225035808604e408a82471f971bc43d4871e9f8b361c05881a5008634f46778137004e02644f7c115008a27b637586e58f961b0a359c7cd0dc90c2633383b1206a199c334830913de1acc1da82d70762415c82f8e010c3a18441c58d6b06aa41bc1b1863913da1a147e28fc08d6719a482b807f038606fc0dd81b51cb635ac6c380b10d664112184c667076240d482f8e01206e419c33383b505ae0ec44ff89bf20ae40fc810861d0c2235ac1aa906f06c60d6c22f8a05133a18cc7e083091f961ef4838c7d30f6940de81b906720ae19a43338d6b20e2396c1da808905a614b4700848920df41bc81ec0ab016240f2838cd6b20ce415c33484ff20d212fc6c3817720be02ac700906f8082199c1d883b5066a0acc16b811b1bd641b637981fb048e41ae35b8720a0d319a482250678cd2070c0dd8e5b1b0e419625f90448f431f3c3d050638e4201f435b86e2a0c319a4829505f85a60a2282ec667068e0ec282bc19b0cce415c1da5055833619a40ce819f20a9416e0fd8246a0af066c33486670112415c72d85290762416c6c38177017a35ac0cf85391b5d416e0d29059a06a35aa82bc669035a06a482acd6b1b0e414e05e8176a0a30bac827c07d209b1cac46bc7cb0db51d6633480a105d61cac35386db00fa10cc82246b39b0e36bc825904700a219bc33484bf11ae058c0ca81930e0200dc03886b308321d6420183c51c85412e0bc817b02fa34f46899049806e01b2823c669087241167f78e4ca087199c3d7c07f01020eda35dc6bb0f5d41067e28658a07f19b430c86090ac940f66c3903b8cd205da7e4c62f1f9140e61a28e2ea06f0ecc81ac3471c5d0ece33383b1876602141d850338cce0b6c2ec808707691cfe34c85c30d1d1afe35f873ea06308241058624a05f11f4816c76d0cba1af635e87c68d831b043e8502b83aa14d2090c12106a940a631786868e6b1f3c39a50278c5a409a360c6c10f7a1972813c31106594096044852aa04340844da50238c4e1a74332502186ee272a80fd0110a694076317865ca0370814010501983ba14d280bc76908f9405631d86868e771f4c39d50138a6640463b387cf0f11403e22d9000a01b044419e47698f861da2805c6670c861a3a37cc6bd0df140263b287778fa61dda35cc6b90e7a0cf2803c7650edf1f4c3b750058c4a400e00d801d0aa940063208fff8222123a7fec2d1050d3fee2998ff98f821f0c3c54ff78d2e19927fac63b072a0cea7f9c45b08f53fc62228ff09faf0f2c7eb4ff189363f827f7c43f0796105a7f6cfed1fde16042c38c049fdf30342c18c029fdb2ffc5fe858517f53fae5938b2f0b0e2cb27f4c2ed1fcf1c643e5872a9fcb1ea43784205840608143124fe38892022a23ac0bb08e93f860db85248eff1f2c3bf41f389c210ba0f7c1f300fe07ba7efc5a30cf92df63338b7c9fbb029c1814fdb8f961d727ecc2cf0bad3f5e21f840e9fab337c25f8ce69fa718b4119856c8a4f06dc0f645238a4e021c2914fd189d219f27e7c65b0abe3f363df87938f9e1e4a7e5c5410c093f2632d8fc78d0a3f163de8fc38fa61f427e0c6330cb93efe31a865c92433efc1bb838312413efe49b837d163527765d1838113b93ef61c1838913a13eee49b838111bd3ee6234846b00413ede2d685af00f93ed610382d104b93ece277845f0981) (ReplayFast.packedGroup 6 0x437e2c890dea1c3429417650df8cda19ac30c86110be215fc6b390dd8bbe15c464f50db8612140c70c50d7852233ea862c0270089379e0a783091c0a140c8628dcf0b2219b433586190c2217c42bf8de70bbe2de41bb90aaa18b352c21d805505760b4c144828d0036087c81f8db31ae206948218d8f212a332a281c309218a140a867cfef1bb9413e3e686d08b7b413c1764503829e0c2428190cf0b7a3812281c1bf20c2140c184814f21ae35c42b88d84a1af053c86781bf0a060c2486b859121b642e46f150db8cda19ac3348667097e31cc2d885f118dd435e0a790cf037e418484f8e050526435a86cd0b91c9d435e0fd80430b220aec81cc66704fa1c94355871b207141c62af860520e21e42869c37116a9433e0df9061213e140c0a78e0505760c2433486671b9e35cc0218fef21721e9c6fb8dfb087606a425f807d0dba1b7c35586af0eaa1c748679037048d43462d885a918e5433e3348fef1bee10ec336866b0cce004420485a90b6a17d463b50a7807201b2281c1bf20c2053c70282bb061219a47f790b90a0643146e78dfb1ae637dc21e80550f4e010c0df90b91bf6199c0d4807d0dbe1abc1d8871d066a09323d3c0a11bf1140e0df90b920c2053c70282bb0612140c2de859118d235c43d38de298d3014c02181fb2136204e13e880f8e361f3439247a7829e0c2470285bd0b2219a430c8611097e15fc63445bd80a606fc85c86691fde41846be8ddd1c8e06a40fd843d219e40f2281c053217219a47f79061057616f42f082e505ce140c6be8ddd1c8e06a4021909b087a418a2e0d0a70e39140e33485911c9e140c02190d3101d140e21d85911c9e014c28186af0e3a426c6f045038cd21b7c3d3807d0b82140c5de45bda172418415d90d1087616442de87a70d5e1c744098de321ab010c84d48138cda19ac2f88669102631bc84d90d3897e35c2868c053217219a47f79061057635f46ee8e470086426c21e81a90e3a1abc36f807d219f0284722508ba116327a866cddd19be426c04c8fe8a1971b6c3e586cea18b0b4c14490c5210543262d5897693fb27f42d589f8a18f1b7c03e50c5837e199c1698289076e0a941a38266a18307d4146509b83f60922702ce0519a2026c7085091831a07b2845c27516e53866333861d0c220d541d84e05829e42ec1848dd3058a010c7028085033606ec6ba805100fa1b7c357871d1c3215c412481f503f60a346f64e059c0a0c246e9814f218a422c6f690450112424484d90c0a12307ec1628043212209242b88e18a12341846ba90bb058a010c38e86af0dbe01f40d490911c29422e333908aa18b01440298d751bda40ec16990c380360a32860d0bb058a010c03e86df0d5e1c7485e8043048e416c0fa8ded05a60a3285ec667206d426e85e909b217f42246cb4e058cce38141d850bd833a067c6ba90611aa53816184814f1c0a384285dc66908763fbc7064e059ba6420c82f8ded03f60b140218335048e1c7435786df1a06013c04a843700fa066c70290611aea06a470a8043009e10dc162871d0d5e1b7c04a807d033642e622290918cd2199c251c4a30a5938160cd86670c3a18441aa8d5306c2067c0d683b51b2e3854040853903e10c2633382d70612066c1da4309829e0c2416b8667206a0b5c333905507620ed419a834d038606ec70280532122355a184c3092106417c82b50b78dde045285ac0ab016240fc6b950b39fde35f2857c04500060452851c0a1086e428a399c73300f942963e6872c86130c2413082d70eb2053c33390a50336070c0df81bb036a0ec419a8d57215e3812858d0a900f942be84f9090a15b1eec37750ab8cce2fa45f085b517b542a637790a78f761b7a848ccd500820aec04c8d9b1aee424409c80b10dc23f9408a50a585ae4112851c07d0bc21cce37182ef0d6f1adc3994009857619a417590510e56002402086a71a9e1c8c7f7827d214316446ad509f80a2014c6b9509d81420264671430985ae199c18483b4a13735d40d28d52a13335cc0d28d4ea12f06348244d218f961baa184c66d05ae1d64155814f00fe066c0e181bf037606d482b805305820c246dc8d471ade362c6e3809d087a34848338139198d34860bc817b00da00dc6904309829e0b5c3ac90570582014c0da81bf0386066c1848d971aa6385421e909519a1419e0209066a12b010401480970272423e022807d11af235c3614309829e0b5c3ac9057036a06fc0e1819b0cce0a44184908f212702740508da6a11f0b04029908f0e561a9c36d90919aae38a4020843d00f9423e16082ed0bc2389282bd0551be11c063d487008eb3081c146414f8eb2053a82ac66706130d141d8414f829e0c24336866720ae066c82a8daf20f20aac845c2d3076942067f382eaa0af37ac33390811c3a0b3484583b50612415c1518e01057a014c02186670386396c823807d0dbe1abc38e9038a117420470e90791b5e025c6775081829e37346f581f7061219b416f82ab05a60a3400d903f1b0e0144840903d013a410c6d7508185a6420421890470116070c72d503d856e010c333807d0dbe1abc1d8871d066a091a0a7d0570612199c15282a71c02387402982b5029e066c0e181bf036a396c6b58daf208e010404e807d0dbe1abc38e87591bd640e682d9037866a0ec23acc66720720ec2372c6e50e31)) (q (ReplayFast.packedGroup 6 0xe741ac835304aa1d6430440cd918235e4066838f073b2c0c8878b7c871f23046bc80d5019b03342b38d75118235e415c910d066a09546b88043071e0b546c38d750572199c38c83b917ca0e746bf880b21451c666c38d750cd619b46bf85f50a0317845bc44158cce10521c7c0431ae6427c0fd881320b503364608567221a03346bc86670eb20e3c20ac9ff13710e3e33682ab04c235da06acb03163103366b880430ace35d44608d7905724434334866d16e214046b6838f16fa2d544dc87f916320e545578cab1aee1c8438e835b06c21e0c3dd8a2f10e61ad4393827f1ae60a3400f81f504020ac405181ed031a01ac68c8415165603540668d7d07f6004a1c7c8c11ae2159c6ba8d79221a0e3c0508d7e871f2c0c19a80430572199c6c28391071e32ac39087190f061f2c371872b05da176c7f4881500f93fa633384310baa361c21b8d7e9957010c6554d8580860bac39787bb0e3a32ae82d8247218235ca280cb71118232ac6b880430ace35d46bc82b9221a19a433381a1077a02744058bbd17ca414428090b91b012dc64608cab16e206cc6b64cab9ae235e430e86111a7e0d6419c8b03155d2dc60cd8d710086159c6ba88c11af20ae488686690c3a184433383bd013a2c644058bbd17ca2c0c82883590a0207046c048c18ace443433390ef05c644146ba90dd1ae2010c15b83b1076a40cc19a8087036a15bc2ea8d6d049a176c04e8fe8907f1c74123460984c20aaa2b3d10d0cce2dc48779107221a2dc433383b1221a2dc483c8d6d21de182430e86190c22199c33683b5037e34fc65583551b5a09941b18cbf1b0a159c09c88b5107e230c17e8587118132ae8778667076a070c6c081bf1a7e066c83c8d6d04be436c3ac8d6f197e053c6b9909f087a0b0484a4b7196e2182430e86190c22199c33690cd1af2444417e8b0322120e44655911306a2097c12c8d850ace328c2c08c96a227182430c86670cda09941b18d850ace32b42c38c96a2132dc48668d7922222c0c17a82fd0c3a1844889825906a244246c251138cce174481c8d86a22343346bc8b710cce27fe4ff8391139d43365b8861d0c224184866826306b24444581c66716060e341cd8be49607199c5818391158944468668b711c7a0ddc884c6190c120994336856704c6184433389cf17a20bf417a8be10b02444c5ec50cda0c21874308835316e2199c8668ac517ca0e6c70f50cd8c3a18441a98b710cce387c1c8838d16052dc630e861116fa26e417e82f516f22c64866911120c22dc41a9910896e32de45be86090c3a186430886670cda098c13283590ace2abc5b483951c7a16045b891138afe111c2ea511196fa182430c866d1af20e545578d7704ca0d8c6c2856716f6161c5b450cd8cce0ed40dd90cca20f06ec1da50cd9aee41e46b690ef1b5a43348838872a21b0dec886510f872a2aba886c3811631442e3dd86c70089442655783951c3d441e69f8139197d441687781bb2089440e31c84f90d0d440670f826104c636fc1488e08a1ff0b9c71950fd9c6610ec72050fb85160a2400d8085207543e60fa828aa1ef06c484450f58b063f3a830c1b920c143c633490f0a1e719a401280271a0a34bc878c0b7031605d2877c2db059a0b8a876c2db0769425e05190968fa31f4c3e89028a1d735cc2c88d7c9fab3f5465f50e98bf21752873c355037e0ed2871c2b5056e373a86fc0050091437616f82e321b7199c1d882592065435e21c90cea19b199c0df8347076d431603f9048a16b06fc1a38128a157438c69f819d1a8542663e587229bff37fc86b8cfea11719a47f78df6a1071eec38e503f9a9e3494666903d826e0452702c099012632ca6ffc29f052a36d26f3c70b1a231eec3634c9f8cd23fbc66f47a780864312355c5911bb91a9e020807d2152046a281c0ab01621a9a171c3090cd20b8c867850306121aac70c46af814201f2355c04305c6140c0a78e0505760c24336866b0c3218446d685f10afe0b9c6ad8cdf1c96177c2b888bd0272368c82182d31bee422c86646a7a07e35c2173c6691fdd0b8e3578de70d4e07ec0a785910086015470282bb0cda19ac33383b1066a416c38d86ab0e4a09f417182e70be22f82357c14f0d4e164486f8de70876015470282bb06121abc0cd819f034a37fc14a87a70cda19ac30c86110be215fc81c82e5193e15c468890891b0940e63338bd9215616c45f24dff83f6010c81c4dad8cce0d841d847a78cda19ac30c86110be215fc86e8dac8d5f07ec81e46a7a1be379c0a7843b00aa381415d908320be1e9c84c8d93199a010c0cf807d0dbe1abc38e86db0d4e1b0c09c8045000a37fc2b88248a133053c70285030876379c86d90df21061e9c82f90b500860aec184866d0cd6199c30c8611036a410c040808907620cd41b081ed02f242640c38d250be215fc6ff8ccd0bbe15c409b88bca13301543348667213235cc03e86dd0dbe1aac35786fd0dde058c08d84bf091214b46fd47a7a0be1e9a872c5df1bfd420e86f8de70086053c21d80550a06381415d828f210643946ff8ccd0bbe02642de819b033e42648448d92a1cb437c6f3814f0876015470282d3051a410c00d81f5207e438c849903ca1c7067c0d28d6ca1bf379c0a7843b00aa140c702830921be353c169828d2086006c0fa8d43207e027469f819d2079) (ReplayFast.packedGroup 6 0x44c41308fef1c4144c63348fef1b8136d61688df104c236d2896c1bb223e43fc168912d211544be7f78e32a25b014c88f90c10362066c33482bf212a449a88fc2d12182056406681b10376066c02a911f0b2237cc6c982c71be20984895d0951b69447e19a911f225615f4717cdcd04c238ba895c087010a199c12e85d903fe373288fc05505a243040d881bb0336021c0428667023239046d78e01057e4252860c00b02b203348308d4b05a2353c1738d5b0b2235ac581c087010a204e33381198afa176203bc53108ad002e0d881bd037641840cd8085007e01dc0058d431ab2358c04b82c32232046488f807d0dbe1eec38e808520b6091c8608d4e823341840dd800b1ab20b0c0d88d43012e01dc30e861104820d640ac80cd007e354c1de87ef1025002e0d8800b0232025c8498d96823301dc0d881bd20c2066c01f8119058627bc4a581391a3a36a48788cf9009e3edc390878316053ede042905b048e43046c949ef807e3f2c3c18721048e003400289ee801701dc0d881bd0336021401f811905863edc0058da902723f2c3c1872120b6091c857d0c11bf53f2e01f86cb0de642ba7dbc119058601dc0d8819b010a00fc04b808f19f243c48878d1d1b2604dc056905b1f960452005c119058601dc0cd8087010a00fc3338fb70f521b8438f8247049a002c2b7807d0bb2448e21e90469f6f0464161807720c206ec30e861104820d640ac80cd0362066c0438085007e199c891912522561fc489682fd0baa2c1c6d785a91f6e17062e0824ca25b199c55a90fb134e09d46c9512b80ee41840dd861d0c2209041ac81b1037a021c042866f0cce19ac34084ff09e636bc2ec853d07e22b7a891c11900ee41840dd861d0c2209041ac866922522af208cc07720c206ec30e861104820d640d881bd033600fc334866721e6367471c80970272011436186c70d921f2c3dd87a90dd61c2c892811502322bbc05584f9224544a6334866715de0e4455351279fde368a892c70d0de2066c01f86690272045408c80ab09de448e0ba817903c1448603e83a722371b843d487449b17364c1508d8a9a2f066c01f8669027204540ef80ab223501de03b8159019a06c40dd9061007e199c6a18d59012e0b0c68b9115077a204c3fa839b1019204e83081b11a8606ec6ac83bd037a358c88c819b010a199c03e90510db60a3c3e590fb0e56353c17882750bb6204c58f4d17a0c206f46b191190376356416181b11a86025c0cd8087010a00fc334911f00fa1b6c3e586cf224233cc01291231296345c05b817502f2017420c84131ab610746af5123a0c244846798025037a358c88c81bb1ab20b0c0d88d43012e066c01f8085223e423a890d061037a358c88c81bb1ab20b0c0d88d43012e066c01f8085223e01f436d87cb0d8643c468b80270276011288fc053009e353c88ed10f19e5446633484391fde356a03bc1b10376021401f8669067243cc6ce80970272011436186c50f961f3436d86d1223201dc15b82bd1c1237cc87d910f051a0a3c682801b00b6446e0bc8174a23306ec0d88d9d012e06f471c819b007e19a47f78e3300aa10e403e5117887243fa88ace090672354a83dc39d16311ca63c187289b7336e483d8deca2270b3c2ec5111a222361a150c201054144461b98e008ea31eec3a8510f85460a22886d0cb00f9442636e807c9fb701f47ed8452a20b01f422b8fdb9fb61b6a87bc2cf0bdd438604b808f1b1e43dc67e50dd815e02b46b890611a95436e6f683731c110a86150828a929704dc4a550cd9bce077a853c03f011e016c02390a39a221b4a7f4c0b10229387e1b9827a9b0b117c27784c29aef199c0dd90749a33014c13d4c6986fe28be1bb8a2e96fb0ac415782c905192dc61bc837f16312c0e371807d08720b9c6d14a65807e025c0cf81df022a42b4385494b8276350a36cc7630e921b6246bc7290daf1e0c36b48c1814a0a9c85342d1840e0b441464815902a214c53280d311e9205640a80d101ae252a40ac89b01b620aa409d0610cce021c0de85d51ac61a046b547c191ae011a3bcc45d205d1af635e876c8ecf3fe429a47598c5e196a391c7cf0ef11c663e187c08c131b8c03e45679af241846ac438f8eea1e3c3ed41738f9e1d9a066c669221a159c46080cd20c20e3c7048d59008218246ce819f02e6021404381bd1c721c646f9828d0eb2007c1008dd9082e36fc15b8e3300aa10e439147198cce0ad438c8e410bb215bc634857d1bb11c6621e871882e741841c78d590c1236740cf80411c1219bc334817702e6006c00e80b70332204c6f988151606390438c84310876105c7194719856a014c04e87189607111c4ffc6670cd619b487448159c1237cc15a8053013a19a43338089082e38cc40a82d91bb231a40fd856f04fa173c39285db21c120567048df3056a014c04e8e4108761c6638c85bc902741846ac819f0cd243ec14682a500d6022415982d51b7e104c7208e3300aa10ec391d09519b118261c78e090cd206c40bb81732112006c05b81791a0a34bc0278093005a016c36886cf0f9a1f2c39687230c120a3415982d505da1fe672087198bc238da304cd05009e38246f982b504fa07ec0fc8dd91b7e098470f4415851a37ca1c7d061071e035430e86110cda0d641a982550eb209841558414871f1874308866d082a))) (q (q (ReplayFast.packedGroup 6 0x396a68bc03f0d9638a41328dc71c9e00a404d80488daf01441618085007e0dcc0ae8dfb051a0a2488781f5051e3434123808f004a016c36b8720907f0ce416181b700a2066c01f86691fde368c1ff87f19b4e026c03e86df0f761c747db46a79b0206dc6b644f1867244a4161800b010e021433384f10d4e1a041c884ff1b0e2a941f885d88d4f002c0cd8085007e199c3f886a709fa345c03e86df0f761c7465546a78cce1fc4005819b007e19a47f78d7d0872345c03e86a70dbe00343dd883e9a2f002c04d8d7e89e30e2c084800b09da0714894819b0cd2199c02880b1097e1b1c1c8815d121e079c57884ef09e21a9c04d8abd9fde3912363c667156a13cc27f8aa909522a92352c04d0212002c04286690c3a18446b88d8f208606dc1ac8dd91bc61b1c352894b8cd2199c894838d072a2d6a363c04d1b1e06dc6f180850212410c6ec861d0c220d640058d71010e19a43638dcf051a007c20b8ddd097e229e3348667157a2f0c1cd8b108d8f01346c781b71bc602148218dd9001635c4334837316221a9625f90ce8a0712fc5e1404d8d4a070c4a58d171bc6140c09c80970212066c01f8e19009a1b0c36387cb0f761bac385811703ca19a433384ef09f236b44534d17a17a345a398c03f216d1a964a58139012e002c0cd803f0d4a1cc48608db31af238240588fe914ca1bac0bc817d0f9634143618047118200a46df4db383361a943988139012e0b0c4f747318d4a071c084800b038a252c09c80970336021401f8d711bb202c47f48e3114ca1bbc67e817902f61eec6918743218a36cc6e782bf07470dcc1d146a5838e042400581c50d4a35c46ec817f0e6136ce147803f221e0a946e98db3057200a4175804521bb344439747319c6233f40058d71129604e404b819b010a00fc0ef8d1d0e1a0e5c1b987a91b9e1cc4144910f051e0bac6e94e31801635c4028894b0272025c0cd8085007e05f40ef8d1d0e1a0dcc3d48dcf0daa0a24147802500b53476058805121ba05824a5c66712960cd41d88d1d0d4b0ce420a86a5005638c2352c00b1af202c40288139012e021c01f8669008e1b0c3e586a500260f0c20b8e33078a38c220ac08503ea07ec20a50e3812e438601f804ca1bb19a433386ff0dfa1eec3e686ef0e12045c858c1e1091214bc2914d1d8cce252c19a83b10272071c005866f1bb20e341ca8dd710f234740a981929a3b002c6b88667124a05ec0a98d22929704e404b81090016066c01f894b1a2e35c40288fe90dd61bc43e587a90d861b8468e807d216236cc85bc029008942c604b807f007e0114011802519fa23040368dd3054a438a6edc02521613476334861d0c22435c6f181c306b23764894839d07fe433a68bc139012e002c0cd90c11a2e35d46ed8d6f054234746b94ddb8272025c005819b010e021401f866703ee27bc7e582c50f06361c39090b69a2f066c8608d170272025c01f8fe90dd61f2c3618ddb1a06009402250c18272025c15b89ee9bb700fc09c819b1fd21bc43d4871f0dd61f2c3618097010e02143338ddb13de011416280050052425485bc24b0ade1762858c17d00b5425670082a11b99376e09c819b012e347615e89ee9297252c33781c70016065468bc03f0272066c68b8fe90dd61f2c36186f10f521c7c09c80970336021c042803f0cce27bc02282b7057a0b1400280291b72092c887856f0bb2380268bc139012e002c0cd808513de0adc15e8d75221e35ca4a5c00b0272025c0cd803f1ae23fa437587cb0d8644e46ed400b8336021c04286690c3a184483081bb037a06c400590c1212a252c1ac90e11bb2378c6c7913d227e373c87d828d051e006c00f8175082e05e46ee80551a2e0ef48948dd3224a443c3d48cfd0daa016a68bc139227a43840ef8a650e1a43743d48d230daa43c402d8cfc9297021c042866705a2345c68e91371295347602980552115252e1689095218206c40dd819b007e252c6f98d93012e04e4858807d0dbe34743dd8003216d42c61688087010a199c16381191c01347686081b105a2364c09c80970f81252e86081b1037641840cd803f0cd24524858894b0272366c6ce914b1a3a0afc01280b700fa05d436d81790f961b3c02d8295226542c68a49095218206ec0cd803f229a000c8798115057e42c28a8c03f211d453e15f82b51c1145360dd819b010e021401f866722921f0403e82bf0582046472047c1807e1f028a5ccf921e234728a4c1b1228f025c88fc09b1b4d345e1689095218206c40de81bb033600fc71c8da91bf6025c02982bf223e01f436d86df0f961eec38386ef1a2e0ef471482631c29447e0de866922854256860800b036206f40dd819b0cd2447c6f18e391b520b446fd8e2900a60afc1308dc7212a450e8a191459fde391a8a1c087010a199c21d81191cb545062c88e46a23f430400581b10376066c0438085007e19a488f90e11bb2363c09c90d7227a44fc6e790fb051a0a3c00d801f02ea105c0bc8ddd00aa45043e686d100b633f48878dd3077a0ae482851418dba1c2403e839303bd44fe005913d21ae43040d88d8f027206ec6ec90e1033600fc02982bf211d44f6012802719fa43c4691513b807e44e60158046a1af19a486b511f810e0214333911f226f10f408c9046a26b0b1c700513384c6365a896c3bd05e1447e334911f225a) (ReplayFast.packedGroup 6 0x142e21e819b007e014403e86e10f521e0436f87bb0e3a1b6c3e5872b037e06cc41f8247066a142c3408fb720c6368c25f894a8a1715bc21e819b010e02147198df31c1212fc1468289003e0a3c1fb82ed091216c42854fb78d02418c1de8fb71295418e028843d0cd2199c5e191251f6f12fc706480d8d4a06fc0d9843d0016066c04286671ae235e46b68d751ae61a041de828d101a07d489246c78d4a06fc0d98cfb087a002c0cd80530d8e35c46bc8d6d1aea07ec1de912499f710f436b800b0cd233ec0668fb71fde43aa7dbc00b0336021401f910f19ea013c0128ddb80fa362e36d87cb0d86012267dc43d0dae1a940d981bf0336021401f805100fa1b6c36f86e10f961eec3d486c30e3a1e043638d6719f6363c6ce8da31b26362c34084bf051a1cc4285801b1f6e04cc2448335025933ee21e86d7033600fc028807d0d8e359c37087a90f021b6c3e586c30d9e1a940df808520c61a0467d84bf1bee0a24887828f1bb6341a831c051010a37cc144910f051e376c6824cfb8dae1a940d9819b0a1214c46fc800b010a19bc3348667221e0a840ca896103aa05f43988cfa9fcf0dbc5ad4d67810e021433483f9082e007c146908a8d8f10f436b819b007e014403e86e10f521d1435281b3037e19a47f7819b0cd21a9c68b86c71c65345e340837307760e92353c6690d4e36723f8c59116a91b5e35281b3228d1a9e6d183730b2212fc5aa46a5873a0134005819b010a00fc69f8d4b1ac6014435391190dae353c3f88d6b058a1a9441f8099011e44746a947f1809a002c69f839d1ac6021c04286d71a9e352c14491190d4e01440cd803f0cce17642ea856f0fe220fc15b82fd1aa520fe83182488daf01341ce8d632232352c353800b1a7e01440cd8087010a00fc33382bd0dae35ac2ec856f04921c843c186e300fa1fc604d8d5e8daf01341ce8d63001634fc33482e71ab61b1e25f84f18b22434a1cec04d0382352c353800b1a7e01440e18d59058606dc6a180970c3a18441ac819b010e021401f86690cce13c41ce894b0d8e35ac2ec856f0492357c3908fef0f06356c371843300f91b1e353800b1a7e01441618097033600fc36387210f061b8c03e83ff05ce356a363c2c304921a962b88d6689e301340e08d4b0d4e002c69f80510386356416181b71a86025c30e861106b2066c0438085007e19a433386a5049215bc36385d91aa635ac7f78d5b087601f436d86dd0f961f34367872509e2353c1b9859105011b1e353800b1a7e01446a180971ab2066c01f80d5219e35ac2db91248d4f02140fa81fb051a353a352c1c1009a06dc6a18097001634fc0288d4b03863564161819b007e1c843c186e300fa19a46af8fef0866356a278c00b038234fc02881b71a86025c0428289221e0a3c6ed8cf2809b18743088109009a1a9427887f107160d6436386a6874f066c390871d0f061eec379874302360e9c27f88a68d4f0ce4353838b0212002c41f81c51a2e1b5a70cc029009136b6334843b224d1b5e70a88a70dae2a7a363c04d0d4a13c43f8833902121874308838b06b21a9c161803f013232ac363883f1b5a396a41fc3390d4e229c41f8ac49b5b014416186690cce38646fd8373154e2ad46d68aae9c33066c04380850cd20a34144801f051e105c828843b1c8d1b1e01f82c30672026465586a700a2002c0cd80850d8e3864340843d224138f688d807c9c330ecc888828f051132ae04380850cce17642ea856f0bb63f9c12646a78586002c04286a719561c843c186e30d96002c0cd803f1afe026c21a807d0002012268bc6670d8e229c565815d09e623fc0f38abe8d8f19a43638aa68fe3002c3f88d79009a1a9420a8109010a42dc68b84f1007e386471e8e412252445404c90cea253021c33380850baa19a47f78e33097e2c445de82fd0512271c13a8df29c7b002c6bc8051082a04240cd8085007e19a4162843d224a445471e82490e421e0c371807d05ce023c7198d05097e443c5de85911be538f62b88e3ca24b0b1401f809900fa1b6c36f87cb0f761cac38e82f10492176c2d4856f2071433e15b8087010a199c2ec85d50ade176c1248fe79fce0bc23f8c085009a42dc68b800b20861fc46b64db3851a364a278c04d0016021427890b71b6635e48218d6ca16f06dc0e18d9c9b670214084804d09e2345c35280870cce1fc470c90b7056e0af41628db3222942de20a80b100a2066c01f86691c6e026c21a807d0db61b743e587cd0d861aa437e87551fde38cc25f816302f242dc85ec007009142de03f803f0026100c0118025083201bc6824e318706058a3dbc7cf0f6e181270cc41500a2066c01f86691c32091c39087830dc63fbc719843900fa026c71b4e19810e021433382b7057a0b147048db39be639046d982888fe31a940268087010a199c82183b1066a1fc415b82bd058a365c6c98daf20be36ce17e85d48fe300fc1738da3087201440cd87f09a2f38e48218da889e31a9402681090016066c042803f0c3a1844333866d07160b0c19c835922520e7427886a700a220fc0e28d171c2a02644f781371a6e36b455a837302ba37ec487828d0512063410082b09b5b066c3348dad049a1c843c186e300fa0ffc8a24dad810e02143338dac9a2f0ce41618087010a00fc33386d7156a345c3c18721049a36b62b785b50bb2)) (q (ReplayFast.packedGroup 6 0x1a9c36e87cd0dfa0584001800b009a0b4484f819b1bb700fc6ed5063810e021433488132246450a353c179009a0b4481b81bf20720afc1b9800b213e066c01f866900fa1b7437087cd0f521c943a2839d0d4e396c823cda91fde05ec0be8e471a6e34342c890c5051e09fa353d039057e0dcc33484bf20d21a041d290471fde1a9a823c66702f6074c43c814d028e34b281cc6691c723fbc25f8e32a06f422c25f8dfa9fd316447194e318162353a6d6cdf305823902581cb03027242c46d64e2f827240dc7f44e29810e01fc33786690cda01b403980191c33105c2124dff8d020ea26e6c00b009a0b4484f827b04fe07e46e68591226136d609b80469b5b00fc09c81169adb0e2413f4d1d809a0b440058bbf819a43ac6c344098b2210222d9c00b009a0b446b9819b007e16ca4b0c04d05a2364c0058d73033600fc3378cff032a05f42008dfb0b6707046a781391fd234741c681de880319a43338681097e25821d9c2bf22690dc609c8d1c861314c488241199a221d82004c04d010e021400481191c12204c1844119809a00240438085023242ec4098e1c8233013416880091bda0afc0058d7506e6427c0cd8087010a00fc334807d0dba1f3437e87251fde38344098e1d0b220a0413f800d07120582008c2bf06e6003c008816708020a02004c04d010e021433381190766002c02682d1213e066c01f83090a06002485b8d9d1af239046f98e3903661fe46ac807d01621b7487f87cd097e1bf41b88166801316cc02682d10612140c1d9800b0cce38643fc80091ada364c1b98b1f163216445df47f988761fe2004c1b70766013418482d10a0616cc70c800b213e066c01f807d0db61f2c39580090d0237ec71482611b5a371a004c00b009a0b4484f83090a06066c01f807d0dc21ea43a281b30b660e940048d4f06e634fa004c00b009a0b4484f83090a06066c01f807d0dc21ea43a285b3074a1b6c3e5872b0d8606cc1d98e190cda00246f88db504c200a415582eb008a37fc09b90971a490026005804d05a2427c0cd8373019a09d40044e1980160134168909f033600fc6d78e01036e396c823807d0db61f2c3958e2f1b5b0a4417545b3807e002c02683b306120b4428183b90b652efe334868114ca06dc8934a658cd245123fcc6691b5a10f40db91448b670b4484f819b216e36746bc8e390366445c6ac807d01621b743e686fd21fe12fc71843b3809a021c04286670dae17541848a6507660ef43fc43b38dae01340438667010a17541848a65177e0b44281800b213e066c01f83b300160134168909f033600fc82886670b5a16cc5f24bbf810e199c04285d50ff20b940438667010a175402682d100162efc58c80d52222096481c4bbf85ca021c33380850baa01341688bbf163e16ac70082911c5d2efe0438667010a1754005804d05a2444413a90e494cb01340438667010a1b5c2ea830905a2002c3348e1920c62fa45df8b1b17c209d47008d731be61a040af815d073637ec0e08d4f02722992831c2d1077a44046f94e19809a0b440438667010a1b5c2ea83090a06002c0cd803f1c32427c333873317d22c6c5f085bb2222390270cc3bd1c82386421d90fe9c33002c02682d1213e066c01f85bc960738e40e08d588daf19ac33685f88d4b1b6c03e4503a29e0ae46f9439d9606013635281b3009a363c04b800b1ae2014436b819b007e0e746f190d700fa1b6c3e5875d010e199c04285030baa176c03b8de0809b1b5c04380850cce140c2ec856f0d4a06cc1ce800b007e01346c08da900a2025c70c904d8cd2393c7dbcfef0866391a70cc19b00fa1b7c3dd871d010a20fc84d90ae809b1b5c04380850cce140c2ec856f0d4a06cc005819b007e19a40268d6d012e359c6dc828d003e07d420b883f00aa35f26dcd09f1ae636ce0fd883e9acf19a421c90b2809b1b5c04380850cce140c2ec856f0d4a06cc0cd803f0cd201440268d67223e20fc21c91269acf02140fa81fb1b650136028804d0dae021c04286670a0617642b7819b007e19a404b8fef1ace07d4006800503f60a348458439097e01f436d86dd0dbe1b843e587cd0f761ea436186fd0e3a1e04022816702c609341cd81d50a11359e41f843519f710e4722480da09a0bc220ac37316a5013636b8087010a199c28185d90ade1a940d981bf073a01340cd803f0ace367420a8e3900a2025c88b883e8daf021c33380850a06175435281bf0dae0b0c15b82bd1be61b1c70446d7810e199c04285030baa1a940df8dd9057e0ae46e78dd30d8f0bf414445038d4a06fc281850b8a160b141638dd88a1737ac1618e408a071b5c35281b3037e0e74005819b010a00fc2818deb1b0e36bc7208e5b208e014403e86db0f961b0c2858e01051a080470c8dcc8a17002c6c38051033600fc823807d0dba1f3439286fd00fe19a41b981fb04f60a3c825906502c9140e36b86a5037e0e7400586690a06378c71c8d810a1637ec1b986c708764512363c50b1bf607ec0058d8100a2066c01f866900fa1b743e68725050216448a2450b80163604028819b010e021401f8669051a007c10084171b8e391c014843b1bb5140e36b86a5036606fc334866719f61b1c4068d670a16363c6ec8ddd1ba61a04281450b8a1606fc0d980850cd2199c0fa81f7082a0a346dc86811b2637dc281c3bd0a05) (q (ReplayFast.packedGroup 6 0x6a40288009007e199c168828d1bba006c0fa8201058a370403e80290db61b7c3e587bb0d861c74022824702660cd409483b7038a0ce471940598cd23fbc02c8e4700a200fc3338e4f013610cc681808905660b3c16c82db05aa38546f18e391bf607ec0d38b029a0f173c2ed82930b79340e02c8e4f0012199c2238d031bf6341c0d38d1c9a0f199c2ec856f00b2391c219809b00a200fc4098de3057a36ca681c6670baa0024335866d0512022c17f85f8801700fc168828d1bc60804161800b1b8d16ee04c808f1a0501662dd82db207216ec16c82cf0566022425f81a900a219a402c8fef007e199c7228e0d1bba026c21a81fb160701f441f86db0ade1f2c2e7872b0bb60a4c17645bb801219bc334866d088e2c0c3338d07001219bc334866d00b20afc2dd84431607104c0458b03085d16ee25f81a900a200fc3338e45013610d403e86df0f761c7422385d90ade204c84d8ddc80b312fc0d4805100b216ec84540599c8a10d402c4d1d876a38e2683c4bf00120ed47194b03814a27fa4b0c56f0d4f111c2ec45bb85aa0a3400f86690886105a202c5d9073b15bc41f4059807e37dc72282d105aa026c02c417f85aa0a3202cc28d1bba0804161804d9b82002e03e80291b1500260058009013635fc0268087010a19a402c81b5036e0b9c0bf8813073a101471c8e471cb60dcc3f84405873a05fc1738059036a19a4333840516aa2d6c2dd86811fd116ee0268085010e002404d88131ca9101602c81b50012026c1ce83731c6d0e76026800901360dc61688df882ff002404d82e71c8a016425f8009013606dc7274059a28e00260268087010a19a40048fef10263472004c00b009a0b4484f819b010e021401f800900b206cc0da81b70b66418c03e86dd0f9a1bf4392875510260dc40b1817f1c610dc63348fef073a057c1b88d0682bf35ac0af8e40873b353c1b8c0b106fa059a0afc0b106e6059a02cc00900160134168909f0336021c042803f0cd2199c0af81c3038216cc1ce84051fde01640bf86fd0f9a1b7403e8b0321fa0dcc5ad8b5506e216ec6d7417f82c6059405883731ab101660428087009a070c2d9800b05a2427c0cd803f02fe016403e4405873a057c0e180090cd2199c0bc86a712c23fbc87e837316b62d542dd840492c305e4353839d010a021c026815f038616cc0e0800900160b4484f819b00fe00fc334807d0db61b743e587cd0d861bf4392875512c23fbc68380b102ce0dcc6ce8e33027235b42044d079ab2356c00884088d4f0e740428087009a057c0e185b303820b440bf86a682bf0134168815f073a021404385b3029e0b0482b415f873a0134831800900160b4484f819b007e01f40af9055037e053c6838d9b0cd23fbc005804d05a2427c0cd803f00fa1b743e687550db61f2c36180091aae04e46d684091c4136b601f8d6d800e011a683c04d05a237c20afc6e10f521e0436e87cd0eaa1c9437e909f033619a40af816502c6003c68383731c823fbc2048e329a0f1b843d487811be6364c6fd8e010d0214242988df882bf066c03f866902f2057c4b08d071b3a3fbc0bd817d1c6634bc6828591006e101c20c806e9a0f19a4333837316b62d547f78cf98d0245024b0cdaf1c82412c1b9828f02ce003413d415f8cd2199c6f98d931bf63804340850903ae2f0a004c00b009a0b4484f819b010e021401f8669001206cc0da81b7207216cc81b906306e601f436e86e10f9a1ea437e87250e8a0e747f7815f038a2584058816092c30dcc3fc8e470d020e0c1d247f986e616446b641c59ac612fc6ad415f9cb612fc8344009809a066c04380850cd207140e181c1001216cc0af89611fde204c87e837316060dc43fc4b039ad610ec6ad4371807e0dc24b0c2d1102605fa2d9c5b3057e0b044098e408b670b446f988130765057e00481c50382002c02682d1213e066c0438085007e19a403e86dd0f9a1bf43928fef102601640af8161001a02c414090a11ad5057e0e2800900b21b7c3dd86ef0db61f2c38381c309da066c334866702be0dcc5818d9c80b31b7c3dd86ef0db61f2c38381c3009a0b446f985b31b2500260e281c100b20e7400487f98ff236ba004c04d05a205fc03d815d02f20024005909f007e05ec0be840508760b9c6ad8d311a0e04e446090c51b820a3c01481f904f6442c3934405a0d209fe2198e5482ff422c21d8e0080b307140e1804d05a20e7402c8073876636b202cc1c5038607041ce815d02f2002c02682d1213e066c03f803f0cd201f436e87cd0dfa1c943aa86a71fde05fc6d790b71b4600442c8840504fe106402c828f00e633e2353c00b009a0b4484f819b007e01f436f87bb0dde1b6c3e58707001237cc8458d931a9e38044b088c122550716005804d05a2427c0cd803f0cce40dc83186a7038a0e740a782c100fa1b7c3dd86ef1b9a358c7178da89b9b373402682d1206e002c35381c5073a053c1609063213e066c33484bf1fde368c6ad813920cd3736005804d05a2427c831819b007e40dc35381c5073a053c160807d0dba1f34392866902f20574823815d02f2002c02682d1213e0024831819b007e40dc35381c5073a053c160807d0dba1f343928669097e3fbc6d1817b02fa34c468388c1218a0a3c6e646a7809a418c16890370016427c0cd803f037e40e41b982bf00fa) (ReplayFast.packedGroup 6 0xfc2e045b38cd2199c86d8e1d16aa2d6c20ac5ab16ad0046334866718ee31bc2da8c6a8017002400582d10596004421884151026448c2d9814f08761fc22d9d1230b651fc633486671c9e39146e08528882b10c421b84331a2e41a2008c00b0596002433383b50022002c16582d1001a10544098e370fe237e41a68e54882b11142238df9038a38dc278834d8cd2199c1b9868116b507162238e548023002c1658009002210540d381c50699105667c80110016002420a8d170fe235b471c47f185a216ce0068d8b09e319a46fd8e5b1fde0dcc3f88e46882b014401f801100160b2c2d9807d05a200343348cfb082a13c267dc0111a2e002a20ac01100160b2c00481c50dc21ea43c084ed00160b4400686690cce10543408b5b0a120dcc2988d928023004467cc00b0012199c16583b48e6319a43338b5b16a613e45a2401180221114202401180160b44223800d0cd20044278cdf3029e3fbc2788e328023002c168844700e6014401f807d001a19a4333866b0cda0044388873106e62d545ad85ab0bde2d5a398c4451bf51c4633486671fcd17060b38003009110160d381a91c71002e004866720ea002a200c5c100f9013615e905a8017002c71b800b001219a4333804d08620a043348fef19f6393a026cd8b034e01440058711080a003433486671fde3954026837316aa33e45ad404d8cd23fbc0d380511c9e100484582c900991006004840101160b246fc440182b219bc05280a71be2369c0ca817d080110160048667059e17540078de11bf20b0c0fd84048e23069c005800d00a200fc33486670112111c285807d0db61f2c36786c30e22393c72a868116b60dcc6fc8df105420a3414480251b8a005c00d81f5051e1cc410d805b02660c74068817901fa34d268ec7cd0ea9002e00580090cd2199c68e82809b5b0b240454d1d888a002a204cdad0805002e0068051007e19a40058d0d081238e46ec81a91fde38cc68e850b029e01f436d86dd0f961f3436187551b5a40e268ec0090cce0b3c2ea85d9001e15bc6f982bd208d343633484351f6d1026005904b0a1601440d3803f00fa19a47f786dd0f9a1d5437e86db0f961b0c0d3800d00a200fc3338fe91a1a0dcc5ad816502ce05e40018047026634742048e429a3b002482a84149a1b19a47f786e10f521e0436e87cd0eaa069c00680510012199c68e8d0d0d0214246fa82c9009a003c201844d18ed37d68458403083637d282ac0a703d9412e0d3800d00a2002401f86690cce0b3c2ea85d90bb615bc007904b1bc6373c15f837300fa2d6c36d83f10f962d143ae84f908ad412e0d380510586411e01f807d0db61f2c3618049000a20fa007c28905fe022a005c00d00a200fc3348431001638e40d48fef088e38cc285814f00fa1b743e686fd0eaa40e4007816706fa058a81cc409080637cc20e80591a09002e2188051007e069c223850b001601f2721c6811c8d34367238dfb0806016420e8d0c80231b743e687250dfa069c02890691a3a00447214fe78d023f9a005c6691fde1b743e68755001a199c335866d1fd2390c005868118e60fbc63685a90bde31da005c1a70862022400680510015390e36e87cd0eaa10c4006805120d2100c20d8e428017002c72384091bf53fa636d87cb0d8636b220ac66b0cde14f400686691cb636bc68e853108290ede004866721d90d360ac8667033a42ac6ce834d076d392e334866700120a02720c669082d38c619c8e2f8b222aba710c2cb011537c668580591bf13736333866b0cda10dc8348dc785b243a26e0c669082619b4165808b014a07ca6d9d0d91abd0e7601f839c880b00fc33384049b5b00fc85e4d9b88923952006c00d1b1700246b6c6690cce355e22282809a3b1b7c3dd871d0db61f2c3618e0105a237ac1c5850b001200fc84a82c903ee1cc414682470266006c19a8339025235aa68bc2d91025340e15c82c31ba50fee00483fa8ff3199c335866d05aa43a21fdc6690cce1124140c49b0a590716053808a801b19a47f781c5001a026c72740598592443a006c1c51c8e003471c805905c6056e0049076801b01640e28e5b0876014401f81a7058e01f436e87cd0dfa1c940ad82d11bf616441b987f9050200340b0415b80b2071472d843b00a2069c01f82c700fa1b743e687251bc6056c6fd859106e607ec140415b838a016472d843b00a2069c01f82c700fa056c70a83fb0bc2393a1fdc2c700fa1b6c3e5872b07720bc20adc6dd0f9a1aa436d87cb0d9e0714028803f0592443c144828d1a1a0a3c0fa80251606016c1fd815b00252e06052842e829f053c7204b03804a017a4bbc5a912ed07163348fef00b212fc89181a900a2002401f8e4501362c0c159807d0dc21ea43a28b811bee07148778e32838b12fc7228e4d0cce19ac33683730d0207141658d02838b12fc0e28e4c9703391472686670cd619b416982c91c6617d470686810bc20dbc5c04d038bea38342f08b80809b00fc168828d1bba0804162804c960712fc722809b00b2393489181a900a2002401f8667160637dc160807d0dbe1eec38e8d0320720edc19a8d171bba0d147104d17807e416a681c4bf1c9a3914335866d06e61a042f786671702177472541c586e606a4160868107520cd425f8ddd1a2e0ce46d181c51c420524250812e9607016425f8e4d2246))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc00d80ab016e0a347f7815f8862000c066803f02be014c03e86df0f761bbc38885911bba356c20a8d308e2300fc6b58d3d082a37aa0afc431011200fc0af8dcf1a9e015419c807d215240fa371c09b0862022400180cd007e19a46c38fef21d635f41508059051201546b78cf5051e01f4014841d2196017a355c1ab1ad6356c2e0c5911a9d105619c903c876f36bc8448d1285c7000c004866f0cd20b3c1db82cf000600243378669088e105422380090b820b8c6b68d0c8b83199c16785c10ba90b8e33382cf088e17542ec856f05c6101c0018009007e18743088d6d001e0034008835920c235c41618db88b8300241808e208b671874308825d04c60d4a278c2c31b9d0b8e1678003001219bc33482e3076f35e47e28177016e111c1db42e3859e000c004866f0cd2111c17184159afe10267e28177016e0ede1db808a85c7111c68b8669080e111c7f78667059e17542ec856f05c60afc0298003001200fc6b6800d1a1a01f436d87cb0eba10248238ddc8813176c2038003019a0ff422a44078006002404b808f0136369c68590891afd0fee0138db485c7000c004866f0cd20b8c1688d731f8a05dc05b84471c420ede05280a70331056e00180090cd235e40ad8df285c70b8c16780030012199c22385d90baa15bc007908b1bf2373c02a8433058635b4006904685c7023c04d8df082bf000c00486691afa37dc0add0c302ed00360d581af1ac641846c040038006025c04c800d02b6365c17182db2085056e0ad800d801a000c04c808f0136057c3348e111c6e39546f8837316aa0b9e2c88abc82bf000c04d8099011a002470882cf0017111c04540038016000c17183b70007000c1734007877a2c42001c15f000610c4003800b001a0024334861d0c2238dc67c83731bc23fbc72284391b66436419c8359154d057e0af82e686e30ef445342f186c20d42173c003000e19a472a843b1579057e001800b0046422c21c83fb1bf5008e21887f88007002c0018d8b05c5000e003800b001a204c0018e3706e6199c3348b5b16aa19ac33685f5082a3952001c00706e2000a008c94b114d000e003840905e2014401f84070a1601f436d86dd0dbe1f2c3e687bb0d861cac37e871d002238dc006850b0cd20dcc5aa82e700061aac6f54003800e1024028800d06e6059c00180ab0cd2199c5ad8009007e416c84d8045066a008c099812902bd00460038e37000e3784003840900a200fc203850b05e2002c0068010804719a42da85b100462d52008c6690cce19ac3368df90bea3954278856f21a20042278c07d0db61f2c3958401107e0cd40fa894b05160a3c17544a385160a3c2de4409834e38da178c00700163842003c00b0cd619b40038431086e10cc8348dcd076e17e421b843320d23434218800d001219a430e86110cce175416a908b1fde42e47198ddd06b2356c039c37306722a9a003c00b1b160b8c005866b0cda362c2fa800d001219a433384090dc6001c16887f100e616cc14084f080e7362c00382d100e6014401f800d001619ac33685f508121fc40d3807d0dba1f3437e86db0f961b0c0ac85c0800f1b8c00486690cce128c6c5850b0812002c335866d0bea0034028803f000e053c6ec87f10bc233ec2b785bd107e0a3c87c40079b16142c028803f00fa1b6c3e5872b0812002c335866d0bea00343348667000e178463b8b5700470e4417840079b16142c028803f00fa1b6c3e586c3081241a46f5804900a200fc03e86dd0f9a1d5437e800d0046001c0018005004a100c0b18dbf1a2610640bc828f00e91b8e204800b0cd619b46c585f5001a1b8c16880730fe2069c38847f18cd2053c6f985e11fde1fc2388c051007e01f436e87cd0dfa1b6c3e586c305a2362c0068159088a13c438885c08dc711142028669001a362c005866b0cda17d42048fef0a160224028803f0dc6053c71985e118de16f42c8828f051237ca371c00d1b16002c335866d0bea111404486e3051a0a240fa828f1b7e37ac2d98de29b7f014401f807d0dbe1eec38e800d20a2091c19a894a8dc7014401f807d0dba1f3437e86db0f961b0c005866b0cda362c2fa800d02b213c42d985c1a22217022d9c6690cce17843408c768813002c335866d1b1617d400686690cce382470e85b31fde38346e28e4b1c2a1a046df81a700a200fc163807d0dc61e0c3d586e10f521e0436e87cd0eaa1b6c3e586c3001a1a0428485bf089a10226e2c00b05a2374c16381a7001a014401f86690cce0224222828d1c2a07d4340883f1b7f31cc2d48c769b170edc409c00b080e111c67c4407801219a43338447080e128e0d381a5080a128c6ac44079b8a111c005800d00a200fc3348667102637647f787f9056e38cc6f9807d03f61b741ce87cd0bb2173c37e87550102176c2de828f052a0a446828dbf007201c4036841902f2101c13a81649027002c335866d0bf2014401f8dc5057201f436e87cd0dfa1b6c3e586c31b16199c6e284470baa0b544094dc580160144333866b0cda38240d384470ff2345c6f68dd31a0607ec1ce8dc18bf2173a6c5c3730b8133ee2f0801099f3199c335866d1b8d204e028803f00fa1b7c3dd871d0dba1f3437e86db0f961cac361800d0cce373c6f99047009215bc00180050b9e059c12385db071a0bc23f8ce330b2231ba2e0c00d00a2) (ReplayFast.packedGroup 6 0xa840d3800319be10160018cef0876332c0218404801f09fc22382c90cce003c2ea44058006332c6718cc719660b0c017841d012a0fee886805e84ff09fc1fd84a31af10fee0d381a5080a42e46ac427f800609fc1fd8bbf02b6336430e861106b2053c334866706e6140c6ee8d5b1c9a010c0fd80b106722ad455786810b6a391c12784450a5a1c84244850b8f061bcc08d45038c3a18441ac841586e61052278c8fd072a244220ac003199632ec7188cee87f7000c65f82cf04fe19a4333815b088e176403983f10a5901ce30e861106b2000c3348ccb197633647ea807284ff056c13f83fb177d101e17c808a87f7000c3348cd919be33bc1b9859116aa42e47ea427f859e09fc053800a8767000c66f42e7895207c213fc003197e0b3c0ad814f213e199c22385d9217215bc13f8de31c8e36a4727804303f610cc171c09f107d09fe85c80031faa19ac33790b90a7a000c13f837319b109fe2508730838b391404f8da282bf000c661809f19c5056e0018ccc829f053c15f82bd1bb1053e2788df2801312fc00840058f521ba2001c00321de002482280038cd200148978003000a159c6bc8669001205dc05b8d2f026e056c17190f3019a01540e28dd905a237cc0af8591029e09fc8a881ad1c720a062248cf884ff10c468b41c580aa000c00285671af219a40048177016e34bc09b8fc502f2056c17190f30f4e1b143e686d1038a067c6ce8e372112341420e805c838b056c0028e090006159c6bc8669001205dc05b8d2f026e0b8c3d386c30f961bac36d82b700aa02ac01f866700fa045c2188439091214b471c40058cd23fbc002400d8bc21152002c003019a0b9c00282d1038a418435582e7000a0b440e28669001205dc05b815b05c641841d9803f0cce00346ad8d311bee009c09b80530f8201f421891230502391a006c2e7000a0b440e28669001205dc05b815b05c641841d9803f0cce0154006807d086210e421d82811cb5003600180cd05a20edc01f86db0f961b0c006859107f63492006c6db0f961b0c01f83fb1a79001600180090cd2199c0028d57001900160ad82e70a16101c334800902ee02dc17190610a060b9c285815b080e418430e861106b214a4002843b04fd001687d80550cd200240bb80b701560b8c830803f00fa1b6c36f87cb0f761b0c3778711082a001489e8d4b1b6a348a002c055007e01f436f87bb0e3a1b6c3e5872b0d9e0a3c00180cd05da41442d4894b107e09341fe800503ee0ce402f8d47054a33ca20ac03f1aa634a420a8dd28a5319a40048177016e02ac83086e30ea9101e00180091b0e07146ba8d7d1ae2015421d8407094706ac00690b91a7d101e04c8003019a00fc03e86db0dbe1f2c3dd86c30e561c742038d3f0672100412385a903ea128a203c0990006101c00d828b051e0bb42f08d7e880f000c01f8407008a00ac6bd4407801200fc0998129066a437c12343b78b8235aa1cece0d1bda164470e42e782b6111c67c844702b614a483082e702b6111c294906100120b8c3348177016e27fc16a80ab1a0600fc33384070a5a12241ce8dcf1a96348c6ee8053026e045c37887a90dc216cc03e439d888e199c0ad866b0cda370422386690cce0024203852d0912056c294906105c605dc05b89ff05aa02ac681803f0ade0edc84d805303f61c841ce87830de616cc6ad8339023516ce30e861106b2000c06683ff0021101e0ad84470a52418400482e30cd205dc05b89ff05aa340c01f84071b9e44f46a58d231bc6014c09b90d7211d101e0ad84470a52418400482e30cd205dc05b89ff05aa340c1db85bb0b66101a2ddc6670dae173a2d9c1fb00a600fc2b7839d213610e43908d631a6e1e0c19c81371f950ede69283b71a9d14a66818003001219a43338d7d1ae20a0400187f91ae607ec02a8d75013200fc333800d1b02359c1ce8d068a073774203cd5b1a620ede19c813713dd0b9e00180090cd2199c0d581a1001a350c29c852885c7002404b8099217e16ea0afd14f0a0637b20adc003019a002401f866905c6057c6bc8567029e05dc879801d016e34bc09b815b00a60b042c88e33082e10c422084071c7206b4847415b82be056c1648df282bf0b8c004866f0cd219b40af83b705a20b2c17381c508262e0471043b78cd23fbc171850b02be0024334861d0c22199c2d9906105ce0d6414083b68eab00fc6b58e011bd606ac19c906d0e210ede1648669001205dc05b80ab20c2000c066803f0cce00341db86e3211629946ee8d5b1a6207ec3408339026e2ad408a82750de2269c3d482f70e3e2c1c2d4824e8dc719a40048177016e02ac8308003019a00fc02a843b0b22373c6928d4f026e0ce408a86f10f521b8403e8097011e364c8448cfe876f000c0068669001205dc05b80ab20c200fc7008e5b0e22014c89186f10f521b841db807c8b6700240e282c90512102617d808a876f025c04783b685cf19bc3348408838b000c5df415f8006033433485b302be0b440e282e71bf1057e00185b30dc6003404482e3001219a42858d7f20c205dc00d80ab016e0a347f7840702bd1b8e0448003019a00243348d9b088235fc72281770b22006c1468df88b6702241718003001219a4222800d0eaa0b441d986e320c205dc00d83ef0b651d560018445001a0b8c285809b0112002433486e320c2)) (q (ReplayFast.packedGroup 6 0x53c65b80ad026a056c0de8ce7087201f436d86df0f961eec38386ef03ca045408b833509de00420adc00320c232ec02080550cd2199c7e2817903be1c2c38687bb0f521bbc370811700fa122421884390a5a339a0a7c003199a334433690f119660ab414a836d1351008e0018023000e4184001861d0c220d640a78cd9036242240ac80cd20c2056a0afc00319a9056e00880030cde19b46658cdf19760ce41fe842b02b5053e0018cd9000e418430e861106b2053a0adc36f156d053e0ac80cd20c2000c33486671996337c6618cbb00860b0c02a81a106720354677843b0b22333487d82a100b20b24146828f198e32cc00d8091005e0fec81d83fd037a2bbc3408ce681ab01540218003059e338c0af843300fa1b7c3dd871d01aa093c0fa81fb051a333206ac2cf0cce2582003c003197e000c66c815b06e6035400382d10006053c13f81c504c233520e2c00319a219a43368cc70556071213fc00305023f520a7c00319a2337c335866d19de17d40a7415b800e0b440ad40d581aa001a124c1b301150356001802384c63352007c4471a2d001e13f80070a05002616a85d8800f000c66f8003199601440d380091a06001c06a80230cd619b42fa82490876003c1848667000618743088ce30bc20e741ac8cbb06722ac41c88b06873b06dc85c436f8cce159c1c88ad2869b178c22b43098006332c84e8ce3008601f42f0880c829f000c6668ce306e6164428040238006337c06a80070012000c124800f0612339c21d8d03034e187430884bf0d02053c00883590366052402880030046028c0f681f102f206342978cb70a1202bc3c281630e921c12011c6690cce20440118e05010201f40f886e10a5e1ea43c085088613001c1248003199a3f541a68ce68493000c67741c5852226c206ac3b3074e02140048007000607140e083090512330c147861d0c220d640088d03034e01443338249077a027406a83ff07460e746a580410e6616ac1b78b1e874737ac1cec04320a1092630e861106b2374c88a83bb04910c2630e861106b2340c1ce83091b1e364c6d78d430672128a184c011034e01441de809d01aa0ffc1db804100fa1b843d48745074616441848dce8747069c6f58e0106720e8a1cec39d21b641ea0e2c0090006071466843a78012003c6b681c486130ce4124c36f153d071600380030cd2199c6778cc31faa339c1de8681178501ce0218248804719b483e828880170dec4884007801219b400382d505120a3410082b10046028c0058009000e0b54146802303ea340c30e86110cce021c0d985d906b215bc0db81b30006332c7ea8ce71976010c4a5824901620ce41d340238012001c16a8289051e008c68181a700a2003c0018ccb1986424c02183bd20a1003e0018cd0800f069c004861d0c22199c0078085010e17642b780071bba37dc03981b3036e0d646ad81c51c8d01ce6fb81fb008638346d183bd013a433a003c667001e021c04285d9001218743088007036606dc1ac8073036e06cc2b78d031b9e37ec6a78043097e02c419c894b074e0932003c00f00121874308800703820d6418483730006332c6688cc319760ef419c8a9e861307046818ded1b9e364c6a78043077a027419c8caa800f0024003400f8006003c66f42e38dc201f2003c0030cd233346688cc31faa0dcc003400f8012003a13dc4330d5d053e30e861106a20042007cd03034e01440018ccb19c633346688043014210cc1b981fb00fa1b7437087cd0f521bf4392874504f60a3c14a82911966331c01c800f212e028c65b806d015e05e40b0400f86e6069c00186690cce330c2d983bd089214b41d18339093a32ea004c003197e140c1d9800f010a053c144828f00b20a840048051033610120a7c61d0c22053c1ac80090829053e00781c103660024335866f0a7a000c334866719de3f546738ce319861a042988c6080130144007819b010e021430e86110cce17642ea856f0bb600246ee80430586053c1ac8d5b01620ce4171837303f607141278e470e421c740db87830f76368c37987030e8604540b081d307450b8e3638df6838b0ce405882c3008619a4333837303f62a9c55a824f09fe142c390414f9c8a066c0d981c11b4607147238d0d0611002600780870cce02142ea86c70c3a18440048359001e021404386670bb215bc2ea80510336053c17181b70a5210041b985bb1a9637846c78041016210cc04f807d0dba1f3437e816102f20bf471445bb800616ec19c8cba8b7719bc33684250acd10060db8051033637e46c98dcf1a9e10cc04f804306721002294c66f0cda10ac0ca852906e6159c2e083391bc2363c2dd8cfc8b83350c6af85bb19e514a66fc8d931b9e33fc6a7841d02fa0ce448042e38c3a1844004835900063f540084009801e021c33380850baa1b1c00781c1036601440a785290b8200246f181fb008607040d98085010e199c2ec856f033641346d482e31c9d1706335866f0a7a19a43338df91b2640dc6fd853115d631841cd8b528b7705f420e89128b6719ac337853d000619a47ea8ce719c6330c2988b528acf19a45578aa707fa2a82294c00f038219ac33781b30a7a049c0018fd519ce33341b987308a07000c66c44a386e638ba20ac003082a3332007c00f04ff000c65f400f80063364028800f04fe0b24144828f00b2) (ReplayFast.packedGroup 6 0x104420b84db020d34360fb821a9a1703c41994d078c6e1a12682c0a71995340e0538cff836e022a67ecbe7070228023e8c7d10f7933ee7e6865a99f328141c08bea8ac315042b042e7836a0b9a4edcba10702276a67ac5e719e71aec3e247a38f7e05cc23e47698ed21e8a50cca1919df0dfc5624ceb8a7e151c57a4ce785223462671c4bf0805337e01d810299b315f412e46d58e021b5402e4161834a02c40b04cd582321152668c0c302ed333626986c4999706d40454cc78ca218920a7c2b505d6053c68c4cc3894232fe0dc80bd026132ee5df84f9196f1d94659cfc30d0532ae1bf8a34993f327c1bb837d06f608ac4674c9f993e24441c0822b1199327e1c18389045626a2630c91507062c325e1c53f0abd2efe22d847c970315d42dd879095df116c5774b5b88b613e480f847c96af14fc8384b5589f2440c583c53516071a343ed4aefa20611f43b487d695d708ac1954ad381da0d941964abd86fe2c5a083c46d07fd0406083801502012ad62d5868494cb11242eb46ab8d561e8a4ffc69d0cf927be2cc85f893c305cc3c9855d0bfe11ea4d8c45b02e611ea4b0c46706dd252e11c8330914f194c1a9483f8d4219f2409c62d0cf920460b984f90f1214ca406d0170ef5201e3df865c8fef201c1bb87f68ff3077429b47f181ee0dba3e9c54f0a9a00823e7c46707651f362e5808a8f9707ac0f3808a8f8703e419847c185b6174a3ddc201050d1ee602a80530f611c6638c87a28f6b1c6432e47b18a82165a3d5c45d09891ea632584868f4f028c045470989b60eda0efc1df0e12016a1d4c37307511e96015879f813201223cec79d1cf2023c755479d812e024473045178a2e11b41d9479b8b4610b23cbc0c302dd1e5624e81308f1f02dc0d8818702dd1e3604a80310842017a3c2c1b303e11e0e0da81f08f03007405c80bb07ee15e62bc857b0c491dde273867c8eeb19342024773836a07b23b6c3cf079a18923b1c4e10849159e2b380128eb71724202475586220caa3a9c44507ed1d3e21a86928e9b192c34d851108011d2e0128421008e428c02e47498d9a15b422b4747836605240f64145828a424214dc08f004a011c362904f0536016a3a2c08f004a011a39fc1c30e7d1d0e07f810701720caa384d04f0e111cc622487308e7f0b6c7f1473d9bce0782398c68b0e611bc614c86f08e67108402e473185b6175a395c01b047d1c96072822100411c3638683ae8e43001427e471d851e01c2102c205047d1c5e02486e500991c5601480488e2718b4313836a8e230ec41d7864b0e1b0b6c202470581120eba381c0b502511bf629f8fce8df7006c05f832d047d19be246866f0a111bce3bb84c08de300bc0fc805b11ae09f2377c1a90d251bae02389ed09a11ba634d864b0a221012373c68d0a651b8e02d86df0da51b8609c84d086af41ac3658048869f0d3c30b83568dbf3444024401180860042006c0a100191b760298e1e8db7026c2294077886a01da36bc2b922591b4602790a68d8f067c86046b5809e2c0a024c03f0091012e01f804a808f00fc023416180a20582123c043048d017e027805e84fb014c13e416380a2058a0b3c05102cd016e027805a82cb01440b2424b8086092a126c0430499046e020811a822f010408b411580820452201c05508050176027805c8d633ef47dd46af8f861dca356c7c30e791aae3e187948d531f3c3ad44d58f761352352c7bb0e291a563dd86e68d271f2c35246918f961d4a347c74d0e951a363c7878c8cdf1e3c3ba46658f1e1db2308c7b10f4918163d8879c8b831ec43cb45018fa614022ddc7d30f3516ce3a487848adb1d243b1456b8f061eaa2b4c7830f3d159e3c187168acb1ea438644d38f9a134a294c7cd0e9d142e3e687128a131ee430245018f6a1812009c6b5002513f6358801289ab1ab400944d38d52004a022c097007e0112026c04300991346058804120b1093e0ce824e899f199c39f44cd8c4e3fda251c5391fe10cbe316832e866318b419844878cce1a5221dc6670d251056333868e880b199c34644018cce1a421ffc669099d0fee33484d0876f19a426943b38cd213321d3c6290ac90e8e314856c873b18a42b443718c5215aa1b7c62b090d0cb6316832c866718b4199432b8c5a0caa1b6c6270cc90c2633484d480470fe401140038006327a140c00319d509fe34d867c84f71c2c0ef4045a19a0112127c051015e05ec0b041c58b460aaa0adc2b9013a0ef4175414fa14a1c9206ac4ff09fa38f41d4407d8f061d1a011c0071aee001c33380230761016627c89e08047001c166861d0c22199c87383350046001c1668667076a070c00186691faa2ef41bb8b548047008c00382cd0cce0ed40e1907920ba42ac02a807d0542016482f828f000632fc6618fd5198e32cc058802f02fa024402d81630d9e03363e586fa80fb001c83c905d2156000c6658ccd057a164406a8cee8047001c82e80031975004682d82752101001e01180070006337c02a8159019a4184001861d0c2233646688cbb00fa0ae402081ab2126330c00883bd21f60b44147835920a20ffc1b8407d80aa06c47e2818702f24224830800319a232ec7028cb3196e0ae402081ab005a01f402d86d10f9a1b7413d8ce280fb000c147829521f63332008c05520c2000c66890931976330c02081ab077a))) (q (q (ReplayFast.packedGroup 6 0x74c45450a781ce0082852c1dd03ae209a7fbcff7126142860eb882a9ff314d47fc8658a13f13e4619509d89ca1fc27efc6971fbd426e15282a304cd425625980fca08b0de482247a987161ea2849c01d0032040a835c06b20d542461bb8a2ca08328a41bb8a3ea07f40fc1bc9040a11f0dfc1bc8b12a1170dfc1bc8b10a11318443d84a27944e0ddc51e508386fe2e8a840c37f17a941f61bf8be6a0f70c1c191507986fe2e7283bc0d70ef141c617e82b0a0db18ec1ca8684a0d713a42174d7b8d3635ea6fcc5470c6237e2834c6650f31396e3188e5b1ad541964798383148523e683288f8a0cf16146bc50098c0611f27d9cfb320122efa832c38706fe24e247cc8f90706292282ec7bf0cbd1da63b4847ca02b417480a50638c6e16c43414fcb89de36ca610cc21185123d67e588f4a0c32f842d88bd8984316c4610505d870e0dfc49d505b8b5616d4611505981b6035c41750578b5616d454947ab88ba1eac804847a987b13fc61e505581b6035c40f504d870e23fa825c38311dd40be22d902e93ff189c4ff50478d4214f280fc45b203d41161bf8b1c945f28bc522504186fe2c3281fca2306ee28e281ec08503e140ee29b90399ff2197a81bc6990875309e2d48c268fa31f4432e502f81b6407a816c5ab1f91407e319902e8d8318bc3609102a02f0e0c52347d98c221f64342501591f60e0c525500d8362022a805c38706fe24ba412c0d701b62092803c22f07451aae355855e9ffb1efc32c4fbb9faa3eea7fbc1d511093b8e7708ec50a623b8a7f8ca41070623c27f4c8eb070e0dfc49448eb91d60e0c51c48f591ea0e0c5224fe783ba20627f1ca3106fa23da7efc64308013f561bf838706f224427e5c37f070e24d27e2c2d50ba93eee7cd8fb787060ddc4724f9b91ce0df450f475781361d5a3cac1c10f291c9611887248df702d437d4b818b022e023a8c3c50ea132ee31c8cba87530afc1d44781888e1e02006c437001939163198e449e3b029c3c2405f805e017a686c0291a191cce04a87329a0b0b3468249ed88b627b2689c1b71a253af635085f89d57166c2fc474b812a1d2a36ec2bf0db901de04f80768daf027436b44038866100a706c1bd1c2100b60168e0c9d4713a46f64ea18b022f0a66cc2d919b139e61ca90148e8f029c3a346b5811e1ad26b9c0ed1ae535f634c8d7c9cdf1a5c8054e6d889a14ca3fac37f06f21fd235ec6bd1f813986319902d1b5d396e38c865c8e3b17a4679865e85df110c16a85d2839f1d842f082bb218e115c22a81cf08321c741774e5586f20ddc4234e4f8d361002630cc6106ee0df44944e4d86ee0df4495495b92b60df45a84e4b8b0e16145b34e479f363e842c88f7e8ac30f642b04e4588b61242721c63d0c6618e46534e3d814a0a9c1814c05984a0f6460246d1804a1b4271cc1f70586091a468c8d111b20f644694e3788ce0ffa2a9c553004138ce31790410d05100e1e2841b0805081e1038ffc828b06cc051814487c700d42ad83e28eeb0ed43ba83ae8ba302f485a41ff83fe09722e7c5cf011217425c0c53f178616c45c04e3189c209fe333827e9c5f117423d4e298d821a0a70fc18503c138760f2838303c1385625e85249c23132c0b84d179a321ca468b41df8122077a352c29f03ee0adc70886d30d4a420c6868247063a0cd41b54e11853e016a702c19f012e3812706c18301220172704c7c50cb11b1e19c86c69c0b04e439e804680bf0a7c02f4e0183ee091a6ffc2bd21a937ee04b80250dd51cb6285872c841f083c2b94df98cb214043de4df78a960dc26fac62d1fa137ce78681391e9537c631786829bdb168c035842e9bd71d9c32f4de78d1a14d26f1c1c702ad37862cc83a69bbb00ac0238dd987c614a43624dd38a7e15726e7c5a10cf90bb686e82ec9b9b0e2c1ac4dc7826a39b26e2cdc5027204ec75e4dc59d8a04dc77b4dc19cde04d47334cb39d263c4c09b8ee28f0f32cc3c346e78d0e1b9c3ed4dbf9b6a40026dcc13902763afa266c643099936d63b787869b67116c6d79007200136be06b8bbe9b53187c31182109b4f13740cc475788a61b7e36f87608ea310cc20d840307c21d443ab475b8d321d6a6d1c64d0829366e0d782c71bfd365e0d280b1023517de2658fd68be717cc33985f68a2f06ac08d440b89b6102c28b4d938c5a3f7a6c5c4a91b15363e3e58d749b1718cc5d9837716991df6308877c9b0f0fe42c94d819b02361c41380d7128d361e06880db112d360642788f101a629826bfc5410a8e2fea6bec5c31af719242024d798c621962300c601064535de2a0855c9aeb138c29e4d7386ba409a6b8c67b032a064c01b80709adf152c1d34d6d862a03a41984d6b8b52151c2c94d678b4601ac1564d6385be179a6afc22b0551356e11583329ab3034c5df44cf8c92133a6abc0c908f9354e6a98ea308363a826a9c41d083e3c726a7c64506d9352e1ec8d478a12350e332847a8c13166433e442b89d210aa2dfc6351f9d15ae2df856b0c1134fe1cd8fc89a7b15042af4d378c420cc2698c3fd098134a622e847c9a4b190480649ed8c820444069848f200e11f235fc3fd0b2d1ae635c87d6867b0cf435f87c88bf719d40ca4115a27627b408a420f8bf617fc246420d841a083c3124d239f6613bc39187890a69345e02982b50c11344e29c852a820f) (ReplayFast.packedGroup 6 0x46b60b591ac85130b2414451e9837204aa8f3c377137d1cce0188732a3cb080414551e3837202f409451e1837605da720ce41000d477e1aa835123bb06fc095452d80fe14b28e5c2db0bb128168e58a04a3b72e0c1c68b08a3b313cc58851d7881a10928eac16907fd17d62fa8412867b18bc19e901c963f0dec1c08b1ea36f19448df8624a0db46dc83651d3963e09d45f247958f2a055a8e8c467235d473e1aa91cd818218928e5ccad04ea2e0a8e4c3710c4215342a78331238f039401051c586260c5401051bf862e46fa8e1c081010617628e0c46d235d46fe18c8020a06740cc0034fc78c5e3f1a714c62f1c5141b658e839b159130e627c8c38948b2c7c1bc8a4a8aab15545224aa781f20cca341c685154e1a0a41fc4e3107d2a9e8368391155213cc55351bd81da0cca8ddc391072a2a9243cc38d10f146e6586839b157146de1ca8391156502ee05c80bb0c492b9e3178ae696b7035c5ad51b58106021c0f851b3836e14aa3cdc4e90f3546c633a8192a35f13741d951ad88e60ffa8d5c631189d46a6504839b143d469e2388410a22316a45ef4f1b8c82117c1fe84ff1e36444426051a5958a22240888bb0a34718bc3198c54a343160c2c38a92a33f09cc2d39176a33b09cc1fc8596a2ff15042c94dcd8c72373278dc4ff1e3545c68bf9170a3370dfc54d5199a3260caa7ffc45d08b62ea278dc45f1ffd355e0f481eb05cd1e4631c838f0d05056622d864102221e4424781590ee2064c0b98d5695cf18e431d8ae69a3b34743af452d810614b26a5c1111e3516f6320845b1a950a5e2c085a9052d154e2f185bc8aa315442a951978b3610926e6c76f1f86117c27f848f0d0e04246e651958c72044473c838f871e123a3e8c62f0fa1464e1108231004104863298120a3230f642408560a31f0dfc50a49d993b22e728c6c9f307022f528bdd17b0661462e36c84529c5f0f642b090691c5d462634c85c30bdd1eb634886ce8d5713a40c584268b7f15042df42978d561eb43c987a11a7a0a5c8bb4d17856a345a8c3c0a10bc20aec2de48078c6a201a8c2c3010be53f3632c8fcd1a7946063c981731a7a460423e47918c821e424d2c3811349460e1c089a2a2db0fe43d8479182221e42284c641060e14228b1d0690ac11e468b684c28de71bcc3c851178c82458a4c8d11713212c1e58386868e5700ec39551818192084c19846ab8a82179c149829d0d5645da8bfc37f226145c68b88a46a2fb18e42d587878f0e14d261bc4f309f230da8bdc0c9177d45e65eb837f151d01662798058a23f13cc88f47d98fb245de2a08594a0af415c2d48a96a2eb0dfc5e9517386fe45c61c289d093b30e044ec516f86ce13328b6d111091d430e22085248efb1df42c947698b4e1da42ca4997a186265a3ccc45b0f31361627785348ef7117c277877b1b0945ae3b683f6a2d30f643cc5167832606548b2c0370205458e22d8d46a2c3020c295515f89da123a8aec44d0ff13f1e7e3865c93d32ec41c089e8a2b7030409651599b7e14ca8abc2330739446e2d5911aa2ab03d411e8330a2a7404c717514f89f2418a3d9c68d0f654536276838b1fbd400622f84ef2001452e17285e6a293110420851478f8a18142ba511582b24452390c30f061a1c8406e51458b9217ba090c3610241450e0fc84d50e4e34628a0c54b073944fe2cc8df6a27b16641d150e98326065c0518070998f18a42a58cc6a18b08d41d1499ba1d2266a4c5d0c5131628e289cc4f91b6544de2c28df8a1cf18bc31a863115fd26268738988a26b151c2d48594a2670e044c1498d931a0e0451d4a6b94d629f42778a7694d713e42798a6aa26326641c08a46a25f06d40c9512d81061492895cac7158a35ac56151298c6a18cc55d51278326065c05181f0a24b0b241435123846a0e72890c65104b2152c2bf511f89f22ea288ec4ff1be1446e67a8758a233167c6b75117870a0dfc4e444c582b2131288ac1c70325444e27c902a8ef71dec3579000a2231abc3bd497b92f60e0c5f1510f8b4e17c2886c37f179d427e279909ea2170e548814c4389fe13cc621510589fe30ea880c7670cb943fe2a7822306e143f63178631180d432e22185f29ff70e1c4984d439ff61d6267dccfb1aed262e1c0898a8f3335dc6a18798a17f117422d8c38919323241bf83872195232685f88c88f570f643d550f994860e044ca50f7852e1582878c0d708f943a61bf90f0933743a44cd4991932228fa87ac5b50c6e1a0a403c3070f6e201a879c3d913c143c61c289d293230e044c8498f947a0e044c7499d933a0dfc1c289d4933b26741c08a4aa1df0dfc5e250ed81a6215a858d0d9216143ae2d385f2a1d30e04524448189021e62873c381146d439627c8682a1bf16ec3de50dd8a7e18c487a50db860e18fc28050d9a1ee17e286bd1130bf143563288354a1a702140f650c386fe430a4cbc99707022912868c69d219d101e18084068aab155452550cf8c8e0d8c1b650cb870a233a464c8c90702239a85fc383217d43161bf83851385430e1c289cea183116423e50bf8712261a85ec03900dd42ee16f82aa9af3160c6bc45558b6a290a240c66509010f4e1e98554a1730dfc49950b791d20e0c51b45f5888617d285ac3d91fe542ce1e5843f082142c622185d8a15f2dc451750ab8cce192c31250a983ae)) (q (ReplayFast.packedGroup 6 0x1482268c57d05b2111c2ec8699255e15f416c844707ee007c12e801900fe169c2ec864d080213b40e0851d256213441b08353062217e417e86ed084e265c41b898d21f2263c4c4854708be1df241bc37f070a0de44d4479d97322e146988b9689a301fc957857d088e0fdc958801909a217e4376c2fd00e201b4375c4e908491b7e72a886506fe2112268d2af0afa111c16c85d907ee007c12e864d08024ac40e083cf1bc20064268825f23fe0c44156823e89a34abc2be844705b217641fb801f04ba193420092b10bf215f416c8447255e0fdc00f825d037a17640db81c10c9a0cd400c801d0bb6098c17e842706a60c4494e80fd02f2134437586ed00561e7409c8f4d0dbe3d3a3cecf051d3e3bf490e8f0e8ddb06f4747879d1ce51bae6f98e8c89a3109c0de81c103361bac41b8f8f1bf6354c05884d10dda421c0b183fd11120dfc429483790920e1441b4dfb9e4a3c8473a8f351d4e00a414c92268dd7109c0de81b703821bac3ce8f2d1d4a1d2c739479d8f3a39fc742921d1cbd1e760db81c100561b7c75b8f111bf63d3a375c79d1e563a3c787802b0dd539967548e651dc23b7476f92b380561b7a958c57d05b2111c1fb801f04ba176432683cf1bc2006400786770b3a17ac8b58341062208fc13852af8afa0b6422392af0d32176236fc09b0dbe2eda957c57d05b2111c29085d8a44f025420e84330db2016a3adc5130eb543b625081371aa9416601b8104976f106c91346d98db211524a4c8291292035c479485990b2216a406d05921da23ea260c45d101a130256ecadd16860e345d34b5196a22ba41c68bb69bf704e46fd52ad84b209ba955c44d0a6d4aa622e80d308f94a9e1ad9026a54b138c13f52a3814248fa950c59b0bdd1df61fe877d09814a7e33982aea53b0644464529b85fa17c27e8c5a31fa13d267a481391e153b6e09b8eda8637007c00e831aa533167c1d35297845646f294ac59d13fd3aee00e84710e123aec1d95293855e0294037529184560aaa947c3d91aed4a362f18daaa51722c42268894a51319c433b85f8a50f468454485851515045e05681ad022d4a1604d80991c1d4a0e710857e849707dc125528181420baa93fc2fd1d5549f60fb927b856e01ca877d0ef14fd49e6536837f175544ee04d913a8a3f147c3ad52778b0a22da612cc1f185e160461252758b9617c2939c5850b0e306a938cc1d0b06308a937c2f904aa09ba936c65106b114162d485051ad549ae22d9180a17709cc85d4ffd85be46b23bbc62b0eed220e1d6812a87a30f44263841690db21b41bb888293c327847fe4075806e01d2934c22f06e316841b852678d32170c93252078892481a290c64b0a421002932c5990bdd498e4e68bd904ea2c5a548c995145a09d454841e38a62078a930c58712d937c62798df0871f18e41c78686a4af116c31c910309f20e3a379c45d0a820f642ae83fd0de534c622f8d309e3f16ac2ca4ea9a4ae3c7c754525f8b3e0e8a92ec4e706dd496e1ad8754a4b319e40c9525783063aa292acbdf162e0e6c5614dd980560f1420f8dd924a5487614c841f2439494e0478048a4a3173c2e984490801493e30184909d533aa40bd8ea49e3f060478f4cf399e617a2926c2db0ba9492e0588116a49302c40b15247841a0a12922c19f02720112921c2c30d25490606081309d7706f40b74e6b838204ba731cebb1cd6398a91fc1f90522053a91ec053056a0a44828523b92ca20a40ee8932a473449c8f4c1b3032502f605e91e8a46f10fc1e583f6904748dc0ee81d7104548de43f81d5125548d621e84370a6548ce0208043067d15de2c18576a4631674155522f89ae14341ff522d816a04b2915c1bf025d48a60b98dae8dfb18c437e42ed81320bb402446bd8d7a3fca913c43308a948961b382330656185c310836d0ce60dc2911c5c7075d038e8e2802101c60cb2910c3951f8d3f4e2cc8fd2a43f03e4813521d93820ddc4d5521b8882103a69fc5b10b0a34fa282c41b0bc90b8e28282e2a433028421a9050a35b15042e08611235a157a8e0c519238111fe3c981730ac60c8423f5217804e02bc0bd809702c647cc0234ebb827604e475d4e3789b238da90ac4ed0a691ae631c86b92205484e0568463091d09161228574a423195c25d4cf399e6196a73ec137026a39f2907c3050a01333666680488f471e8c32c520d8d32368a905c7930f422f0c8d6d177042609cc1554fb780de0ac25c0c20d05191e6e31b8b808753069c1d4472f80d61e6a352c5a1200d024e1bf8fb680bf024c02f442989ba46b2113c5a1044d073e39781ce84f3023c352401184f20042213c4290cf6109a904c2fd045609c2557cac506ee2aba485c38312151f362e487cca40f0b3c681520583ae14d286bd0d70bdd448e2a583eb224646fa901c08101061752900c085010e17528ffc35304c20d628fec11d06a9171e17c85c70be547ee2cc90c4a3f315341d34e6b827604d473551f7869e097c1b891f58c42184c1a951f3a10e1b1242cc39110b1476e0e183b4844f153c1138370a357171c1464e77810240f262fc1b102ed310e0cc8195016e337a61ccc431872317a721d1db17d5371e72191aa85ef0abc15882f7051926161bb89849b8b371473b8dc71cc917d62fa8006a3e316641b851efa38617ca8f6c3950722267a8f5c38d1439) (q (ReplayFast.packedGroup 6 0x8ee11d83a6913f203444f894f01a229a211dc7d304760e8a429d1bf10a513c61c684f09277087c1168020871b0e3496b893a90a7194c8468852a5af0e6c47f51eba3d64b5c42251eb81a2034c5115005872a0e445034f0da3d628d277ecb3f0b0a2cea0ffc63103fd243e78a8efd0ab63c321c6c391071a243a765cecb1cfa3bea0b7c797200a05ba96cc1dd03a6246a96bd2d7122a035c40e52d781b6034443452d597a60ddc5b5503983761c3215fc2c3057e3d9a4b3c387124d102617a8408915b40e45e4896703a622b2457c8af1116075c41652d3845e44f25cccbd306fe2a2a57dcb9915f54b4658a92cf87062472966c6170c1e18743118b80826302fc098420d8c42185c30e8623041a0b440bf857e82eb05d41db4ae98c6a18bc5744b0995ce19045844c79987231e2376c6370dd9485e0ce9216848f0b0c12350e58c72439275dc40d1d7515de14785769dbb06cc76e529786ca4a5a965c59b0ec54b260129252a58f0b3481a4dc78cae371a8dec59b258d16ee34d85ba8f9f13643e75053830e46f228fc64b0a3d073e0dc90528047199c22386691fde493400340038046000a04ec09d039d473e18c91ce85ef167417b5187886e461a37dc0150df5475e26d91d69b8f18bc6e351458d324512963c69d0bdd41b6265906ca03700ec80d524b834a492a3ddc439083614c42018d1d0db51a0616a87ba8ad706bc340856aa14303dc0738550a07340e40ea81dd126940e6850888893c30f644f0502ba07240aa81dc3bf2075484e2268537077e17a2834c53f216a1604834855ca20313e437347778b3a1dda853c38d1b9d42762cf91f91bc2187c2a7925d213a429a80fc11123d9182631486088ecf044480f46958ece3f0213dc45b0c66197488087bf0f7a1f1c0b9876f0d1a2efc7f9848f242614cc019819f026a037404f869504f5407e1cd830b0d71373e1858d2499eb33d432d47a381a61e8a657c6291b9d32b6069901e9943328465285b5195132862d585b11941329e6538caf0b5232b27a4cf491d151bb62a385b50ae9146e28d86ec910719341a8888306a94b1616a85d6a5870d841ad8100a583029c0f8431b86361db23aacf3d1e0604e474142d785ae09721afc35f0ea94afe29f855ca57b0c2c3db52bb808200fc0a051d187f2474295ccf210afd4ade2738198a53741f454c45ed833e07822f5c5ed0bd619f290bc13b242d24a624e8e6a919f18846f048cd81a2035c49445cd8d3a4a6a2ddc6490a261734202420f8c7a1dbc2dd820e8017002c46783771199002e1c0800a937b0e241be89bc82eb05bc0ba81bd07654ad600b801b01fd434e04090d2a56303d40728550a55f0ca466f494992924abc06980db10a14abe44c80d114c54a7621784db082e109a671c64908011c36386840086e310e467142398fa608e41b85275816e05c28dec0b7036205c26f3c03700dd32ee8dd8aba8f0f13cc3c34c8998723222287c50f0dd91b56018809102fa1b540b14cab8b3a32aa3edc36523791e4631c90e50f2232ec3ed81351bcd49563e9839ca44f11342f246018f261cd4300855ea0e31674116907085f31a6417c9274a18b0e9c86287d2a43b47141984d379a6e0e722aec3d90ab90d7633a842e865f0c441ae80f1065d47b632f813d0df21f1a8eac2fd0b3a3af22fec5fd08f94736115925aa1bf168c158491987060ddc48c50c3803a006407e4cff99fe034c06b88f699ff25340688a668883110467f4c779e223b8409b8e9098b72d341bc8a7298ab13bc62a4c35986a13e462d4c5d98ba30dc63b506d837a430a7a6c6150c460d4a4a5c31501ca252a79ac36524110cf61cd830b02220cf2554ca1306f22aa2795c38b1f8d3c962a088069e43188430983509e1f16841178df69e0b10d40d7869299970b6c6654879826604046e2485990b221e41ca839b10c91d3e04f874e9dbf00ac6f747498e9237ba125c24b06af00a41ab4edd829604aa296c68b0a59091e19c82469d53105c20884db07fd3a9e21b82c7218d3a9619c8e389d3f026c21a8dda9d0b026c6ed4e758afa399622383f6826306fc09846f58ada1bd272fc0a70491395622385d29c8702842f18bb69bf702fc8e646e580a60afc863424d8dca09320e0c1c1025537ce0148def813601221a6c0a106990f4622083d09ae3047c1a94d5389963fba655c59b1ae1134618085f8801f15f416c844709a2003c65583f6801f12ac0074cab803e32ac12e400f8afa1344007844705b232ae1d685d8892f29141bb8caa84170de4586410786ee2f3a007c4a519b2082c104800f020e18b424b49d393a60ddc4de482b8b3a0bf49484107895a041a2bbc83706f60e0450f41ff9af2437c2bb410799b2006c00b810300fe1344223836b07d206ec0e181070afa0b641058209037e06d400785db03fe0bf44159259092d20ae1b58dc500da399424b882b102e207413a8dee89a315f416c844709a248dc29085d895ff49545bb838d15fd2bee57d8bd7071a2dba5cccb9915820e6c58a4b99872a0e44555449fa4aa0e541c88aac892f127c24b8624934f269c4d089a9073627524d3d1ed134e0e344df487990b221e44474863908e0e1c40f41ff83fe09c242cc85910c5265e8368e428aef14fc2bb498f9a8a0a64678498986ee26b244fc80d113d214e8df88a68ddb13748ea45218d32) (ReplayFast.packedGroup 6 0x161c98a92b70323064452352b781de4adc19752b986fe222a95bc4af0b0e0dfc4458e611745466e25b80ef865e161c2c180ef256e0e1c8cd52b7865e160c2c380ef189a25d45ed832f0b0e160c7e087bf02e60dfc8d092a7019203e45df8c22a33746848e6838913f1405e1c389749f7b0dfc5ed40ef81de0cbc2c38387202e2d8e8e68fbc9507299c6568854910713e413d47f189ce188c3f891be81df220c197858701de2a0c4b48957105a24dc27c92e295074c541978587203a1ef47e18a832106169c5b18bcb21ca2eca841c2590ca215fc83cc61f21424972541c32f0b0e40743e3868d20f2291c5418a7310aa13e480c5079865e161c80e87bf02e60dfc4458bb31b5e2e8a5b1cfc71c520e445b184f91699220e077832f0b0e41e44c0858704b2194449b837f11ee0c441ad902706aa02d44415079865e161c98a8c5a9fbb420c5334c5b98b6237e1bf819186ee28c2077c32f0b0e03bc328825906c245d41f5826d232623dc49d838511bd03be328825906c245d41f5826d12764ab48fe8e3d1fba064407792b683230cbc328825906c245d41f5826d12764ab48fe8e3d1fba0d848ba826d2326161c0c88c5b96360de452341918b0e0d848ba826d232606447e089dd86fe29ca0c8c36122ea09b449d9193032246fc62d89dc83230d841aa81470321316e3de876f01d6055c0848e4518b525be8cd8be8865f25bc254832e81d303a4010496f92de2f4c83c838312e125be2c292b920f225b41c38a89239a25ba95cd079065e12dc95c9313263324744985313a0f20cbc25b92b925af0dfc7f852b984b21944188835b06a24ae41aa51fd8ca247f295cc1bf025602d481351fd859a0b3c95c5175863247f283cd31320f2311c7e087bf02e645d454592a706b6487c0648bbf183941e62c292d694c341e45305313865e4c4c98c84af17394c661979313095e4c5e1bb8b38a6274c5c98a9313148239845d65313a62a4c4a98bc32f262e12dc4425317a62a4c5c1bf884ea62f12dc197c32f25a94c563288d73062237dc1ad825906a20d541f891dc8e4b119c92e432f865e4c1c2c292a7239a496c39283eb13e20dec7255307a60e4c4e1bf837714551d060738740a6234c3c58a5307a60e2c52987c37b13954a8e15c8f049903169c7e3496f871227c248ec383070e2902478cbd1156a2f5a197d2a312e224744b1896f0b0a25b41f5865104b224c4478831106b647341aa88d919020cbc13a81ef104e07747a048f186f223c2983c37914810cbe1979306a61b0964328831106a20d540df907525594c2e05a8354a60f4c1c08e8020a39f473c8ef5309823e022a983c251044209b2197c231065d4b5e5e783771c954a8e1be92d08f2b4b441bc8ff08bcb4a8c2f2458da5ae49720f4c31503d1108e2c6842283d3138c0f48795208d4c162cd8df4a60709d43ec46b982221ae2980c5ab0f5538162708d92898b13a42624d23805238123bdc3fd1a4505760ae877aa3c3044478a4da7a4a21052234cda7027908de1b792e708d611a411b822500411dd621d81b50ee93ad60d9812e9d67020c04381ec883b478475a841d08363aca75acf8f08423ad28f0ceb71f2e107c7c84177a3c205dc28a8e4e85330a640cb52ff83b64142897d12f0e194bf68f19238a5f703e4953512f837644ba97cd2b506614bde2d18e30855f01a415751a789de1a521fdc50d245e469c1fd52f5a1660c22979c2131a790d1e1a3922aa11309cc16f8d669ffb161c46b471d8bfe1572169d03b0e39080634c86671fa2181c17e90df1ace0804146817f05a61052262c06b0e5e065c1fc84c49af7168c03582ae8f571aec7fe85e68b9b16742e643758a820ff422e83d90f5642d46a3876b06ea422262fc6490d3635ec2dd8e4f05b6363a46bd0f320b91ece05283028dbb1ecc913429998be0662017c02f053207e402d88d70db9471e07a91c6a5e31a842f752ef816a04aa6fdcdfb02554bb622d92bca5cf4b9c19852eb81f21f0c311925c996b04e409a8cb492c313644b0514b8b52452a974c5d3080933d62c28cf4a5cf188c1b752e584561f0a971c1dd0d2933d631885a919e94b862778e6ca1bf01ac86f52df81f24974311832c9027167440951478a7e451a96ec5a90bc94b6e25b836a9f530b4c9664f858b52164c2f245919f623ea42c88f848a430eb42904df7803a4a9c392925a94f319dc33885ee94d70b441554a0194d6280453c459f8b3e37da04ec43701391eae1fe87aa95d318cc57447419f720dba1d4cefb1e320ef478441a7834e0ea41b98741210e059291fc6331f99486616882aca20b19a4312847188e611c401050b78b4607ca76dc4370bc2115a4b3c5470b521df23c3c6370f0d17f60b985fc8dfb196c3df87a119ea0a442ca42bd8c6216a46bc87190dfa33d43e2923f0d7602842f2427da16e0dfc4b341fb83f60af413e4da7835a4862653cedb1d153206103905f06a11bbe02886ee924b00a43ab44f183761e5a1c6c4f1071a2492500ca8709fe29b24fdd1051901164e20d85928e33419c38c9134937b33fc41680db10a923864de892306f623824f9c9fb140216044f941cf882a481c20041918322369c0e7405380a60ad48634ca19942329a11dc5a104754b5e311846908d6464c3e1448187b212042ae508d8c2e18842bf4149829207ba4a7c44d0bd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a482d8fc717460e4459f465381de3c3c41b4109801e0dfc32981091745194e00784b7111504261bf800f0646468c0778be922e61684934837f218a222c1b0811d23ea2f2c5d9838b021117ee2da8fc686df18c406b815704260e8c2d089ba864703bc00783f1064608cc117836f0a9f44c41f6c58521f10dbe0778323045e003c1f891730b0a0ed2191c0ef07e20c8c2c283ed24b60dbc87c43ed81de0fc4191858506de0ed61c28379136d0c8e92d80ef06460dbe2d083a28647003c8b8416b846a088c01041578cba1efc0b9873520120c8a063c54b0ca218a42bf83ef018d03a61ce8d370a9a153c07440c78ca248049268dfb24d9003e00791d501de3fb40778599001e3af497888cf0d42436406386290d42435c2219033107e2322063c3010b324314328913f07de096413280c70115038600a83a323f218a41d3861f0c32184c1b740c782460d52007c0ef0b3243fc8628015001e3ee4805806d81ce4972007c0ef0b32401c007405986c209c2007c65700b212ec32b80ef00da1664862900b001e28b446781250ca644f48ff82650be60fb48e5400f919e194c2cc90c5024a0d54453801d002a214c87f90351f820a141da907f001e01c42fd926480b3402c0778599218a233c1b08fd3023a03849378157095a40d47a691f7018e17cc0b585a700b1402e0778599200e03bc4648fed8466496a7e0c8a710a6441a514ca29072228fa516c0ef0b3235ba455c7d3074d10be6e3865d0f7a3f0c5178a011c521f4487a8555072228b2036c5992232497c8fd90071bc21534217806d0dd6427486288ab09763fbc24d8428885f1664213929d085e110c33a9264915737842a6861324be0d848ba84ad04be39d42f9406d80da23048f741d7a476074c0eb88aa9f7b42f41564f41a00602ea6c3c64d075a145420047638d62166c6c387629e570bf42ce85f89cc30dfc5294c6b91b231aa6f8c6a10d62166c8588762939b27341bd8b169b0f169c6c34de3a39a002a46cc383070223626e6c383104d31661be8930987f2f141c1896297730ddc5a44b0786f62c52577c38312a50e3e1bb8b6e821313e422d838f15de2c1c06481091bc526d66b9800a81df03bc4da4b7796de0ddc5eb49b596ee0dfc1bb8a2b239a0e044da4b77962a0de452091cd261d2d7e5af8377178d2a0e90f800a81df2a0c2c180ef16c70dfc84891cd168f0ddc1c089b69507160c0778b1706f2290c8e6837b139929761bf8a7093f70e0c4aa49e3871227324d8cbdf06ee2dda41ec87106f620f24c8c9fb18b1146e236851a92a3119c26c8175016e0eda450c07f22c1096e328835106a6096c091808a8fe30e0c48b47cf8c563ee48db40fb93621f5202cc99d0aee264402c8e288017002c1c1838906fa26a2074c0fb01d11de678881391d211c968e381988d631a8495044938cf619d42f8436fa0360dba077c3f101de1ac424991d50fe2232407786b109261fc48ea85c707de267439286a123b6363a392c25907de12dc2e386a11b1e1f2c2768e290b4e4234978918524da02f465546b18b8635f426783ad075611148c2808a89272ee435887250fe228fc12c849314751c963588bb914960d6c5b146b19772194412c877914ba1ac453688a1187e0c4498a835b239a07bc4a8835120be278c5a381d304ea3d02358cbb90e4a297435887f120951ac6358931514fe297c84185a70f9d29763588bb90e4a1de45418a5d0fe22a1e1c188ec94bb4c5452e90831be2169c7954a839cc21c923bcc3eb01de194412c836122ea1de493792ad04da464c541472597722a1c39287f114ed2a1e3f88a868e4b2ee46e686b11f821f1c3468725202a1fc61ad930c8e4b0fac328931514d2215c31587f103ba361453e866908ce1c9485086249b9b0fac077865104b20d848ba92ad04da0bf48c9899c97730dfc3588b5317722eb45d58bb1172e40741c387bf12561e8484185a71c5245fc27691d1223d2ee65a9837f0d6239845e28bc9173640743df87bd0f42402c1f582590ca2420c3f885a71b9a38a48bf8bb909da4742730c25909252d4e18e8496892740743de876f1f8618bc36090e509f20e2c2d3908d09251f3e80e87bd1f861efc3d08fc71c5244741c884ed16c22d4c8bf83f90f9d37c612c901d0f7a3f0c1f58df721061fc42d3926d1f8e38a46f880bd072213b471b8b449bef0ddc5994493a4da04242494c6b92620e244e54b63a61a292a3bcc36104b21944178834f211a111c08f840725591ac632b847701de12ec1f582590ca20d848ba926f255a09b418091930d621de4541ca8305fa2322541c651258e0ed408f835502ae03ac8df49f986f22c3a3bcc36104b20d3c1f793088d630fbc6be84cf065f070c04540ef81de0cbc2c3858317b6161c2c1837f234247341c089f881df0fc407746ab86fe299a077c32f0b06161c3588a83234247344fc80ef071225d2077c6570d620cbc54191a106b60c442c38583189a3f043df817301de362c953921f065637dc8cc80c901ea308c1108779216a31ac7f68471081a1aac3844a83865e161c358894d8b063ef2358c32f0b0e1ac44a68a8316c629ca541c0ef095e466c4a686b1065e161c5b18a82929b0e1c358c32f0b0e1ac44ab8bb30b0e4c544ee46b181de0cbc2c3919b256e253447b91cd0d6125362c3882d1cc212bc4a652b7865e) (ReplayFast.packedGroup 6 0x1a40e0865509d601c42cf822d00120a342f88493010a19ac338852b02da10ba28ec37f14c510be80a8fd5085d0706001806905fa1674038859f235617ca034c0031e6a0bf42f985a700d240540b7c9d51f8d05b6238816f07fd01a62e3808b07d6000c2ce927f0cea3864001927f05fa17cc24f80690b3a13ac10f85a70cea3cd475d8471127607040b68ea909da38a480a44eb94d609aa24fc2fd0b3a0ac4156821f235501c600b821f1f6d01b624f8afe8007000c03884eb00da20ea275c9d100e111ce51d82f186ee2892038c071107a16648a282f11d7a101c34c90d90a2a363c00542f1907a166417890c5002a172c2bb43098f3a2e82178c0710d3220f42cc91450a9a199c86282f9003a104430484eb05e211cc28e816d061115362cc925f1bc23aac460854d253920f6001883b823a160c3e9cb4713991f461bb8b9c8ca7003c31a863112120e1c50b40e18c62194a036c59909ce3784070861f00da1f4a038c071001616643ad85768b9708cc8e4429b986a13cc61e40718006172c14d84af00e10a6e001829b0b972ddc2c189b08537002c03886a10006275414d901d1f8e1f443df87c90b4e13b40b9868f0be635d416f81c709520f044db93110b06172c85a8bae8537275464086b080e301c400780030762275414d811d1f8e169c2f982df203a1f2434787d10006160c5af883b038e0f044e6483b851220f4298883a907b0a2416f8f430782498a41dcf811eae0774931429b907a160c437837b107501c6005800f0aee1f6c118800313920d9419d89e300e247944ea83b102f204cc7458f7d05363ac24f1c59b0dd6475c7f749d5801e2bec2c1849e93a3274407488c893a3000c46d858318d527268e1918491b7272446d8381126527261c189e293772b0c1c189088007002c00189858aee163607c858c8d83474c4ea433b93ce08c411089ba8007003c267800b0676138c35086c10c52166489f89ef04be000c33e46c1801e002c19d85770d8212a457485c70d4220dc32e87bf0f7a05cc7e18985139213b41f78d8e939340a473c89c88d831a842cd86b11bea17141d883eb1c810cee00784cf067644fc11985768677261432b800b001e1b0441b86350cba1ef439d87bf0f4205cc3c9857713a2169c1f8833b15a612ea19dc635060a42341208ff50676272698889b71392269a4f3c32b066603d48e249d1906e3f1c91089a715f60e6c8dc88cf163243dc8bb49c98736233c85a8b0e9377471c8e2832c933f0fac8e34985963e479c4ea4883964a2cdc5ae856116c11b06007859b231215dc441838106ee269c4d989bf0d820fc44d748838b3646240078883134e27244ea86c107e22712441c00b0b36462418e8179163e0dec4db8b1307e2220c5874837906e0e041bb899e906f2a7c1bd89a08aef20dc2bb8985130d26de4db89c28ad710f42b549b786f62c32467c37b161522ae18992f890a70f645ca44cf899e35f40e192228f9f268410b8ac08f6b16643adc233239247c431091548ca718cc31a8ae28b972e342e4c3771651167e7de82aa845308a47dc454f8a1a13c472744d184661f6a23acc6709de312a202c1bd0a550fb6560837715550ed60bb81690a1a1c321d6c3ad06ee0e044dd43ad93a20dec58d43918466167a0f4c37f14390706238816d0e1105ae22d8f2481db0d9456980ed03d104768108381160d04268c78ac081df0ddc52040598aa215fa007c0ef0d4a03bc00780590cce05ac1118235038203a408e8109072107062a583eb0f9d05ae077805901d2003c08e810922820e42092c0b5038104262cc9267024a47e4732405981de3fb407786a502d603bc007805902120e421d3c5a10555016608e865700b212ea084c69b1b0e19343ad8108864739943a9840480b303bc007816b06c2016411a8323045e0e4641b854e87170b3c13743238c9a166434c88ab22ea097c4f7405981de003c08e8323073a05ac02c836104da09542a686a50606020c1fb43238b3204942e480c70d320d8432691f109a218840458199875a35c20b5c0ef1fda047400780ef1e1e066411182350a9619343338629074e4a6433d912307d6331c882816b08ea031487488c8833345040774039807200ec0cc41258d3217ba08ec0ef06460fc4092811d046608bc2a7411d81de003c1f883230239049607786a5106d047608e83ab074619cc24d812486df09c41a2826a824b193472a8404823b193408e8125218a19cc24e8400823b193408e823523fe0fa48df411d873a0e8c310867302390c8e00780ef0d32148428f80c705e3022c18089ee823b19341ac82551b4d042620389ee818f0eac2e5920c8047144429e400f81de003c06381090d4a03a4252802307da03bc06380e9001e042417840e9846603a2084c00f01de04242c283230d4a008c1da4109801e03bc3529172818f03bc7f6836f0b0a031c077810902390dbe0778fed01de003c06382f18d4a44c208ec6a521f10426191800f004603ba063c0c702121614191800f01de194c08e8efd0b0a0ddc5cf411d9b8e19743df8173070a36bc35289e6818f0424191837f0b0a003c07780231b8e221c1b087b50fae0ed42d0822f218a016408e91f717b20e2c55a8bde804744843288259088e4934011912305e2031a084c00f01de04243298391070a0de41bf836f17b50e4600786531862)) (q (ReplayFast.packedGroup 6 0xdf449a42af855e47341158f0f095e0cf46bd8971002e007c275921c867b2ba400186590f7a3f0c19e838f0cba1f044f08b2d06ee2e423e0cb3f06ee2e8a32ec65d13c226c41bb8aa10ca62cc232ec65d174e179455c465d86ee2d0c3298aa2867b000c57486590f7a1dbc39d833d0cba27845b4868315e90e3e1c792d48cbb30b43e08ad8871f2bec32e8ab5071d0cf6605889317ea2cac19e8ace855f4734574822b1e1e000c2f989c3095e31848ea89210cb227043df87c50b464c044ad82af24d527064f089c09387247c4448be516322ec419e8ac4923f0e0c1bb891e9383244c4d8cb950bca2ada489c38306ee244a4d6c25705ea099a1fac3f5238925c66bd90df05ea0a32275c5a312e20a0c2754971851a3a8c95a42af87d60aba2a7c6230a9e48ba4b6c7cb032513ae14682f509d50abe2d1862d041a0abc8e249479f8a15fa467c8cf1381019e033803c927f2b7448ed1b9072a0ddc5514909806a1522440d2f30fb51f063e0889a8ffb18d45d48b1111021ff4478c30b257a2366231854890d72d14435883d88b620f2441cb33166a21a422f883d8222457c62f483b938626b44eb90a71071179631a86590f8a1aec3df87a11f9a150481685ab22363c7c1cd85e48f832cf460a839b1b9d1e76088924f1a49197657d88f081c70d948e280e2847311746a341079e1e15da001c003020e08de35285768007041c00185fb046e19748aa8239075919764418237820e17ec1198331046e03948aa9254846f161408382370d4a236a1f6c383105108de787800a820f000c0838c5b046e12bc254800f0006041c96a82371b160eb411583ed10762b1a1f6c003020e003c11b8d8b06ee2ac45bc8b3f169a3efc2a0845b0f7e1edc0b9830522f5041e3e081070f3a08dc41e9297095e12a42c3800f07da161c11b879d09c6003c31a865d0f7e1ef40b9876f0d062da458a886f16722d24329811108b62efc5b7848f0192192434d84ed225e338a41ec587023908de11b800f000620f456388c186ee2ac241ec00f0b0e0fb411bc237107a220c00183ad252e316a441c003124120f63e082370b0e1e7494b811c8f3b161c2f9c79d25a108de11b883d0be6160c0018b730b0621561bb8bda8be7000c41e823716d60ddc2f9483d846e041e72585850b0e041a11bc003046e316c11b87c18b0e4c1a272d0c10c4908de001823709ca0eb42c6863525aa0fc43e0883b96362f845d98ba31f7e150422d92bd0f7d1f0632b8fbf06ee1efc59f8b4d02e642d47518fea89cb08dc31a8587023a08ac975865d0f7a1cec1f884e50c6a19743e3868d0f7a1dbc3418b1510de07749558ea3164d1a0e1bb8885175a172c5ce44e58d0630ea11bc003046e0fc449086350b0e19743df87bd02e61dbc2728947104e172c4a944e58b0e0e0c5ce8bad1ab2221211bc003094a1f0427289210c6a161c61f865d0f8e1be441d88271262254c08881dd046e236241dc6350b0e19743e386f907060e244428bad1fee272c0888237827a032411b47c1800618d432e87c70d1a24842c387c1127e0e0c5c547c18b0e30fc95590a51fed1e761bb8c588d0722a45e290a716b9152639d81111a4a0cfc0fb82c300e61c6c269854908c214020b4c69b0b76192428683fb02d21c32329c5ab244108e64a5823881c7038c00d9198847b08cc2fd8365065508a607c92eb24ba08f411446098b6a48822fdc62122ad17ce5e9858317b517c662385831899172e0888e448b8b17142c29260846b08d48a045c79e1e23222e2c9750b0625c22cfc0c912c115862768d30893f1d343e086e8892716ac64842ada0ca0e1c85c416f93f62eba038d2b910a901a6537837f1759002627380f9046d000e0078003001205b4001859d05fa003c00485f30bf2165434c85a70925002600182fd0b3a01c400182fd0be60024007865709660dac2be826e8013000c034816f055a1cbc17e927f1ace17cc865869900110ab60b78069000601ac17e849f0be505be0018561055a01a42ce800f05fa070441585f90be6172c13986990b4e439c32e87bf0f4205bc5bb858322ee328a2b0c003055a01a48ea929707e24842156c00300d2167400782fd0b2a1584040806105620ab410f828c8b2b0bf42ce8f0f045e0e322b0c00305fa16742fc85f30d32169c2b0849382de124c54b8583151d158600182fd0be6169c2ce85f90d3219d403481c123aa171c2e2808b09d6087c2b0816908e242cc1db45618426003c2ca8a2f0ac218bc80e8fc71c521ef45148fc309e61a0c51e4595801e084c24b862f203a0de471487bf0f7a1e4c7e188830d0647622b0ca7d14d2296c7178a8e8a9b424452140ef81de28aa249c4930b0614ae1bc8abc89270de41bf8b14885f2a3c2fd8a88871b09ac7da82aa83830194838406980d2000c17f859d1f7601c611584ea80d3000c03482fd088e17ca034c00f000616749698069231201c40b6c2fd02da20aa038c00325a6167403491890d3249fc329865d0f7e1e843c982fd0be2169c17c800f00e2167c12e827304d6084c7f4827d11ea15842ca891d0a8e25b2034c00305fa01a42f981c1105608ac455817e838301a400182fd0be6169c8ea90150202003c32b836b03de3f1c714838d10b213b41c38a2907063b8c06991b882db3ed4115826a80d3000c79a91d50cae0bf42ce800f095a) (ReplayFast.packedGroup 6 0x7360e6881e89bf024400184de855f0e0c1c088d4855b0abc0e8c0cb0122038400186590f8e1be43de876f0f8a18143df87a10f260ab412281d10b7234f46bb87b90a9200d43fb83ed095e218c09fc1cd070e04fc51f80c92002258451e47f794760e1c49545b98006024406582ad03a21e522a4c6570006024406582ad03a20dac1bf84af03de23447a841d1845635b409684df06aa07442a4888483a308ac07086590f7e1e843c98d3d1aee1ee401a84af103a072632c87c50c0a0fb412287c70df21ef43b781cd027e03241988961060a37e41be845f162104fe088901f027e07240e88dda839b04444979001125a2584064901f027e076c0e68dda8b6f4af415e4549822212bc0f787e11df5137e07086590f7a1dbc257883c89b3071441041d98222407c09f81cb03b2376a1f6c5470b6e15ca122c5470b720912156c8f5000608ac6b6812d123e469425781ef115a3bea065c091055a236c04880e1000619643df87930f7a24443fb822b02de0fb44998887100a2f3c69e8d77006a136406480cb06620c142a444d9a03e07542578bc687db000c04880e10cb21ef40b7876f07da136426f838310290fb611592e7019212bc0eb901f07d924464b9838317b123ee4e28385147523c64f2914b188d1dde33386990eed23be38c908919e92166096812f003602141434845971a4b2c931916c902b25944aa882920022572403c93703ba25a23f0c7e121523fdc5e240238d36008a076cd7301d91d3e16591fc8e5f028476d454f8c662c22106c60f0419058604f816089ab185c2a7448b8d36361a098c34b026111ae01f8ccc84f3009413c41e383461d3a0b0c1a303c504261bf8ba1111248a45d8409181e2041c07882190122043c00181610aee195c1b584af09ce1f8c78a8109095e197c3e3868d0f7e1e843c987bd0a8234f4059821304fa0dfc18f9129157e2b1c55d8ab70a02122c736416181e208640488cef021f195c1b58003095e197c3e3868d1412283c4218a1303ba3614508846724ba3d4432f87c70df205e4064818d030e47b40a18eb91e62042c08792c923e6058a048c0f1020e03c42bb8161000603c432b836b0cbe1efc3c9809101664c1a0b0c00301e2195c1b58219095e139c0b091a50fc63c520b0c00301e2195c1b5821901220dfc23984cf07623e2c42c81111e2a48b4096846b24b902ce17e8d3d042609c2048c63501e2195c1b58003095e197c3de873b0f7e1e843c9821909ce05e4397830724660dfc1bc83850fc64c1c78a91a50a8235dc69e87b9100e00d41908215078e02cc77284fd09aa1c0436981611e62061c0c58f511d72024402d472f81e2195c1b58003095e197c3e3868d0f8a1aec3df87a10f2608642738a2f0aee4c1c2a08d3d042609f43f18f150e5e28ec08888468e5f1cbc038884924262132397c1110e5e29ca3f1d22d25f91cbe527915d14d9171e1bb884489c30e144d0427f87fa2eea13ecd7b233a1cba10cc0f10cae086425d827d23aa232213ec0f10432195c1b5810100063b9440a85c70cbe1efc3c9865706d604047728d811a7a0c8432f87c50cae0dac25d81011dca38ac4648fe31fd23ff413e84e10b464c0413f880c8fc324c441381dd12c5086607880030cae0dac25781ef1ea215bc2e388ad0006234432f87bd06fe0e1c894892b12621f843f188ff103e48fc2a0821911b30c1c46c880691a3219c473884703aa28fa433c3831fce23ba3f8c395151d1f6e47388f70ca623ea2dfca57146e282c3298a5a86ab39343f8886681e30d5400180f100161a0c2688d730fb6047441b82130b7d03c61aa83651ab603c4449c3eb01c521964db838113112076432838306ee20721aac3f102d3000c0b4835490d70e2441a47fd91fe0e244d0459f938a0e244954169a39a08ac78781690ade195c2cf84ba8f3315043cc465d86ee000c32e88d71d462caa2cfd2eb0006224c32c87bd0ede1efc3d087930be60e3c6bb8d3d0f72150401a883d10ce21ac43288dd200223442cf87fc91bb2a7c1be88fe90cb207c1be886491a319643e386f90f7a1efc088901f027e075401f88f1122121ae497837d1625219e7268b0e907b0e0c1bb891b11fa245c40e900125b224642cf901e82d3000c0b4835580161a0c41e8651062209641ad902706a20d5407291dc907b1f0408e883b8a96455a3e0c8930cb21ef439d87bf106e002c7e6854104264bac3e0883b06f62c343cc8b0e907720ec4e292ed13511f0600588931f9a084c97585410cb21ef439d87bf106e0e041bb883b135e1e6622d920f23011a0e2b089cf06f62c622b0c38106ee26e2184c55707020e0c46a88d10f32234a157c2af139e0e2449a42af87020e0c46e41698c5a475415792f7239a224c8ea82af1e1e000c25787c10cb21efc3de87230ede219c2f984e3061205a42b0883d06ee2e2a2b0c5f3112619643de876f0f7e1c8c2b083770d062b022b0caab169221ac2b08c5e90cf224c2a08866912718cc31a912911070ddc5524867800619643df87bd0e461dbc27584e302d20c244f0883d06ee2adc7ff92bc907b2a84433883d16450c26271816911060ddc18484ed18bd220e4418aa289d713ac4f08c608f83000c55786350cb21ef43b7865d0f8227843418b688f832e3c1bb8b2a8cbb2cf41bb8ba089d7244c585837d124d0e3e48f833d9632))) (q (q (ReplayFast.packedGroup 6 0x37e7e98091002200145dc8fbf0f7e1e8432b80df0b3613a421283f922fe169c35884ba81bf000c7df87bf21e60ddc59140c1800a04fc008400580223efc3e286bb0f7e1e840b987930122000c0608169000a037c0e581d903fa08667df87c50d761efc31a8003070620b4414882722961c6467a8fcd21e6205c13982df042613620ecc45b1f7e1efc0b981d903fb08cc11d41d99f7e1efc31a81d91166150495e887083b30c747df87bf0c6a000c2a38df9257a0c3c186886f0a8e3efc3e286bb0f7e1e8431a80031f9a33ec3dc90f307ae0f7c0ec8875229620ca0ecc213051e09f410d87dd0acd072e44c889d0a8e452c38c8cf5107209cc16f822b038a4a4444885a11f0a35dc44b40df8006037c0e58fd31f7e1efc3de86350f3237320e5cfbf0f7a1efc31a800303961e643da88b28397116c0018df9060a167c001845b0c6a3efc3df8547257a1ef43cc886e828317ec2a440df86ee21a2002cfbf02221ef43b78e4500223efc3de873b214e03040b480910006001459f81411675001632b80910022030425d91d5000a16646f08619055a0e0c1c088d2800b04447df87bd0ede18d42488fbf0f7e1e8400185ff0ec6001418489d8800b3efc3de873b0c0618d49198463214e0c743df87a1000605e459c8fcd19f61ee4484863502223efc3de873b0c060cfc12187c50c0a0fb469283932466118423187c70df21efc3d08fcd19f61ee401a81d909fa001406f40c1818200440e5837f0b8d072e7df814f8f7a1dbc2e540c18cae0dac00880910006030410c84bb09c603a478a8111039503060088091000603040a781cb86fe212a0a7c6ab0a3a05060888fbf0f7a1cec85387c70df21f1435d86050c6a151c12283ed22961c642d48cf525ba15d417480430486345c68c81cb0e4e407c0a08d11004e37ba060c657012212ec8ea898a802344a400186590f7e05cc04880c11572216c55d801101e236bc504401181822aec0488ab908b644a400186590f8a1aec3028ac30a8e37e41d28ac70e3216a467a92dd03fa15d40508011029d0e9600180c11576024455c845b158637e4182885b225219643df81731ab223fc1d284df1582167e11985990a9345548e444df8f7a1e643df43a5818205ae504810786f22a7a060d129000619643df87a101220304078821902d62e5c43f8a3b01ae041c1c280690c0227142a090f3042609f45c3416b8122030410c80f1020e0e9443e884702d622121d2c65700060dac25d84e302223c54074c12f197e48b48f440c1a252000c32c87c50c0a03a40608baf17660e362a381cd8b5215ca060c0c101d244a400186590f7e05cc04881cd04660e3411d8b9e87333e147f9438d8a8e08cc89486590f8a18143df8173071a16a467a857505be0904135438d84662e8c11dc5fb22f5073600186590f7e07345cf8bcf08b6150495e8b16839b000c32c87c50d7618143df85470476073438c85a919ea4b742ba80a104860e345ce845b257a053e149814e871b19643e286050a8e16a42ba80430d764b7467a80a10e320fb43de873b1f9a0af491e83991b9d073600186590f7e2e8c22d92bd163503060749129000619643e286bb0c0a1efc3d080910cae0dac0608f15008207345d7887f0ff628ec5d982451ad633d496e810d086602841c29050839b04440e640c1825a04bc65f8e6b003600740608085010e0a3475485d31c8d08762a382450e3216a467a92dd03f21bf405082eb0e5a087211dc547000621f4445888508b616da0e6c87d108e222c22d8307226e221a074c0e923aa07347e9823a855b18b441f423b81d2475489480030cb21efc3d08091071a151c1568b97175a43cc11d42ad812244a40e682ad071b000c32c87bf0f422e7c5e790f310890ab689480030cb21efc0488547055a2e7422d92bd16290ab600187c084771d8c5c341cd8d42024432b836b000608ec0e688fa8477211c1c28834839b044478a812f1cd648b404280871dca363c46681cc81d3024490840cb929608ea048c0e90196137c048423787060ddc47e410f87060e0446540cb8b1a043c04880cb03a30dfc1c188e2821f02441bf80cb021d0246065809101c2000c32c87c70d1a1efc3c9885b15862b1455d8ac119d634f46bb803503a208dc2578abe846f163447f87a108ee07541c48537234e26843a8816d2255074632c87bf0f262b0469e82131aee1f1435d87a114121f3c8268ac304fa2adc7c28ac70393167417e838c8197032c0e48229046d07365178847130e287c08882751e2a21647bf41c9819616340e481cd0006024406584af0aee139c07086590f7e1e4c32b87e300120dac0e89307051e19643de873b0f8a18143df87a10f2634f42a08d770f7200d415682450a920c1c86d821506f20c84919846308c20af4009872900fa34648bb85b5074a02cc44543a59a4a407c0d083a48a93478442342ad9486221c40288d883a32ebc5d68a3b06f20af40598bb2839b072425780cb0d06469427380030cae00243f1836b1e2907260658985095e032c27386570fc600241b5813f0006478436f413f86fe0bc2065c0cb01d31a9407485768197024407080030196074415684df0b3e31ac32c87c50c0a0fb412287c70df21ef43b787bf0f421e4c69e8d770f72084c01a84af039a21ac32c87c50c0a0fb412287c70df21ef43b781c9027d) (ReplayFast.packedGroup 6 0x4347df87c50c0a18d400181fd1afe2fec0e68bfc83fb3efc3e3868d03fa0efc1bb8b6b25562d720fec63506ee2dac6798cf5089a31ea0e5c0df039303c40b640df8212043496b8109021a001400180df17320724477837f07e22a220e4cfbf0f8a1aec1f8837f14a62a2425485a9244e43ba06fc2fd0b3a07241f8837f01bd072634c85f8821304347df87c50c0a00140708635000615044f08383039203c40e5816d043207f42d181090c6a3efc3e286050a8227841c181fd0b4618b43e4868f0f8e1a34718821d12ea075c4b287ab0a6e40642d385e109da1ea41e0421d9f7e1f143028635039a24820fec941039a250a0e5c1c90c6a27842a08fbf0f7e1e840ec81cb02da07f46038653180507f67df87c50c0a18d430481cd181d072e7df87bf0f4218d40ec89e10a821f140b485c91f7e1f143028635039a0ddc59641c986fe3efc3df83830c6a27843c987c50cae0dac0e488e90b4602cc3ed88f70f56169c37481ef10ce3d420e4c65706d60dfc31a89e11f7e1efc3d0879303b2072405985be83933efc3df87a10c6a07644f085410f8a18140b483f10c6a0dfc52a837f039a295a086c6350006043432c87c50c0a4c1c0788bcf0a8e07245eb85b50ae5072608680e1110a000c31a86590f7e05cc0029307039224c49548bbb0a32034c3e2860501e22f3c122822b063a1f1c37c86bb1002200c147816d17a612a410e8cf525ba07bc3f084691e7107260788bcf000618d432c87bd1f8607245eb85b515f6341a0e4c0f1179e072c0e48bd28397396c47783f91716470413f41c984560bf4415859d029e0ac40c782f9259a0cc2086c0e10006072407881fd021a05b423b86350cb21f1427585a31242179488887aa821b07f40e480e101e218d400181cb0c6a000c32c87bf0f421ee43e3868d0df233ec1ef87c50c5a11dc49084eb0b461eac71885a90b5e16b44438bc71266034c0ea810c83fb072407880e1000608ac0b685410c6a19644f087bf0f8a1e84302827d172207345c641cb82d238220e4c0e10c6a000c32b836b0cb21efc3c98d77039211dc0808ee520aa11e442387a311cd072600186350cb21efc3c98d3d04261e844f0854104fa28dc1bc8b0a81c30244432809101c231820a7c6670d32204a070c00301c203c4048814f262e000c0788fbf0c6a05b43df87a103b2001425483770c6a33ec2a08fbf0f8e1a343e286bb0f7e1e843c981cb03922cfc7c28b208393308c5f7915d1831043609e81430a6e0434742416985fa167434c910f2359053e1158635173a2e7c2a086590f7e1f143c987a10d7635dc13e8b8502da3e145d141098212194c4bb87aa82132604304897481c315dc00180050122038453086350cb21f1c34687bf0f421e4c6bb837f10963fa42a0863503b212a45268a5f03ba4aac29b8fdd0b260bf487540e1973a18d432c87bf0f2628e469e821306f20fc45cf82bd03922e8a06fc7f1085d02462528005812200145574091800a053c4f4814f01be0424001816901c2001432c87bf02e602440fe89da829f1a94084c091000a037c0b4800301c21964084814f06ee2d2a0a7c091000a037c0b4800301c21964084823b0f7e116c0a788bb116a14fc95e8872829f024400280df02d2000c07086590212053c11dc00301c219643de873b113630548538b3c82131efc0708ba117b22ec45e8853f08b64af458c40df8006001432f87bf145e02440844011a1a61e9a002c011000a08ec087823b061e0cfc008800301be05a407086590f8a00141cc85a307da0e0c4dd890d0612241a1ccc0e10cb21f1435d87bf0f4205cc1c189bb120a24344808547073108ee002883701be0c3c19f8011000605a407086590f7e1e84002822b019608ec6bd81d904e62bdc89a8af28477038411d86590f7a1efc1bb84608477038432c87c50c0a1efc11d8ae088c31e64555430f81220014187883687db08cc92f433f8022037c0b4800501220cfc1d2c38312050cfe56b85470006038432c87c50d761efc3d0833f15b6452c4d180cb11de2b545668f8519f50cfe8c1830f8cae475425d40df800a004406f816f86fe283a06fc0050022037c0b7830f108640bc40d430f995a0dfc471416f800a00440b782e98d4a0abe1bf913282df037c0018011000a05bc121cea30aed07667e68541042609f20b7c65f0f7e463c879837f1415037e008800501220dfc50640c185960972002c00500223efc3e286bb0f7e1e843c98091000603040b480df03b2090c0b786a5055d05be0b48fbf0f8a1aec30287bf0c6a000c174830f02de0e0c4ab914b11a90c3e2d1838312ae25544a983098b521eaa174c00304762bba121c003012200447df87bf0f261e843e286bb000a03040b480df03b2090c06582ad87020ddc4d741418b420502121cfbf0f8a1aec0018243055a311c62288ef11e10ab67df87bf0f4218d40018fcd0a82084c13e87c084873efc3e286bb0c0a1efc3d081730c6a000c11d8c47188a2fc432985470b5235ac7c2922707fa312c1fc847b187630cc22c850d235d08ee2a090f317ee07345f941d9982e304c2a3914b0e3233d44eb827305be08ac0e2929117da16847c28d771821037e0608005002202446fb80df03b24b4c00541d98182024400880051bee037c7df87bf0006195c0ec8aef0f4215043b184ba83b30e0c4a990f31279)) (q (ReplayFast.packedGroup 6 0x16740c286350046000c0028169094e2e844f0859517a105a60118005176212dc2ce802302d206168358b8e82d3008c0018bc9101620240bc8005026605a45f287771742235c9698bd082d318d432c87c70d1a1ef47e184f9220643946a1853507420e7c91a844f20dd055e69480c9098900d634c84008047008c25680048047001401a823b004608f400185f30c6a196c3de87bf18c21e641aa4023806a00142688005004600d411d92970c6a000c32d87bd0f7e219408e87990559032e3dc917f0f620b048a140358aee1a94079823b0046000c00281330196072c7f886350cb61efc3d0854119f63f343dc80350c6a196c3df81730f7a0e0c7f487df03be23b2065d30702f208ec31a80230006196c3df87a102e61ef400281330a8233ec7e687b9006a084c1bf8473070205a42bb815704fa032c0c2844d149a1fac0efc45b07ae2efc390850082d308ec31a80230006196c3df8005026605e41bf84731f9a084c67d80350f421ee42a087bd1f8605cc3e2857704fa032c885816908b627841eb8bbf0a021fac390416982d229a20e5c37f0045061681d8cf28047008c079c4b700090366112921c819f001407983651ab5008e01180cf047a0012011c0cf004600140018355096617cc31a865b0f7e1ef43cc8c60819f00140118245019e1a9446440cf8c6a000c32d87c70d1a1efc0b987c50966077c2bb81cb11ce28fc51d87e90fce290451c827f148e036435e80cf0a82116c2d183d70f6e061418687ab0d2a14dc26985af0b5a13ec2289108848b008c12292d3119109160118635000608ec32c87bf03be3e6c0e5c1cb1ff5077e0b993190a82077c18383870f6e3fa422d892a83971e4c1908d3c8047001425b80230476072c0e6c4d10009072e0018577039a072c4fc8a3a8397168422d8d6f048a116c52181cb1bf109162d08d6f060e0de46fc8b16804708ec01180030c6a19643df8b9b17562f1422d8541257a2c4a011c6350476008c00186590f7a1efc7518577023a21943cc8b0f06f627120efca39177e28ea011c0030c6a08ec32c87c70d1a1f1435d87bf02e61aa40bc80050266008c18e8245173a2eb408e8b8b04f63fcc22d828f07b613e427d84ef17ae2eec26e814f162a2f4c95e92ab089a489c0ef8422848b18d432c87bf0f262202011c003260e18d432c87bf02e61e4c69e802306420de41228b0c84ff008c52042458cb21efc0b989e1177e2e1a11dc4b3000908661d28ab884170e041bf883083b30dfc52f41cd841628e20e5c307021107260e9880682af19643df87a11332299c4f081d914ad04362ce808105fe4b3415540cb94be27845284023947628dc85a8a38800b008c0028ac51216008c0028ac5021a03c457e8157019626920abc63100062bd42c68ad913c22b3c75189a4821b008c50c800580460434002810e821b000c0118157021a03c411581c90b42072c00289bb0706243438c90bb19e9072e5618ac720ce16a438c87c504e61aec6b182aa8393008c0ab810d01e2001400181c915822b0c56385410c62419c2d48cfb0f7e1f143d587a10d76168c7c28ab6821f043c3fe41c98cbe1f14302838313762434318838c82af0724086c023000a02460e8904d14110016011883702ae0244011800501e2000c11580cb021a0ddc5558aa3155a2ac446b88ef154104365638ac30c621c6408682731af5055e011883703920012086cab91582278455b400580460014059c2af09c22822002c0030046001432f87bf01221a943d087930006463c2a08d3d042609f41bf8a0d0aba282a002c0050046000c504885b016612a40018ac70cbe1f1c34687c50d761efc3d081730fde1fb41478abf094a2ae406b85fd02ae11f40e682130bfe09f455b40b38b2a2b0432b836b0cbe1efc3c980b28047008c10c891f0432008c2b0810d019608ec10c802306ee072a11dc58d021b043410cc02304320cf2114d003215508660118683004618d410c822901962f42114c0030b1a2e844f0821d9d462e3a10cc023145e08643528bd08433008c44480030c6a19643df8735000a02445d080d720ee278483d8bbd171e084c28d840b0812437a0e6ce6d089a489c95581a30bd248d415d92fe839719745b4410d98d2008e086802300150386043871081bf26f467f889c8047037c10c81cd0196008c078821c8047000c00280df01c208640e680f1019618d432c87c50d76008c0e583ac8047138c011874c83970e041bb87d313664b7422683ed03950866001863501c219643e286bb0f7e037c00281cd01e208a40658219075a1f4c38c8cf50d820a4c69f89a88047355c0114219800618d41d688650fa6151c2d48e5b0e32179c1fc8293238226a44e3845d257907362bb810d8d4a037a070c0df0b321d6c06f85950aed037e06f80e1023904261858a1e81c3037c07080030aee03c42a086350fa60eb432c87c50c0a0732070c0e101be002a070c0df01c20424078810d04324c441c089f10c1227d210cc0e101be042408680f10c6a000c32c89e10f7e1e8410c821d86ee0e043e98609137d0866467859b0dd60fe48bf87b10d8216d4931410d821a047431a800313c207f646781cb86ee0e044d5410d8d32199c98241098aee037e084810d01be0ddc96740df8396037c0788109021a001425481fd06ee2dac4778b6683fb072c06f80f10212) (q (ReplayFast.packedGroup 6 0x12ec12b85a70d0a1f5c1b386af0d5a20dc145879d13d5095e271826104ca0ca4002836506ce0b741f7896d0f96478c060829b19f908c6025836707ae00141b283b1132e09a4144825304c6095c1f880ed133e08c4119c58d097508c61988315025a14bc0bc83ef0f9608cc19f855b053608c477f428984d20c0c144826a874300141aacb8306ee2faa144c33125620a24108899e84d3012c1b3835481db03b41348ae7118d0c0e8469203060609aa14dc29b07420a6c2f18e62874336e474c439b87360ddc1be89388737248c1c18b1c871b0ddc1c18922867f3a6c7ac8f631a463c62199d1e303250cb60f38408861f13fc0ac427b84a609aa122cba506ee2d02119cee71d2e04ec7aa4231871a23120fec8c301da1f6445c40ed918623142d588c6818309ec1228e6880db0a2c4e9404b818208cc115806d00960cb407681fd07420ec400284b5132e08c413f833c84630304118830f03fa01b425a8655009618b4002899704420ec407283270665087610e8b2e8667140c3b68020852f11c41ff40c180960cac189829701810cb6187806d076200142e784b5067d0c3e025829787d60cea145c37b07022c72134c8c310ee22e44639303108107f6254806d80960cec036920900da3f4c025826925be0c3c025826900da001496f832d003e0a2c1f589e30762463414b81fc843b0ddc5c941fd9f4e3e1c0fe821c865b012c134806d000a4b7c4cb9225061f46f4811861707350a5e3e986830b6a33e210dd1b51a2501b6134821b0096007c14b83eb00da0ec42028f8c843b30ac10e8b4081ff03fc82d8c2080db012c10d8005132e489400f829707d601b214bc22b12e101b657d806d134e0eb414b86828437007c1f5832d079e455c08e83b1079e455c00f83eb07d2012c13483ed04360a2c18741fd87b207f210dc04b04360cb611580c0843701b496f8afb07e601b410d863d127e116c57d83b701920ccc1968213060a2d5a202c3ad0d0616a43e9430f880a0c3c1d644058b221a0a1dbcafb127e01b429f83b707e716041d643b7890207f21c5cbe706ee2dfa187c5810fa509a602583ed04d213a419d919707e509a6025833b00960fb4223801f19b24b7c1f98269204619141c585d884d3007c0bf882b000a0f341e783b1000e18b44cb83e907d6455c32a83b7055e46343b6852304d23ebc43283051f4a1f542ac90bf07b20c3c3db43f387d6173a1f6c3cb06750ede26e91af076e112420243df8102020c2eb4303859e0c0a1cdc32b063a0cb217fc0c905fd0c76064821305ff04744328683232207f210dcb5119760e6c8dd8b0e81ff30c46138c2c809703fc25c804a81c72dd41bb8bdc80df4a4c155404b801603fc79a80ff05fe002c03780e315d60c4c115828f076204cc18e80050436265c1f58ca10095086e2d185cf02fe0aac17a83f30ba901be07f800b04562bac189828f07620bfc099831d000a01bc4cb83df1942173c025cf651d3a00a402586c50a16086c68681f91ef23ed47c343df81fe0bfc44943db8fa22ce21ebc00523190e969388c2e861f43f4602863f15a10bfe1188d0a818309c4060826c84d30abc2918f83140a2b9c343423789364bd207fc81d061e09a425a800b0456356c11b8037216e03fc5758623076200144cb84a9245a3d2475985390a761e3c1ff840f05fd0e8637d812c873f07540e98bcc87331604462430f993e09a419988ab046e00dc005827104da0bd412e830f071f0fc425d4269993e0cac19984af09621294242922d00160e3c17e882b05a209a21c7c1ef076218743518d93000a265c7a488c51162228c463928b0a9e44021c6cb050222314a1aac00511c10cfe4cb8ca11f190cf6446837710ed0c3e5758313045626b4079828d253d0c36042807f06050c260eb888685373d142f18f5682d30a6c0b442ff883a2cbc1be894485ef06b479742bd8b52124a14dc2bd0536160484f847485370a6c63684ef189d0af615e858113210af614d8c82855f30e46448c7909de315a156cc2f160a32645bf8c75194a32a4149c63f06e905764bf8c53118a2c145bf8c8502ba31d213fcca71e1509ee765813b02723b0213ac6690be9091673e8e70847b319427f8c4884773a146ed808f1d6d03fe00e801901fd08de3a18332839b18b4064832509c905a60b481cc844b48ac7358e4e81f718e407d8ab4843b09d44ef41df8b5243220e6cc41190e13fc62e4169986e315462e410f9b6a4002086c5810a7e1202079c64506ce0db2067c45d22d1024686f8d7b05922e0201ac64d006901be086806f05ed008e16c8414800b001425b8091004620dc75180f28123008c0798091039a033a048c0231552024400180230aee033c00281df02f2197c3e3868d0f8a1aec09987ed0fde2adc0b48595158d03ce11b88dc819f0874011800301e6033c08740f381e60e0c480890711ae240a079cab71582235c55c40cf819e03ca10ec023106e001494b80f381e6008c0efc37f03970ddc50340f3804600140018ab71582235c2598ab88047008c3418023071e001494b80f3004631a20c2c71d08fd03ce00284ad01e505a62269227255639b42f492350576068c83940f380462ec40b480f3179105a6011816917c2202c40481790c6a001409980030cb21f143e386bb0d1a0874955844d1cda489c0d185e909ee0aec83941698046) (ReplayFast.packedGroup 6 0x166025800b0c5a0d6c07686670c920b7402c839104d21634122811d0456168c03590df1af602445be826304e608c422c861f002e007c06c857f0a8203243b4405985ba0d6c025800b00b20c142c68245043a0474787826904620f642a080e106ee2b2488b8bb481c32d3c88b8ab280b3038416e804b06b603b4324866706ca002c316811d04563c3c972833104d208c412280f501ca154431281cd0ed61d94308876f021a44141298da9233e0162086c33d02820ddc5a78b5916ca400455940e185ba012c1ad80ed09c603840868315064a05b414c806507d64712086c00b01c208ac16e835b01da199c34d84e3195e012c2dd864906624b9407283b507f609a4086814195922e4c5da8b1d17822f8c5d2864106e904360058365067a002c1b2804b06b603b416e80e104564b9419880e509c616ec324869b076a0fec333869b09c632bc13485bb08261924112823106ee2d3c5a08b59165e2acc1fe83d91a950386025835b01da133c16e862d254a20ec2d240cf8a1a135c1fd903919c5012e07084ab01c20d9c912804b029e05048e690d1254e0d7c07a8221021a0cec26690cf0b9e19cc06784050a463e840b48f9e829f378c0a0c0e122de03b2070c04b05ba13a46f6811c819f11c42068709031610aa036c64d0331012e067806d0096038492d92a7239a3fb497d831c81f3473408e40f185b60a2a036d16f01c2033c036822b154e03e400586a506760fa407840f982ee2baa078c0f106ee03e2086c6470d3e0db2036c00b22de01b2070c0cf01c2378c02540f996ea2d3c5978b6d16fe41a45a040f197ce2f545ee8b93176a41a45d240e1a2de0b72067c35b01da038406780f121664702078c0cf041a03841ad80ed0c5a1a94078831501f103c623680f10cea42cc0ba40cf80160d9c106822b06b603b417d8141029e05dc004810d05060e2c1bb8b75165e2dec5ac8b410b02033a0a7c2fb06ce002c1ad80ed041a08ac0a083310f86053c08680c903fa0e2a086cbd515922f745c98ba5163a2f041ec853f0c7e0c2c11c40f988de08a2078c64b0a3211b43868401037608da070c0f101c203e419480c906b603b41b3800b041a0504086814f85fa053a086c2690716043414440e181e20d941b380e1046505de2ce882b05f24b32070c0f1041a08ac19883150c2e188c0a0835b01da0d9c00591d50d36138c0b6817703260bfc25784ed01c20ab4149830282db143421486230c2e0b420aecdb91b8103c6005829b02ba0d9c07880c90d4a05b407881c1216625420e0c29b02ba0d941b3800b05ea07044628895117e228c45288b11186117c277896685eb03c4064829b02ba0d9c00582f5095e05b217ac35b01da0a6c0ae822b044e49a430982f482db0e3414440f1853608ac198835b01da057407884d506ca0d9c4b084ba82bb0d6c0b640f186ce0a6c115800b06b60d941988315025a188493483130c2e03b417a81ef02ba0c3c07842f58d36008c13582f51b4e0ebc043851525d1008e12e82d700450a261448be6861f09a4149c58101c5053e0a7859d031e0ac20fec283021b0ddc5ba8b2f021a2d020e0c1c117c62e4c5da81fd179a1dec5e041c1838225ec1c1895f128a25643bd896a81c3199c34d84e3076a03841688caf03260bfc27682ad06060c3c1188ac9163a2f745c98bb517820a4c5d242ad981a0ab4629430f860608c41bb8b2f16b21bcc5a04303983e2ffc6328c95191e42fc4b342ff8e1a06d420040e1893e1d3428880e085f70d9c16ec00b07350b4634d83b5245d0a6e005836711c10a265ea8bdd172604345d2420d86ce0476036800b8016473400240f181822072005c00b1fda0012005c0f1000a0474188820d00164a9c07283e923310476002820d15060474144859b000a0a6c75e92f1060237c424587cc85370a6c9084289800a083454180050512084c17f92a6853726d4002428ba20e476c1ff4289a4b6001208ec0f1000a0c44106832b0426003c82e8793075a047475087d284af14fc2ba420d86b60012076c04b06ce001403686a501d907060ee81d312d503b607681c123aa012c1b3820c838303b40258367000a265c118806d05fa20ac13981c106ee2acc5b68b830c7643ac3ec41c181da012c1b3800500da20ac1688273045608c41b2833d132e2f545648beb163a2f3431d830b06fa1f6435c89390b4e16d45da81c117ba0fd4327833101ca016211ed0f50b6a482c3ea41fd911a0e7c49c40ed81da012c1b386a5041903b60258367000a0e2c076800500960d9c65083b1132e173c12b8289047a00140fe4289800a0a0e1bb8b6c84af0d9c5ee8bd5047b16047d8420d800a01b20fec37716e9056642a8b7281db012c1b3800506aa07f4076823d02b20c4c18a820d09c60fac1f7802100ca357c196872484632f8c1bb8b7a82b3012c1b381fd01da08ac19892b1047a095c271836525d600144cb83f107d60fbc8e38253042209ac139828304620bec6d687cb0a1e0562134cb6d06ee2f5212bc06b216d08f6025836703fa03b4115836525d60e3a118c61f0c2a0b444a341fd80960d9c002839a82b3056457381fd04621f642d58b0518a631d478d8c0c84632c046158c51061e31c20acc8b9183e2be464e8c4918ca08f40ac40ed800a012c1b3836504620ec44cb83a104d20fc4076858d06ce0d948f28ae7000a))))) (q (q (q (ReplayFast.packedGroup 6 0x822114c07f0e8a04cc3aa84a125dd082e76f8f6c80033dc47b9843504163ab405280a31ed2083c741803f1e7a3dc421a808d0eba000437781330eaa3c8c023c4a10179000601f87610eba34440f18001008d089e7b8820f869a3dd2105cf711ee610d4741802503fe1d5a104c45303ff10847b641d782f205f479180b71c21074e0998755027612740928ece805b00b476741c99e7a3a0c3aa813b0e063b3a0e2cd3b1a7219f20c8c2c703e103ee0e488ae81f3075c18440ef82aa07ba025c85f10ba113443040358996486a011c3c5083e0dc43d6805c803f098c130801f004600d402583630322002c0778fb503a6290c5448a930702265450b8a43072a298c0e280f9145e03ec2558a7083a7002c0e9837711be002c2c08a2a83a729042c08a468323012c1b18fb50016098c13083a70aed00d600f800b004600d413084b1152a2a740e08a9924be12bc52c84a5150a113412d8a7481df2a5c54d8581151d008e130804b04c60d8c7da923101c1007e025801f00160d8c32186970046089c2bb401f8016007c077854d0b0206420e0c2291519007e01a800b0d32007c8678232818318ac25d401f8d32098c755801e80b3290c42881dd1501007e00f82d704121a64333804b0c4e190c25582a68097002c01a8232803f002c5178699006a012c02c8fdf0876100454a8a59150a169c16c86150c96151c12e8a75003e0c140608a7b235e23e2060c45f0505016601a805900cf002c11940598d32199c31386431cde008c81884950655012e25a800b25b500d600181d30cae098c130824100160a6c1b5864d068a09541a4806701da012c5298a411512213c31880590cb61ef43e3868d006a1a6c3a68e4f1b4629bc27685a7041d00d653f92ab1ff22a2c27680348097002c02585a7241a368c34d81ff148629545498a81089a0b4a025c0c101b219340058a4310a2295402c804b15021a6c7278da308921f2c17b404b8cbe012c3e38a930d1a485401a406783a6098c03386991d55030631891471af1019e120826104c6074c14d800b0cae0dac1a280ed066219340338851108e18c46bc87c50f8e181434682570b4e368c243869b09da2134902881921be082a033c00b03a60a6c32b836b068a095432680670d36369a033c24104c2098c0e9829b0016195c1b58345069203b4198864d0cbe1f1430280671b4610042d384ed018207045498a81205623cc86f8a4305ca2652060cf891d123d747848139026e3d1c76c81ef031a061c0bc90df1d5e3c9c0478207005e3dea033c1d30ce2002c130829b0cae0dac1a0834904a203b43268667067603040f780671f720cf431240c18ce2002c32686670182120c3128fbb067b19cc1e986ea8677002c13082630536195c1b58349067a030419d92c2867b002c0f7833ba1be15da198c00b14820e044c990df0f290a6e1b0800483a7002c24b80030c5e002c120865b0f8a181400281d30dda28ba0e9c00b16c6290a02cc1c7053607740e980590752348c74d432d8cae003c1b5432b99b2007c73a4325812e4334871431d8bba115218cc4bd0a450c560ee8b5a861f000c88d43058822452422190368607027c70e42ff8ce60d720ebc1332476075c0ea8bc68393201c0ea81c917950a06250812c81ef000c0028651000a096483c857f05fe497407b83eb0c560a048db42ff8b8612bc23284670c36169c00584e70c5615dc2f5859d092e1d6471987c5140246b45b842fb9d1e3a4c25f8e7285f306d496042f785ee0efc1dc8f5885ef3d1c1dd8f8885eb116c31b84f921ca1f5c357848c85bb13e422d8790800f0ec400342db8866106c36d42d18056011c89d80971e7d0b1e0da81b71fbd0ab68da83df207a175a153c76d06450a6e1d483bd02723a2214ccec91cf604dc77c4297811609240da8f4c8527430c07e91bf26150a3673f855b1d19019e07b8066847f19d48b3422d8c2a08b200ac01b002a08fa144c4f3202634a2119c233208a28ca134c62704d10a0e277877c84d3199c34b8fd084b713e42998b0320c5094e27684291401091652081dd109d08e62d88c9680cb19440324237977e4044889423386ee0de4524422b84b2002c1158cdf04d908c607b925c845b187c31191ce84570c6405a822084532a642c08a94844b0a9c136422184b24352032d0d5016a477a01ec065045a03dc01e421f8232438210ec52b0a99084610f822d0e8224ea106d0a32591081610282f71de908160d281a91e25026605080991d2107f605a916680df01bc5be41fb897a3f5a0e6c857070e20ba0e0c63104ad066626e8296830b0c6412d417789c625b20bac00b040905b687d924682d30b1c2b5414f8c7244020a0c17923d504760ce86d4821b35dc6e98ca281eb1e4c07a40f994aa0f6453140f587b20612079c66908ce46da076c6a501c101be01b806e81cb16c44be40e1801615da06cc00b1f7501be0378de701020a32067c62504223ee2048c07f225901ae026880f03f5016679d8f0102723a02025c6dd2555002e02583f10096002c1b380f30c8a1a5c076831104b2435481380b5028e477a005c00b00b20b7408e92970975016602c92df05b9002e07c80ed0016199c34d8e050239002e02580ed00b2002c08e822b15d63c3c18282dd00d62a9c134814104620ddc2a08b4f16822cbc2de8ab280d71a6c2dd8649019d) (ReplayFast.packedGroup 6 0x3db202ec0950db2017202fcead1d06108476f86c5209e1ccc1c486b4801b108436987610d6a017c006828f052a3d6c7bb86811ecd019676e8f0280c710dc21a8f77240e3dca016c02d1d0500be1648056805b071c099813b0eaa3b3c05a802d1ee600bc2508281017a019479192371eda3dbc25f87bb1ee1013e0058100805f071c0168f7302763b3c3aa80970266188c30b8621009e3ab4012806306960c5c7b58f6d016a37546eb84a1017a3c8c0be80231ede0f2c91b901b0afe3d6c0bf802f1ecd018e0e3813b1d9e1d5405a81330501013e0e3802d02763b3c3aa80b5012e00fc099811d009e0a0202bc2a3050d013e0dc8f23037e3dac04280371ee6068c05a8335062e0c448df812701fa05e40cc804f1ece0afc1b98057168a12fc1e58f6e80af0dcc02880d506e601440b281a70e020b8a027d09b0509000603f80010c2e013c79e80571d5a3a0c03a817900c604cc09d81c91d9e0c4401b829280c7015c7568e83007e02947b480631ee6013c79e81a31ee214c403784350002023403f90e30d861b2436685650ada33440f280771e460b843774053807e068c21a80531a22438a03ac0571d5a02947b480631ee6013c79e8f710a6210d403a870f0ada083a03ac0571d5a02440528f6900c63dcc0278f3d03463dc42988001011a01fc0b081e1077a04cc7b5834b0391015e0318f73009e3cf47b88531086a023410484530ebe413c02b805d004a3a0a02bc0751d9e013c79e806f00fe05e40be805680eb3dc40318f73009e3cf42988435011a060c098404f8002020c03f80810f4e029c7568f690406013c369807f0102020c3d38ead1ee21e347b6404f809e3b3c03f808101061e9c7568e83000234443a28137035e3c0a027c06f00c63dcc8298f230352000403f808101061e9c756804f1d0600940538f691ee2018c7b9843504760ae415a8f6b1f523d9a037c4bd015205c4791806f1d5a05f40c08f3d1d9e029c03a803b04cd01d600084bd015205c4791806f1d5a060476780b900c638dc082406f80c6000431184bd02e20ffc26d867b1c6e3c8c054817901463cf40bd8ecf017201d482c8327062601ba0b8c0a902f2000403f879681533dc40318f73000202340548ead009e05c479e80a71d063da401f8025034206bc78181ff24923c8c0e981d700b63dac95186ce83ff095c37f41d7814e3da4741800109e2074c0c386d1026e3b3a0d7c0bf09423b720d0c0631ee600040d481ad035e3c8c7818f6b0696330a0b8c0a91d5a3dc40318f73086a023429881319eda04ae210918b0e6504760998755017e128409540a99ee2018c7b984350002023403f80a501463a0c7b48f3d007e14c40d1809101523dac1de82b902c21c1c3bf8f050dde141c3ff8f23091212dc05e40a9817e068c098834b091204a428381330b661c3c0f040919ee2018c7b980a31e7a14c40468f030eaa17b43858d110239018e0008f71011a126c0ff8f3d03423db4741820b05a200ac36186c50d920334827856502e23c8c0318733008a0784756852f014a02447b484bd077a058c7b580b10419018e7b681ff04163a0c16886cd0ada1b242b2800109363cf40d08f71011a02a475680a51ed2018c048852f0e5e07947bb83bd0a5a3daa031c0a91d5a07fc79e81711e4605ec7678037000202e47b6820b1d060b44361869100c63dc425e84031ede0f2c8e2909520b105c67b681ff04163a0c16886c30d22018c0008f7100fe030c0b88e0d03ad02a67b681ff04163a0c16886c30d22018c79e80011ee201fc0be80a91e463dbc061817102db12f4201406380c63c8c0bc8f6d0002126c0ff8f3d03423dc40468e8304160b44015874b0d861b240228ead019a159405281e11ed214bc1de80911ed612f4098816301623c0a031c1791eda000424d81ff1e7a068430b86231ee202340408dd51d06082c01f82d10e96344475680a500c2018c7b4816d0bee3d9c7b7843300a506860d0819f1ed608360988f028153060c054420b83fe126c00086210c2e01fc6ea8dd7026637ec3aa41ff9eda01fc04080830f4e3ab47418d031ed200040ff8203851e0a7c14a8f5b1ece080c14241ff9ee2108410541d7897a075a0e9c0010c2e188c0408dd5051e0a540e941d788063dba0e9c16d1ecd04768718e82820b05e400581048153075c7674057a4ea3c8a016cf3d03a63a0a000c0011d5a029413740019bae375404180011eea3db424d8f71011a10840548f69014e3cf4741802d02263ddc02b923722d63dbc3448bb70bb63f62089c4370639015e7b68f710842015c7ba8001011a01fc6ea8dd70af215ec1e88f6f084e10cc229852f11420244266868b097a132400183511e462fe49208ad1023a044c781402d9e7a1d843af8d11209e08a401640a980023db47b8842100ae375c6ea80831eea126c16f85e31d0602a410685391fc24acc21b8f6f1eee48dc263857880033dc4041807f01023dcc21a80010a623cf43d380a71d063ab47b481ff041b3dc40468f752592178c66a41ff800201fc04080831ee23dcc2988f3d0f4e07fc756420b841a1ad2104c1ff1ee100067b88f73086a000475680a51d063da411387611a22082a000cf7300023a0c03c8f71086a023412d8f69014e3cf41048ecf0276060c39e874484b7089c3b082579a224b22104cf71086a023411486cd0ada)) (q (ReplayFast.packedGroup 6 0x6f60de8af083db2ebc0058a5c815302a407041e58c82044439d876f1a4a4534247417b89de456208bc17b022d05a60bd816883c705ec78241e182f63a9a0ecc17b08d5075e0bd8dda83a705ec8c341cf82f61a4a0e4c17b218d004e0bd8012838305ec82841bf97ae214c5d341bd89e613fc56f41a9837606f47ef41a7a2c642d20d0d08b0016289a0cfc49922b506668b38100831f0cd406a4189a55e0ca4395405f829a1c4c02f41858006162a023c14d008d060e0a691e28303003c32f417d81ae00ca0bdc00b0fea1fa41bb87e482e32c3c1bc800b147505b6005898c82cf002c81f4165946e0ddc510416186fe2ada0aec37906fe2c2a0abc00b143d054676a8f07026e3a1a0a5c5b105b9051e0ae8298828b3d2c7a8855b1e6d04c68479040825737140314125993a31fc3c38c64823b34ac696867c80bf456c02f8624822f010c92141158b620bd2068cd05039d019e03380d08227420401b40d1801600dc84080e30b020e2a033c0670122002c01b80d70226032425280d1022a17c42c28c44822b03440058037022a1614886411581a212bc63e91a712c2318a068c00b006e161c4a640678122002c01b80d70226034406480670b8a071c007811501223714005832c822b139c1994113874a49cc6124091812222f4459858701c5043e34e8f2a820b0dfc82040fd945e000c69e40f3856a07e467340eb85ce0d1a008c01103123aca06ac00b06d5031e28f8521018e022a05fc6650a1100460d8801080bf02fc02f40b9834a4922057c62b01e502ae35c86032329013e0b98723009d02a634e82fd13dd025682b85e681070d847154081812a04aa03ac00f006e01d407180d7012101d60078c248023062400840678962019a037c10f1b090196259806380161b7a02fc3430259015643d837f1091014627c917c809f11740ab4037a50e0702019cb9b00160762016c70d07561002006c081059e4a0a000c00d1d9e3a0c01380331e7a00dc7b78055005a00047b88f751eda026c89d804f08360f146ee86c30d9a156c348856d1eb6100c7218113097a3da47bb82a10946111c6658f731ed613d4041403380663dc429880371ede00b47b6804f1d0500ce7b980371ede01540068ecf005a126c7b68033078a3dc404f843308363a0c7ba804f2276377429786c30d9a156c06686910ada3d6c0548e431e463da415080af033a093c8a8846b04ee3d9a01bc05f1ee2014479e80631ee614c421a809f0832114c01b8e8280c7014479e800d1d9e354c7918e83242e12f47f7405f80be014479e800d1d9e3f5c2fb84bd1e46485c741405f80a23cf47b8809f001a3b3c0168f73034614c470f8f6d005a017a028cf6d005a00047b880511d0600fc04d913b0d860334032843f079648dc03a8f0300c6022c220900d033606d47b98f23022a3dac21a86ef072e059c25e841680c700040168f7100a210fc91b80751e063db4741913b1a2202147b88e83013600fc000806f1ed606ac13780631b5a1b947b34075829606cc0978075049101960068ecf015602b403240519eda00b405c86c300a102e6690849b1ee60034767802d0912128408b8f02813b1a746a740758e9e09ba027d13b02320b6a01dc0550866106c7ed400d801a12bc01d84b7009d00ee006852f005a05e401d8ead031a062c79e8f23033a3db47b8809f03c2017e3858d1100a344ec741403b9eda05e40168e830e963dc201bc09f005a087a006cf71005a000402f84ad02a2051c79e8e831e0600fc7b68f7522761b0c3658d110d221adc03a8f7301523c8c028803b1ed2178c00686d71d5a3dac01b809d0e7e3dda03ac02d22761b342b686c90aca027c29884350bda1b6c0bc80748153111483681bd1ede05b4292403b805a44ec36285290d863484015819f007e027c0008dd51bae0144058924b0dc2190405481e30d263dcc21b84331eee3dbc39f878107963dac19b80b909a607d4010803b01d63d6c03a83e281730f1c1e4866e815300b489d86c31a421b8436485650056067c00082b301523dac18185311ee6111419740a980020e4c15f924502f205f475682a32091017e7b880b91d06017c06a4075800210642108de71d59017e0168f6d22761b342b686c90aca1b0c0668d211e7a027c02f80c90002375c0bc874b1d5a062c0c78f2300a206740f085311ee6126c09284bb1e0601d49259249015222745db8fb281ab017c02740b99ee23db474181ef005a05e40c6874b1d5902a604f802d1d0600fc015913b008a1b0c364856503c2112c34982b305c23da471e826c80eb32ac4ff405f9ee211dc2418f6d094a017c20c80751d0502460489277117102462c1839880eb00b46ea8dd7013600ac89d86c50d9a14a42b683e107ca0f0c1e28f6f1eea48dc089855b1eee3d6c3c0857b2035017e7b884b109663db47ba805f083642cc7b7405f805a000c44a402d9ee2017c0168f3d00ea3b3c0a2805f005a3cf403a8ecf212e0a3c0c68e831eda00ac04d803f0266000478185271ee63dd421a81ad03da06c40da8f231ed601440488f690572154a048c2a301070afc74f40759d063db404d802d1e7a04cc09b8f0309423b7405e801d1e463dd403a8753246e39947b98f6f1eee12fc20d84031a3a044a03ac133005a3cf474181371e0606cc250812f1dba00041f7818500df3414137405f80be) (q (ReplayFast.packedGroup 6 0x40c678801700b60a3c4c791251a99015e6a480970cf2181c30786270c5618b48b381950036035419a83590e2e0b3402b8d4c80f719e4315862d017a07f2016c0150cf219c431586770c5a36ac67480f5027635940e280bd005901ae31686de801b0004036800d00c6334c6cc86790ce218ac33b862d012a04ec0dc811d005b02d40cc400d800201b400a80631b3219e4338867719a6025409d92ef02390006053802d1c5601ac001800d07de029c016806d0c4e01ac7158003001a10c4071807b0002097c6dd8cd303e2388c2978df301360464086407b8ae2111c716400d8c16181c203808b1c420034078406b802a19e4303860f0ce2183404381b5036e06cc0d880d106a6389c1ff80d903ce03fa016c06d0c4e098c06a802d014e181c30792c11cee07e40da8358805b01b413180c103ce00b404483ef0f9500b603682630182079c303867100d60344289802d088e1dd2035c62700d6038c03682630182079c29780d5066a0994072811f022601ec6648571018e33b42038fd8822736c42b881131b9501ee04d8df30d861b34842856d00f5047e6ef85711ca6044e16786a680f70434218807b086e101c7ec8e011bd1043631380e30c5218b422b85db0b02044a072c21f19d2039401485db080e10c4728809b0e9101ae03682630c4e035419a81c7002a0b7c314862b02ca003c0c0821f1bca33a43df87c90f261a3c041852f0a72394472b806b086a026c49282c3058a092c20c83c11f8e15bc0df810d17ad030631380d5014e181c30787470ee60d62041c627018101b600a86790c0e19c4313860d00da12dc1f7812507ce10fc222844706460ecc08f80050006020a08fc2af19423962036c4b700da1024316857680db005433c86070c1e189c306808502420d8408f806d1c560d4c00781c305160abc7134121800a01de313807681ff189c00282ae812b02546aa40f5827233a2044c60b0c0e0224006401587e20052078c6070c1e19c431382cd059e0d4420a8997194238fa072c6270b9e328472e409599a604e46cc40158c4e005403bc62d046501ae10f8e0119d2421401486c31bdd01763168c5a802b18ac0b280150c5218b400185cf1cba03fc02e82a1059237240358077000a0cd40c08e2b0f7e1e4c3d092bf012a28bc10b82631bca33a41628e010e36413c35a80e51a1d025629f82730cf219dc31685b50b52165c54d8c0f07f2085c21682a3140501de09385b50b52326a035c0030c5605942e78e5d0c5201ac04a8c8a80d7000c16482730c5605942e78e5d01fe0b7c33c8677000a06043df87930f4201ac94787b100ee0fe421680e585461eca035c62d145e0dfc5ec405d802a18ac0b280030b9e397407f82df0c5218b46fe805d00d628bc6458ca3070a1d644fb87bf01ea0e1c6008ea312e501ae31581650c5201ac04ac2bd191901ae315816501fe000c316800503021efc3e287930d764a3c03b80e500d6025462d40e58006163c00281810f7e1e4c2af82130f4209f44fe8385152101de603830f180501ae80b838703bd0176001862b02ca19e4314860f0ce219dc316805d0b6a151c2d48c9b1536001471581810f7e1e4c3d08385251e2f0c5018c0f042609f41318121258620340e2405d800637f431581650c5218b45178127000a06043df879301ea0e1c072806b00ba03c4205807681e330242d88c0a80d70014001862d145e0e1419a8dfd059601ac6f2405d811601740528d0e81cb18ac0b2862d145e0e1c072851b00ed0396072897880bb0b04045808d19d21bc472880251d4210dc02e40778c5218ac0b2812700ee117407841278472324a078c62d145e18c400180050a7e06043de8501063e3f3a03bcc730b6231ba00ac1290c0e183c31384ad041e038c0318015042609b4389807719d206ec04381271aca0d6409c8d051b5501de25681290c4e083c0718063002a084c136871300ee332407881bb880e04962238a7881e3181c3078087024e0d646a48d050272363203bc4a100ed031e2238cec80ef189c10780e30ae204a4256830100c60054109826d0e260cd42ed84890c0e183c1ac80c719da32e439f844719c233942038d050376330465e80770dea365a063c1290c1e181c2568627041e038c0318015042609b438983590602176c0638d690e7e111c6ae8d611a0a37cc6a086cd0ada01da063c4ad00c619c433b81390bde04a43078607095a189c10780e300c60054109826d0e260d6418080c70cf218a4306873f088e34140789047024a156c6cf401585fa181c307821f002a1c4c1328cc51b6215c46e58447080e049c6a28359027206d46c440158cf218a4338862b0cee18b41368cd3002a337c876811c841f083c001821f9b920994715420f895a04a4109826d0e26003c6f2833505fa33a431581650c5a29e472885a701361c5436190851c723f244ce41778c5a189c4cd4129895a098c16586790ce218ac33b862d19a6083c12e80170036040c08e80d90252355409b8062825319e409491e325fa021c0bb420f84c6334c18082cb0942018c063860f114e355409c90351b310836069823682cb03640b280048417002c9834201801605720b2c0ed01c2002c1008164841339845c5420181c2002c10093070407003c81f88d702b9059662d903f260e3ff4751815d82ba05920ffc401089210520fcd1b50491) (ReplayFast.packedGroup 6 0x3f42022c0010175010e000916a8077000431240358282245406b88e4805f130c88a85348053002c0148fba805b002c09840298016090a00ace6d255600540d181c0804f191c1b6401788b602fc6d740158142076c29b400d806620948204001801a0004944400d808e00540aa803b00024a1400a813321c21b2c35b804706c20174006802f004e005c01a802901b20a740bc82eb00f20adc0228d8c802f003400b83bf1b49005e3138001005e00b400a804706c2003401d928502664384362850b000a1b2c35b862d13360efc00b8d8c805b009c023801506c201740068213005a0efc01ac6290c4e18ac3168167000a2f545248ac920f61cdc39c85c10cca3a845df80e307e22ed2013c047002a0d84099805d007600340178005005a00049428177051e0efc013402da51a3692013d0e10d961adc313862b0c5a059c52482eb01b601e415b83251b19005e15b8d89051e4a041bf8d0c802b017401d800d002e009c316802d0bc600546d5402d805a3692013c017008e0174000803b250a0034017862b0c5a009c01a8da51a66337c05a8d5d006f04e403140358cf218a4338862b0cee18b42f185e11b5607146f28e5d0202337c0c48c43016a0a940308d651bfa1b1c09c80531c761cfc72b4027800200bc1354017808e00ec006802f0c4e18ac31680271bbe005c6998101006e05e40c68dc304f2342200bc017004e18a431380671ca1005e01780271bbe011c01d800d0ade00d401b80171a6500de00092850c5218ac3168101031205e40c6828f00863422013c04700ba00ec006802f000219e430586070ce218ac33b862d0bc600dc2b783f10afe0fbc041826b1bca005c0e2810103d6332c02b40178c4e009c0c78016806f003402e85e10bc6011c000803b250a00bc33c86710c5619dc3168de51cba013436192c90092343c01380370389013615b803f009a395c21a81e30dde073c71d8d83035a17446b2404da10a181c338873108921c4c19a804d1bfa0b546d392c480af181c30786270c5618b466f80b523fe0352023c001005e09ba021c0250dc500ee02e800d19c2178c6744037831a0402006c0011c1e333c942802f1ba200ec0068e0302a6018a006c0011a4e383c667802f1ba24a1402180d90002383c667802f1ba24a1401d80011c0605e401380370d8a1acc0a68d51015a03740aa800d1b29010e031803b806e1b1482786c3007e000433c81331c0600ec693813b026e36546a880470086028c0758e070586078c70985270a7248e2021c679032e036201dc133000218ac316810102f200ec68087331c1500ee099862b0c5a04040009165031a02d46ca81391aa100de0008edf1c1500d6017800119c2377c7078dc3250a0d5c93e402f8086000431486270c5a00bc7078e51006e000c01d8035042e32641728bd4806b000401a9285008618a4313802f1ca2015c01d87150d961adc1308e0f0c5619dc316807705620aac7da836f06c201d471a8d3302b604040c68da480af388c017c04300ae016c1478207000218a4313862d00d600dc001802f1b6e178c83e402f80060e04017406b8002385c6e482911bf9016e0368057000200d494280430c52189c31586770c5a01ac7da836f06c20d2403d8037000601dc03a8091056202042f1805b17ce347c6de83bd258606346c44081800218ac6938d512586063409c8d9480b737cc36586b70bc6016a03dc001250a00fc70b8dc91c76359401482b90356074c72e82ef1c9210cc0eb406b8002010c33b8057055601dc70b8dfd056a00d46e480290c0e19c417685e100d6397412a836f24a101de3148627000627ca035c0010c0e19c470b8dc900d601dc72e406d808601b203bc2d90ba6494404383ae80db01dc3168c5b0c5605940008e030bc2173c716405b86fe0bca017c6290c4e18b40178bd480af00041308e0304c238ac00185e30c5a189c94d4035806a0984669403599d2000c31386290002333c67085e3006a3262021c0570086016c2be8e511cba01ac6e482611c5501ae01485e105760a74176405b808633a202bc0430002385a021c0430002015c1308e028087016c0008057199e383c2b78db71be61b2c12c85690085016e00080571c1e17742be8e1a80af01742ef85e30afa394a021c0050b1500ee6e182611c4500d6662855b19b500be10b8a48805b04ec0314017856e09343cf401582761b7a006c37f2489000606c806d000201ac00a86790ce2189c315867702f2005c660800d017a32e465a818b097632c40f9852f19b6338429e80810bee10cc66e400d801a098c00b8cc9008600046608265198a01b4035802d002a19e4314860b0c0e183c33886270c5618b43069259197a0654064909300f606740528cb9097614bc0178ce10a7a13b43a9857f088a0b3c39f8cdb01160d6466b855b0a1e0ce41618ad515da00ec260402f813e338200bc06d00020034035802d04ca098c00a86790c5618b400b8d891b1a015c01a9167032a006c017809b1b4900be014862701aa0cd438b802f1b2100d600a86270c5612ec31690930cf219c433b818b19ee07cc6cf855b1bb2368401a853c80af19e468d8193026e02f46a0401780da000403580150cf204e409d8017032602f468a401780da0004006806b0272025c0bc826504c60054315862d00f6351401487150d8a413c02b80b70316)))) (q (q (ReplayFast.packedGroup 6 0x113406a80d706fe2e5206bc16106fe05c489c816681ab293c52d8a0b00ca28da025c04b01121b7a025c96f01aa2b1c572804b062a2b6a06ac37f02e2059c89c888a819f20447f940cd813e00b2065c02923c205c2063c45b1b7e4062062cd110391030e005837f14ed020e0418a64818340d41a740bf8f5e1e0a01dc0c5018600ea05dc0a1004f3c345254003804e000a05cc1e5000502a60548002816f06a4001409d813a000a017c02f000502d6134800281630b1c00140afa046000a056c5cd000502ae8678002814b4a5400140979fbe000a049c4cd00050236737800280ef1a5c00140738c8e000a02fc645000501763218002803f0db4001401b8cc6000a004c00309563bc4001800900363b5c73380230cc23bac3d286c30d9642642b4805f00ba3b44130801f0ab63b3202ec00300460d8c0058d350ae2017202fc00300363b5c0118363001634d40c285df00bb3bcc02e8e648013006c76b8e67004615bc77587a50d861b2c8428569001206142ad85df1d9a3bcc1308ed124f637fc0fa80768037000c25a80290006008c1318ed104ca3b3404986c3210a02340fb836306d234d404b812f025a39ac1a3819b00363bbc7748117058610e4039866101da017c776856f07a5025e001802304c63b441328ecd01261b0c84281f706d23afc1238ee9015a0be40a34093811a008c73382650e2a3b32046c0030046098c76882651d9a399c1b18369011a025c7648f1d258207bc8da8e770f0640340178ebf036e05e47748ec31dde0ce475280b10e361c7c8438fe50172145c25584ef037901de0bf8ed2803f000c01182611d9a3bc41b180090ade007c7da837901e63b4a018c26522810016001802306c6001400580a0800b000c03b8031000a002c0118ee91e2e02ac09b8e9880ef024c018800b014a01dc05080231f5605344944077804613cc01e80768127000c052852f004605241b4800b11d6001405280930dbd00c601880028127024c47381d501a63b22049c00b012500160018005006319fc011836307610016001802306c6002c0568133020203240528023015e00f405080771e2e00143c78f5702723a62002c00b0142008c05681330202029406480af007a01dc78b8fad029e05e479981a5016202e437f90ad023618ec37384ed000a015c957861f00623e8c1ce8f610ab629ba057c28902cd02b6001800b004602ae1b486de814b002c051c09f2081028680291a880ef000c1b18369030624a403b408f800612c4255800b0456424c1fb4043804a1b7a011c0250046018a012c4b90005008e001800b1d22389409984ab096a133405081ef236a46cc0bc808f1f3a010c7888c77035a061c0c68f2d1d6e12c4058802521263e4492983f700461b0c3228f97019a0db40b182ff03f5010e0018e77236a3ad472f8647255a06bc02140a1800612ac0058e9102663d3c09d877901423b8405e84b1219e02d411f8100811f3a44099808d011e025c75b8f4f0f0a063463b40a1800604cc09d87791dc212ac916409f896a000a04ac3630005022e06f808a810316c4040409182fa4102045c00b03de03ec0808ec4811329cc5238a9b00ca286a042cc1d188e2f4c5458315193501f6386807d0e0a3852041c0852049020631c8cb7177d01f670a81ff063101ee3108617088e15fa03cc45f02f501de0cf805680eb088c13d406589f20e540554059897a104a02bc3ff034100f626e81a0806311b40d0402f896a0642003c667000d008e0188022805312ac00140158962000a009c0e1001f043c001c00b000608ca004c0030b11001621481a0800703b410580d9000a06043e3868d0f7e1c8c3c9800f00ea000c23381a108ca116407084e70012084c00980030c4601d410987c3215d004e00281810f7e1e8403a800308ce0684311861f0c36185401480e10a821afc139803d0029002669e800901fa18041bf80c9095e004a00acfb904a2015a009c171179213bc0174003800a01d406c823100ea036492e80c901ce019425784a5000606043de800b215e15040098015063e0dfc0b886330a02117c0d0821d0aa20fac0574015801e06043df87931aee15043e3868d0f8a1aec014807501c20a3c820805914861f9c00a80f718b501660c087c90d1e1f1c34686f90f7e1e8400781dd0ff24aac6f5813d2576164c22781ad02d2074c1e04013801e06043df87930016016406c807501c212bc8578d7700ca1f1c34687c50d761e84014856f0a0a004c8208c5b0b3a1ddc17e9231235a09cc2aa87b108361fe2009c1810f7e1e8400787c50d7600a43c9800b01b201d407084a5000612bc8578d770a0a0f741ea8335051e085418f837906fe37e40b8846302621fcc62d80cb002616743bb82fd083601f424b823d235a366c0a74059800a00a410980e100ea036427390dd094a002c00781810f7e1f1c3c986f90d1a157c2b185450a860f74108925d09660fac2578065019207b4300904100b214dc8f68143089e042c0ec4003801601d4001800503021efc3c98d3d01fa18041bf80c9070e497449a407580ea0012014c029040101d60058029040501b65df816680d7035c0b34035806a018a02dc61b00b5019e7c98f8f097e3ca200ace6d244e253c21e82bb002900060008f4080bb000418d405b800208b202bc001019d014e0008174809b00046fd40478002) (ReplayFast.packedGroup 6 0x41400581dd000e01bc4ee400780222302001c0250052002c00386df02e2027c008800b001a000c820400d802a117c0b3809f002243c43b281730ede1e2400692e1157e0c1c05c400d8022027c55b90011711001e04f800b020a001c012802900161b7c008800b03ba02b46c2878b0d5e40041744007804a0044014809f0016001c00686df2082000c0ee8377144a00542778d850f161abc8008a0d001e282a001c1711412000c03c400d805200940038011013e0dfc0b8800d002a059c277800f10f636cc55b400f87b20212003c09f001643bc005800709de01a2003c01507b6004400580070dbe285453780c71481001e00a83db00220dfc0b888851b662b02000c01b000100160008155000a027c0f74005813e002c2bb800102aa00a400c800d0002001c2748019001e00f40aa800b002a00a404a81c7000a000404a801b0052017c058807c800f000400c8015003600a40aa91b51cee025402f81c701c2001c00e802f01620344030800d075e007a006c001012a002c006886d208249e4877837f17922afc2a08016803f025c04685a702ce13b429a878902e6002c00f8a2f06fe05c46d78888803f1e240b9801f06fe05c45df8daf064222140d3887a803f00043c586af0f121e8404a800b0dbe007c0b8900f1411007e000809500160ddc00f8a15018e29ba00fd17704e60aa4109815d034e289200ec00101c2001c00d809502aa02fc00e859d014a0bf413a401d800200a40aa809501c2001c0058019002a071c01680058096059c29b878902e6002c24b800506fe05c46d78054800f000400d8047000205548da8e77012a001c82183cb1c810066000805f0a963c3c04f9299046a03bc6b7866d0cf600640008235006201d41f580208033011401d90e88007000c51b4011812a0002006c09f002a00ca000c0930001000e2268a468003027c0128001013a007c12c92ad0e9e000c110908d00f61752001c01f0002096413692ad02be003483a8002801b027400f8123061a0fac49d4003803e01cc1a78f2109420132000c029004a000c0008019000600440008145003a00dc4874001801a084c00f80ab0cea19ac0398011003a02bc00a80030aae002c13782410046310c095800122c9008e0058101011621e4028879b0399003600f80ab0cea19ac00880150006155c12f805b001a007c039800b0072310c013805280330a3474a4011803e000c00e80731cee0304008825f121e01040558675258206c410d91b5014e0a5c02b80af055a0164682819b0046023c91b82fb00ce00ac04d804900c634440f0827e802346d41fb801f1cee007406080150006155c00580192126004401f40599f423e542ad8f5e807f007c0558675043646d473b81ef224e01fc14b805700e606d4102866b04e2014c751806300b209fc0a88cb300460bec0338099057210d401f802b018a0122008c019003e02ac335867300e6004413883cd2432014a00ec01d017a003400f8015001602ac33a81fd236100768da801d1db9003600f8073015e0054001800b0202022c02885811dca005400f8073015e002c0458003020201442c081ef113e3d44005800d02ce0454411405183de002c4a480a0800700b404180810152002c001815900e202a400a800b12de01440b38be10b6a0b72028c4f900160ddc0ee85350f1205cc59f8daf1461000e00a802d01060204054800b0006018c04381dd00a228bc1bf808782ce0b742d590608007002c36f801f0102000c339802d0152002c5a98a4b152e07742e78a2f0b523d4c0f7821b1f3e094c8624085889a454a041c0db02e1020600580690186005400f8073015e021c00584ed0436020c8bc800b010202148a785b10faa3d4c0b982450196045444b40cb9b5e059a061c00b01862ddc27c90ee810300cc4548091010231f2042c085116d030e005801f246e000c7cc80231f2619cc33a841b084a0822043c00b03da2a2463d8bcf192222cc18a80151835007600e83f6803f00a4012801e804f0894137401f804e007c33a80e901b1007e013812d003a04bc043801f00be0fda013c027018608bc07040c3804e030c339801f0c260e72061c3a3004d02b6005837f0d4a2632013c0250052009a050c0f91d89009e04f80150186009c0058063014202b40b8816701961d9c89c8156819741045e38bc50a7e005a056c00b013e041406180a100ca036a050c09f002a030c013800b014202b4082809f004e030c00a80ad1106002c33f837f142e28340a58088815b05c45638ac3157e052c0b340a1802a030c04f800b014205c455f816714120b741c285a7015a2682050c0c3013e002c1bf9041141e07740508b548187030c0058093019603361bb8a3481970dfc061c0c3005205c2061c0c30126009444740c38186024c56540c3804e024c0058bdf14962f5c29f8017002a059a013c00b0126032c52280cb0016010c01480cd0126030c0f481dd013e009404981111dee02fc785837f0016009a065c043002a00a406680cb019e036e005813e819f07745aa891d00160c5405040cb8086033c00a8029019a0274049800b02ce032c0b88ac722720222065c01502ce00a40b882dd041a002c01185dd019623fc75180b28087002c02140cf8126002c04f809d019a00a401280150096008a02ac171110a21ec1ec80ce8097012c226805501af)) (q (ReplayFast.packedGroup 4 0x44059800d131a003c00680650145003e001899c801b0dfc0068011020d003600a837f02ce00a40b881110c82116c91487710921000e0148043000600341bf8015060e05c40b38daf08b6003a006c01106fe041a001c0150006010c03b8029013e004400586672082003450d8a09141e28340ee8bbf02e61e241c092ab1306282c02381d0801b00540058003008600a4006817102ce2efc22d8765021202e2006c00b0052027c178801520820774088813d0dee05cc0364003802a005c0068043013e002c04880c900060094014801911d6034c47383770069006600a80770016199c01e801902e2059c0ab845b061602e43b280e1008e32bc51b90b51481006600a8011001601dc02e83771446289406384ed0e1a02c405b8192802f0034005801103962822006c01500d6010a001c00b004a1b7c00180770052027c0058667001a04140ee801700de0dfc0b68047150d005e00a81dd0022002c0b78d850f1205cc1c08017043202d44d140178022002c333807706fe35644c1804711c5003600a809f0022002c0b8816708be00348208abf21e20c1c007c0b90ec90036008800b02d600542778167200236cc4f6877111ce013c003c98706f6055a001c015004a0044014809f0016000c038800702e2059c5238ac71f962f2a003c09f0016) (q (ReplayFast.packedGroup 3 0x2c00a800300d60002001c00700060012003c029000e0004001809f2082002417880650199002600a8167149600240b840078006027c00880068013495c09a8b54800f410450e8a0903ba2d540148a0e8003027c001800d0002002c002c01101750006001800100220ec2000c015001200340058017208200440038133000600040148089000a003c0ee8d9d008e035c7ab400f801e292a002c015212600148da83f6801334bc006800b002e41040088007000600040238029011203542268008802f00548208133020207bc76381dd03aa239a007c01502ce027c820802902e20b742d58a2e800f002c014800d000e) (ReplayFast.packedGroup 0 0x9802500c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33533 : (runProg 6 (evenMask 217) (s33533,get4 s33533 0) p33533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u108 (R u100 (R u99 Z1846 99) 100) 108)
  have u104 := (R u108 (R u100 (R u99 Z1849 99) 100) 108)
  have u116 := (R u108 (R u100 (R u99 Z1852 99) 100) 108)
  have u68 := (R u108 (R u100 (R u99 Z1853 99) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s33533 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4445 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5743 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2946 57),Z6492,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4830 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z5398,Z1049,Z1049⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5842,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3231,(R (R Z6804 u68 68) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z489,Z4955,Z489,Z489⟩,⟨(R u84 Z1227 84),(R Z5504 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2415,Z6058,Z2415,Z2415⟩,⟨Z3446,(R Z7213 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z657,Z5055,Z657,Z657⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5585 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2667,Z6284,Z2667,Z2667⟩,⟨Z3754,(R Z7655 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4740,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z892 84),(R Z5329 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1937,(R Z5779 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z6548 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4869,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,(R Z5420 u93 93),Z1103,Z1103⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5864 u117 117),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R u126 Z3304 126),(R Z6909 u98 98),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z529,(R Z4976 u93 93),Z529,Z529⟩,⟨(R u30 Z1305 30),(R Z5532 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2446,Z6116,Z2446,Z2446⟩,⟨Z3505,(R Z7312 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R Z5209 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,(R (R Z5613 u96 96) u117 117),Z1572,Z1572⟩,⟨(R u126 Z2816 126),Z6326,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3803,(R (R Z7768 u28 28) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5346 u96 96),Z917,Z917⟩,⟨(R u71 Z2018 71),Z5799,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z6600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4898 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z5437 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5970 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,(R Z7051 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5007,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1369,(R Z5549 u93 93),Z1369,Z1369⟩,⟨(R u57 Z2512 57),Z6174,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,(R Z7424 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R Z5236 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5630 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2851,Z6380,Z2851,Z2851⟩,Z3860⟩⟩,⟨⟨⟨Z287,Z4810,Z287,Z287⟩,⟨(R u84 Z998 84),Z5376,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2097 57),Z5822,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3107 108),(R Z6725 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z467,Z4935,Z467,Z467⟩,⟨Z1191,Z5475,Z1191,Z1191⟩,⟨(R u126 Z2388 126),(R (R Z6010 u68 68) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R (R Z7132 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z620,Z5035,Z620,Z620⟩,⟨(R u84 Z1428 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6222,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,(R Z7534 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z780,Z5277,Z780,Z780⟩,⟨(R Z1734 u36 36),(R (R Z5647 u96 96) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2888,(R Z6432 u104 104),Z2888,Z2888⟩,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4453 u96 96) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z5314 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5747 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6500,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4834 u96 96) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5403,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,⟨Z3254,(R (R Z6837 u68 68) u116 116),Z3254,Z3254⟩⟩,⟨⟨Z493,Z4961,Z493,Z493⟩,⟨(R u57 Z1242 57),Z5508,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2425,(R Z6082 u104 104),Z2425,Z2425⟩,⟨Z3470,(R Z7246 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z680,Z5197,Z680,Z680⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5601 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6294,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3759,(R Z7703 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R Z5333 u93 93),Z899,Z899⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5783 u117 117),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4883,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1123 u94 94),(R Z5424 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5869 u117 117),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3319,(R Z6936 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z540 u67 67),(R Z4981 u96 96),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1328,(R Z5537 u93 93),Z1328,Z1328⟩,⟨Z2451,Z6128,Z2451,Z2451⟩,⟨Z3524,(R (R Z7354 u28 28) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5222 u93 93) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R Z5617 u96 96),Z1579,Z1579⟩,⟨Z2826,Z6340,Z2826,Z2826⟩,⟨Z3823,(R Z7785 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4788,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z5350 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2023 71),Z5805,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),(R Z6666 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨(R u71 Z1158 71),(R Z5441 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R Z5978 u68 68),Z2334,Z2334⟩,⟨Z3355,(R Z7077 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z578,Z5016,Z578,Z578⟩,⟨Z1375,(R Z5553 u93 93),Z1375,Z1375⟩,⟨(R u57 Z2524 57),Z6182,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,(R Z7444 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z759,(R Z5240 u96 96),Z759,Z759⟩,⟨(R u1 Z1669 1),(R (R Z5634 u96 96) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2859,(R Z6394 u116 116),Z2859,Z2859⟩,Z3864⟩⟩,⟨⟨⟨Z292,(R Z4816 u93 93),Z292,Z292⟩,⟨(R (R u84 Z1018 84) u116 116),Z5381,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2117 121),(R Z5828 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6746 u68 68) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z476,Z4941,Z476,Z476⟩,⟨Z1202,Z5480,Z1202,Z1202⟩,⟨(R u126 Z2394 126),(R (R Z6022 u68 68) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,(R Z7140 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z629,Z5039,Z629,Z629⟩,⟨(R u84 Z1440 84),(R (R Z5573 u93 93) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2610 u98 98) u116 116),Z6230,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,⟨Z3710,(R Z7578 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z797,(R Z5281 u117 117),Z797,Z797⟩,⟨(R u100 (R u99 Z1793 99) 100),(R Z5651 u96 96),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6446,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4263 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4645,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5319,Z859,Z859⟩,⟨(R (R Z1920 u69 69) u117 117),Z5755,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6516 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4849,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5408 u117 117),Z1077,Z1077⟩,⟨(R (R Z2213 u35 35) u44 44),Z5856,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3260,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z503,(R (R Z4966 u93 93) u96 96),Z503,Z503⟩,⟨(R u121 Z1265 121),(R (R Z5513 u93 93) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2433,(R Z6096 u116 116),Z2433,Z2433⟩,⟨Z3488,(R (R Z7252 u28 28) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z699 u94 94),Z5201,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1557,(R Z5605 u96 96),Z1557,Z1557⟩,⟨Z2735,Z6302,Z2735,Z2735⟩,⟨Z3775,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4768,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R Z5337 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z6572 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4887,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),(R Z5428 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5954 u68 68),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z545 u67 67),(R Z4985 u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1339 u94 94),(R Z5541 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2463,Z6148,Z2463,Z2463⟩,⟨Z3548,(R (R Z7360 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z733 71),(R Z5227 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5621 u96 96) u117 117),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2830,Z6350,Z2830,Z2830⟩,⟨Z3830,(R Z7796 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4794,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),Z5366,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2050,(R Z5812 u117 117),Z2050,Z2050⟩,⟨(R u121 Z3059 121),(R (R Z6682 u104 104) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,Z4926,Z452,Z452⟩,⟨(R u71 Z1167 71),Z5462,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2345,(R Z5988 u68 68),Z2345,Z2345⟩,⟨Z3373,(R Z7102 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z585 108),Z5022,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1389,(R Z5558 u93 93),Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z6190,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R (R Z7451 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z769,(R Z5244 u96 96),Z769,Z769⟩,⟨(R u65 Z1703 65),(R (R Z5639 u96 96) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2873 u117 117),Z6406,(R Z2873 u117 117),(R Z2873 u117 117)⟩,Z3880⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4821 u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5385,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u121 Z2126 121),(R Z5833 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R (R Z6762 u68 68) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z480,Z4946,Z480,Z480⟩,⟨(R Z1207 u20 20),Z5493,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2403,Z6034,Z2403,Z2403⟩,⟨Z3427,(R (R Z7165 u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z647 u69 69),Z5044,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u30 Z1455 30),(R (R Z5577 u93 93) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2620,Z6244,Z2620,Z2620⟩,⟨Z3718,(R (R Z7592 u28 28) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R Z809 u96 96),Z5298,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z5719,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R Z2926 u116 116),(R Z6456 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5323 u117 117),Z884,Z884⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R Z6528 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4863,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,Z5415,Z1082,Z1082⟩,⟨(R u108 Z2219 108),Z5860,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3292 126),(R (R Z6851 u68 68) u104 104),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z518,(R Z4971 u93 93),Z518,Z518⟩,⟨(R u121 Z1277 121),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2439,Z6108,Z2439,Z2439⟩,⟨Z3498,(R Z7263 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z704 u94 94),Z5205,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1565,(R Z5609 u96 96),Z1565,Z1565⟩,⟨(R u126 Z2809 126),(R Z6310 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3782,(R Z7756 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5342 u96 96),Z908,Z908⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6592,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4892,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R Z5433 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5962 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3333,(R (R Z6999 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4989 u96 96),Z551,Z551⟩,⟨Z1358,(R Z5545 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2487 108),(R Z6162 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3569,Z7408,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5231 u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1608 30),(R Z5625 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2838,Z6360,Z2838,Z2838⟩,Z3840⟩⟩,⟨⟨⟨Z267,(R Z4799 u93 93),Z267,Z267⟩,⟨(R u84 Z952 84),Z5371,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6706,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z458,Z4931,Z458,Z458⟩,⟨(R u71 Z1174 71),(R Z5469 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2380 126),(R Z5996 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7126 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨Z1393,(R Z5564 u93 93),Z1393,Z1393⟩,⟨Z2563,Z6200,Z2563,Z2563⟩,⟨Z3666,(R Z7459 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z775,Z5271,Z775,Z775⟩,⟨Z1729,(R (R Z5643 u96 96) u117 117),Z1729,Z1729⟩,⟨(R Z2877 u117 117),Z6416,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4825 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,Z5390,Z1038,Z1038⟩,⟨Z2145,Z5837,Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R Z6787 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R u84 Z1215 84),Z5497,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2407,Z6044,Z2407,Z2407⟩,⟨Z3437,(R Z7197 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z652,(R Z5051 u117 117),Z652,Z652⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5581 u93 93) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u99 Z2651 99),Z6260,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3735,Z7604,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6476 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4447 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5311,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5744,Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R Z6494 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4831 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1050,Z5400,Z1050,Z1050⟩,⟨(R u108 Z2166 108),Z5846,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6808 u28 28) u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z490,Z4956,Z490,Z490⟩,⟨(R Z1232 u96 96),(R Z5505 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2417,Z6060,Z2417,Z2417⟩,⟨Z3447,(R Z7217 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z663,Z5193,Z663,Z663⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5586 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2668,(R Z6286 u116 116),Z2668,Z2668⟩,⟨Z3756,Z7657,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,Z4742,Z35,Z35⟩,⟨(R u84 Z894 84),(R Z5330 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5780,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4874,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R Z5421 u93 93),Z1105,Z1105⟩,⟨(R u99 Z2233 99),(R Z5865 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z3315 u96 96),(R Z6912 u104 104),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z531,(R Z4977 u93 93),Z531,Z531⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5533 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2448,Z6120,Z2448,Z2448⟩,⟨Z3517,(R Z7322 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),Z5212,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5614 u96 96),Z1574,Z1574⟩,⟨(R u126 Z2818 126),Z6328,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3805,(R (R Z7771 u98 98) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R Z5347 u96 96),Z932,Z932⟩,⟨(R u71 Z2019 71),Z5800,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3045 121),(R Z6628 u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4899 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5438 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5972 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z7063 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5009,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1370,(R Z5550 u93 93),Z1370,Z1370⟩,⟨(R u57 Z2515 57),Z6176,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,Z7425,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R Z5237 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5631 u96 96),Z1659,Z1659⟩,⟨Z2856,(R Z6382 u104 104),Z2856,Z2856⟩,Z3861⟩⟩,⟨⟨⟨Z288,Z4812,Z288,Z288⟩,⟨(R u84 Z1001 84),Z5377,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2099 57),Z5825,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3116 108),(R Z6737 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z469,Z4937,Z469,Z469⟩,⟨Z1196,Z5476,Z1196,Z1196⟩,⟨(R u126 Z2390 126),(R (R Z6012 u68 68) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z7134 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5569 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6224,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3696,(R Z7537 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z782,Z5278,Z782,Z782⟩,⟨(R Z1735 u36 36),(R (R Z5648 u96 96) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2897,Z6440,Z2897,Z2897⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4455 u96 96) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z5749 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z6502 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4835 u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5405,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2202,(R Z5853 u117 117),Z2202,Z2202⟩,⟨Z3257,(R (R Z6839 u28 28) u68 68),Z3257,Z3257⟩⟩,⟨⟨Z497,(R Z4962 u117 117),Z497,Z497⟩,⟨(R u57 Z1248 57),(R (R Z5510 u93 93) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2427,(R Z6084 u104 104),Z2427,Z2427⟩,⟨Z3471,(R Z7248 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z683,Z5198,Z683,Z683⟩,⟨Z1553,(R Z5602 u96 96),Z1553,Z1553⟩,⟨(R (R Z2691 u20 20) u36 36),Z6296,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3760,(R (R Z7739 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4747 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R Z5334 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1974 u104 104),(R Z5784 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4884,Z387,Z387⟩,⟨(R Z1124 u94 94),(R Z5425 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5870 u117 117),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3320,Z6940,Z3320,Z3320⟩⟩,⟨⟨(R Z541 u67 67),(R Z4982 u96 96),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1336 u94 94),(R (R Z5538 u93 93) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2452,(R Z6130 u28 28),Z2452,Z2452⟩,⟨Z3545,(R Z7356 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z5224 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,(R Z5618 u96 96),Z1597,Z1597⟩,⟨Z2827,(R Z6342 u116 116),Z2827,Z2827⟩,⟨Z3824,(R Z7788 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4789,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z5351 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2038,Z5806,Z2038,Z2038⟩,⟨(R u121 Z3056 121),(R Z6668 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z441,Z4922,Z441,Z441⟩,⟨(R u71 Z1161 71),(R Z5442 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z5980 u68 68),Z2336,Z2336⟩,⟨Z3357,(R Z7080 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z579 108),(R Z5017 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1379,(R (R Z5555 u93 93) u117 117),Z1379,Z1379⟩,⟨(R u121 Z2535 121),Z6184,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R (R Z7445 u28 28) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z764,(R Z5241 u96 96),Z764,Z764⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5635 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2860,Z6398,Z2860,Z2860⟩,Z3866⟩⟩,⟨⟨⟨Z293,(R Z4818 u93 93),Z293,Z293⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5382,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u121 Z2119 121),Z5829,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R Z6753 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z477,Z4942,Z477,Z477⟩,⟨(R Z1203 u20 20),Z5481,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2396,(R (R Z6024 u68 68) u116 116),Z2396,Z2396⟩,⟨Z3422,(R (R Z7147 u98 98) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨(R Z1443 u96 96),(R Z5574 u93 93),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2611 u98 98),Z6232,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3712,(R Z7588 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z799,Z5283,Z799,Z799⟩,⟨(R u100 (R u99 Z1794 99) 100),(R Z5652 u96 96),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨Z2908,Z6448,Z2908,Z2908⟩,Z4269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4709 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5320,Z864,Z864⟩,⟨(R (R Z1921 u69 69) u117 117),Z5756,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),Z6522,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4855 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1078 30),Z5409,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z5857 u117 117),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3261,(R (R Z6845 u28 28) u68 68),Z3261,Z3261⟩⟩,⟨⟨Z509,(R Z4968 u93 93),Z509,Z509⟩,⟨(R u121 Z1270 121),(R (R Z5514 u93 93) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2435,Z6100,Z2435,Z2435⟩,⟨Z3489,(R Z7254 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u94 94),Z5202,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1558,(R Z5606 u96 96),Z1558,Z1558⟩,⟨(R (R Z2740 u54 54) u61 61),Z6304,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3776,(R (R Z7745 u28 28) u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4770 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R Z5338 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),Z5790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z6580,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4889,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1129,(R Z5429 u93 93),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5956 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3324,(R (R Z6993 u28 28) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z546,(R Z4986 u96 96),Z546,Z546⟩,⟨(R Z1340 u94 94),(R Z5542 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6150 u104 104),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z7365 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R Z5228 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5622 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2833,Z6352,Z2833,Z2833⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4795 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),Z5367,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2052 u36 36),Z5814,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3060 121),(R Z6686 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨(R u71 Z1169 71),Z5463,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2346,(R (R Z5990 u28 28) u68 68),Z2346,Z2346⟩,⟨Z3375,(R Z7113 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z588 108),Z5023,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1390,(R Z5559 u93 93),Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z6192,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7452 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z770,(R Z5245 u96 96),Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5640 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2874 u117 117),Z6408,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3881⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4822 u93 93) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1023,Z5387,Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z5834 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R (R Z6769 u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z482,Z4947,Z482,Z482⟩,⟨(R Z1208 u20 20),Z5494,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2404,Z6036,Z2404,Z2404⟩,⟨Z3428,(R Z7166 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z5047 u117 117),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1461,(R Z5578 u93 93),Z1461,Z1461⟩,⟨(R Z2634 u35 35),Z6248,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3719,(R Z7594 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z810 u96 96),Z5301,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u99 Z1803 99),Z5720,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6460,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R (R Z4369 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4736,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5324,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1925,Z5774,Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z6530,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4864 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1084 30),Z5416,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z5861,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R u126 Z3293 126),(R (R Z6854 u68 68) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z519,(R Z4972 u93 93),Z519,Z519⟩,⟨(R Z1282 u93 93),(R (R Z5518 u93 93) u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2440,Z6110,Z2440,Z2440⟩,⟨Z3500,(R Z7266 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z705,Z5206,Z705,Z705⟩,⟨Z1566,(R Z5610 u96 96),Z1566,Z1566⟩,⟨(R u126 Z2812 126),(R Z6312 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3784,(R (R Z7757 u28 28) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z5343 u96 96),Z909,Z909⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z6594 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4894 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z5434 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2291 108),(R Z5964 u68 68),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3335,Z7042,Z3335,Z3335⟩⟩,⟨⟨Z557,(R Z4990 u96 96),Z557,Z557⟩,⟨(R Z1363 u28 28),(R Z5546 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2493 108),(R Z6164 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3572,(R Z7409 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z5232 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 Z1609 30),(R Z5626 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2839,(R Z6362 u28 28),Z2839,Z2839⟩,Z3854⟩⟩,⟨⟨⟨Z268,(R Z4800 u96 96),Z268,Z268⟩,⟨Z961,Z5372,Z961,Z961⟩,⟨(R u57 Z2086 57),Z5818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6708,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨(R u71 Z1175 71),Z5470,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2382 126),(R (R Z5998 u68 68) u98 98),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z606,Z5028,Z606,Z606⟩,⟨(R u84 Z1422 84),(R Z5565 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2576,Z6212,Z2576,Z2576⟩,⟨Z3672,(R Z7491 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z776,(R Z5273 u117 117),Z776,Z776⟩,⟨Z1730,(R Z5644 u96 96),Z1730,Z1730⟩,⟨Z2878,(R Z6420 u98 98),Z2878,Z2878⟩,Z3885⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4827 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,Z5395,Z1044,Z1044⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5838,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R (R Z6788 u68 68) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z486,Z4951,Z486,Z486⟩,⟨(R u84 Z1220 84),Z5498,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2408,Z6048,Z2408,Z2408⟩,⟨Z3441,(R Z7200 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z5052 u117 117),Z653,Z653⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5582 u93 93) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u99 Z2656 99),(R Z6264 u98 98),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3737,(R Z7641 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z5738,Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4435 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4449 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5312,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6496 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4832 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5401,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u108 Z2175 108),Z5850,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6819 u28 28) u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4957,Z491,Z491⟩,⟨Z1235,Z5506,Z1235,Z1235⟩,⟨Z2418,Z6068,Z2418,Z2418⟩,⟨Z3449,(R Z7228 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u30 Z664 30),(R Z5194 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5598 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2671,(R Z6288 u116 116),Z2671,Z2671⟩,⟨Z3757,(R Z7658 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4744,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R Z5331 u93 93),Z895,Z895⟩,⟨(R (R Z1971 u98 98) u104 104),Z5781,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u121 Z2964 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4881,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R Z5422 u93 93),Z1108,Z1108⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5866,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3317,(R Z6922 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z535,(R Z4978 u93 93),Z535,Z535⟩,⟨Z1317,(R Z5535 u93 93),Z1317,Z1317⟩,⟨Z2449,Z6124,Z2449,Z2449⟩,⟨Z3519,(R Z7335 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z5218 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1577,(R Z5615 u96 96),Z1577,Z1577⟩,⟨(R Z2821 u117 117),(R Z6330 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3806,(R Z7773 u98 98),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4785 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R (R Z5348 u96 96) u117 117),Z935,Z935⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5802,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3046 121),(R Z6656 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4901,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R (R Z5439 u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5974 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,(R Z7072 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z573,Z5010,Z573,Z573⟩,⟨Z1372,(R Z5551 u93 93),Z1372,Z1372⟩,⟨(R u57 Z2516 57),Z6178,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7435,Z3610,Z3610⟩⟩,⟨⟨Z754,(R Z5238 u96 96),Z754,Z754⟩,⟨(R u1 Z1666 1),(R Z5632 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2857,(R Z6384 u104 104),Z2857,Z2857⟩,Z3862⟩⟩,⟨⟨⟨Z290,(R (R Z4813 u93 93) u96 96),Z290,Z290⟩,⟨(R u84 Z1007 84),(R Z5378 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2112 121),Z5826,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3119 u116 116),(R (R Z6738 u28 28) u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z472,(R Z4938 u93 93),Z472,Z472⟩,⟨Z1197,Z5478,Z1197,Z1197⟩,⟨(R u126 Z2391 126),(R Z6018 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R (R Z7135 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z623,Z5037,Z623,Z623⟩,⟨(R u84 Z1434 84),(R Z5570 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z6226 u116 116),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,⟨Z3707,Z7538,Z3707,Z3707⟩⟩,⟨⟨Z783,Z5279,Z783,Z783⟩,⟨(R Z1738 u36 36),(R (R Z5649 u96 96) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6442 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4467 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5317,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z5750,Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z6512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4836 u96 96),Z334,Z334⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5406,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5854,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3258,(R (R (R Z6840 u28 28) u68 68) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z499,Z4963,Z499,Z499⟩,⟨(R u57 Z1250 57),(R (R Z5511 u93 93) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2430,Z6092,Z2430,Z2430⟩,⟨Z3472,(R (R Z7249 u28 28) u98 98),Z3472,Z3472⟩⟩,⟨⟨Z689,Z5199,Z689,Z689⟩,⟨Z1554,(R Z5603 u96 96),Z1554,Z1554⟩,⟨Z2731,Z6298,Z2731,Z2731⟩,⟨Z3762,(R Z7740 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4748,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z5335 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1975 u98 98),(R Z5785 u117 117),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4885 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z5426 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5871 u117 117),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z543 u67 67),(R Z4983 u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1337 u94 94),(R Z5539 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2453,(R Z6132 u28 28),Z2453,Z2453⟩,⟨Z3546,(R (R Z7357 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z5225 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,(R Z5619 u96 96),Z1598,Z1598⟩,⟨Z2828,(R Z6344 u116 116),Z2828,Z2828⟩,⟨Z3827,(R (R Z7789 u104 104) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4792,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),Z5363,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2044,Z5808,Z2044,Z2044⟩,⟨(R u121 Z3057 121),Z6672,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z443,(R Z4923 u93 93),Z443,Z443⟩,⟨(R u71 Z1163 71),Z5454,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2342,(R Z5984 u68 68),Z2342,Z2342⟩,⟨Z3359,(R Z7090 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z582 108),Z5018,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1384,(R Z5556 u93 93),Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z6186,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7447 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z765,(R Z5242 u96 96),Z765,Z765⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5636 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2868,Z6400,Z2868,Z2868⟩,Z3868⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4819 u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5383,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u121 Z2121 121),Z5831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z478,Z4943,Z478,Z478⟩,⟨(R Z1205 u20 20),Z5482,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,(R Z6026 u68 68),Z2401,Z2401⟩,⟨Z3424,(R Z7158 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z638,Z5042,Z638,Z638⟩,⟨(R u30 Z1449 30),(R Z5575 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2612 u98 98) u116 116),Z6236,(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,⟨Z3713,(R (R Z7589 u28 28) u98 98),Z3713,Z3713⟩⟩,⟨⟨(R Z805 u96 96),Z5290,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z5708,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2913,Z6452,Z2913,Z2913⟩,(R Z4317 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4719 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z5321,Z873,Z873⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5757 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4857,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,Z5410,Z1079,Z1079⟩,⟨(R u108 Z2216 108),(R Z5858 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3263,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3263,Z3263⟩⟩,⟨⟨Z514,(R Z4969 u93 93),Z514,Z514⟩,⟨(R u121 Z1271 121),(R (R Z5515 u93 93) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2437,Z6102,Z2437,Z2437⟩,⟨Z3491,(R (R Z7255 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z702 u94 94),Z5203,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1560,(R Z5607 u96 96),Z1560,Z1560⟩,⟨(R (R Z2741 u54 54) u61 61),Z6306,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3778,(R (R Z7747 u28 28) u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4771 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z5339 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1986 7),Z5791,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z6582 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4890 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5430 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5958 u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3325,(R Z6995 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z547,(R (R Z4987 u96 96) u117 117),Z547,Z547⟩,⟨Z1341,(R Z5543 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6152 u104 104),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3564,(R (R Z7372 u98 98) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R Z5229 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5623 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2836,Z6356,Z2836,Z2836⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4796,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z5368,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2053 u36 36),Z5815,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3069,(R Z6688 u104 104),Z3069,Z3069⟩⟩,⟨⟨Z454,Z4928,Z454,Z454⟩,⟨(R u71 Z1171 71),Z5467,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2347,(R (R Z5992 u28 28) u68 68),Z2347,Z2347⟩,⟨Z3376,(R Z7118 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u108 Z591 108),Z5024,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1391,(R (R Z5562 u93 93) u117 117),Z1391,Z1391⟩,⟨(R Z2556 u117 117),(R Z6194 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,(R Z7453 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z771,(R Z5246 u96 96),Z771,Z771⟩,⟨Z1718,(R Z5641 u96 96),Z1718,Z1718⟩,⟨(R Z2875 u117 117),(R Z6410 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,Z3882⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4823 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1032,Z5388,Z1032,Z1032⟩,⟨Z2131,Z5835,Z2131,Z2131⟩,⟨(R u126 Z3202 126),(R (R Z6771 u68 68) u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z483,(R Z4948 u117 117),Z483,Z483⟩,⟨(R u84 Z1209 84),(R Z5495 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2405,Z6040,Z2405,Z2405⟩,⟨Z3430,(R Z7178 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5048,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1464,(R Z5579 u93 93),Z1464,Z1464⟩,⟨Z2635,Z6252,Z2635,Z2635⟩,⟨Z3722,(R (R Z7595 u28 28) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z811,Z5302,Z811,Z811⟩,⟨(R u99 Z1805 99),(R Z5721 u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2928 u104 104),(R Z6464 u98 98),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4371 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4737 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z886 u20 20),Z5326,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1928,Z5776,Z1928,Z1928⟩,⟨(R u121 Z2960 121),Z6532,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4865,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1087 30),Z5417,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u108 Z2222 108),Z5862,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3301 126),(R Z6855 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z522,(R Z4973 u93 93),Z522,Z522⟩,⟨Z1288,(R (R Z5519 u93 93) u96 96),Z1288,Z1288⟩,⟨Z2443,Z6112,Z2443,Z2443⟩,⟨Z3501,(R (R Z7267 u98 98) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),Z5207,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1569,(R Z5611 u96 96),Z1569,Z1569⟩,⟨(R u126 Z2813 126),Z6316,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3789,(R (R Z7760 u28 28) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4779,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z910,(R Z5344 u96 96),Z910,Z910⟩,⟨(R u7 Z1997 7),Z5797,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6596 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4895,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5435 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z5966 u68 68),Z2295,Z2295⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5003,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),(R (R Z5547 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2504 u104 104),Z6168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3575,(R Z7413 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z5233 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R (R Z5628 u96 96) u117 117),Z1614,Z1614⟩,⟨Z2848,Z6366,Z2848,Z2848⟩,Z3858⟩⟩,⟨⟨⟨Z269,Z4802,Z269,Z269⟩,⟨(R Z969 u67 67),Z5373,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2089 57),Z5820,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6710 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R Z4933 u117 117),Z461,Z461⟩,⟨Z1177,Z5472,Z1177,Z1177⟩,⟨(R u126 Z2384 126),(R Z6006 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R (R Z7129 u28 28) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z609,Z5031,Z609,Z609⟩,⟨Z1423,(R Z5566 u93 93),Z1423,Z1423⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6214 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3689,(R Z7520 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z777,Z5274,Z777,Z777⟩,⟨Z1731,(R Z5645 u96 96),Z1731,Z1731⟩,⟨Z2884,Z6428,Z2884,Z2884⟩,Z4005⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4828 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5396,Z1046,Z1046⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5840,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z6791 u68 68) u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z487,(R Z4952 u93 93),Z487,Z487⟩,⟨(R u84 Z1221 84),(R Z5499 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2412,Z6052,Z2412,Z2412⟩,⟨Z3443,(R Z7205 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z654,(R Z5053 u117 117),Z654,Z654⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5583 u93 93) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u99 Z2658 99),Z6272,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3738,(R Z7643 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z828 1),Z5306,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z5740,Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R Z6486 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4437 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4451 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5313 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5746,Z1895,Z1895⟩,⟨(R u121 Z2949 121),Z6498,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4833 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5402,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2187 u98 98),Z5851,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z492,Z4960,Z492,Z492⟩,⟨(R u57 Z1239 57),Z5507,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,Z6080,Z2423,Z2423⟩,⟨Z3469,(R Z7238 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z679,(R Z5195 u96 96),Z679,Z679⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5599 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2677,Z6292,Z2677,Z2677⟩,⟨Z3758,Z7659,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4745,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5332 u93 93),Z897,Z897⟩,⟨(R (R Z1972 u98 98) u104 104),Z5782,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4882,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5423 u93 93),Z1114,Z1114⟩,⟨(R u108 Z2272 108),Z5868,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3318,(R Z6924 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z538,(R Z4980 u96 96),Z538,Z538⟩,⟨Z1322,(R Z5536 u93 93),Z1322,Z1322⟩,⟨Z2450,Z6126,Z2450,Z2450⟩,⟨Z3521,(R Z7351 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),Z5221,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R Z5616 u96 96),Z1578,Z1578⟩,⟨Z2825,(R Z6332 u104 104),Z2825,Z2825⟩,⟨Z3821,(R Z7775 u98 98),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4786 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),(R Z5349 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5804,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3048 121),Z6664,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4903,Z436,Z436⟩,⟨(R u7 Z1149 7),(R Z5440 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2332,(R Z5976 u68 68),Z2332,Z2332⟩,⟨Z3353,Z7073,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z576 108),Z5015,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1373,(R Z5552 u93 93),Z1373,Z1373⟩,⟨(R u57 Z2518 57),Z6180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R Z7442 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z758,(R Z5239 u96 96),Z758,Z758⟩,⟨(R u1 Z1668 1),(R Z5633 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2858,Z6392,Z2858,Z2858⟩,Z3863⟩⟩,⟨⟨⟨Z291,(R Z4815 u93 93),Z291,Z291⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5379,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u121 Z2115 121),Z5827,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6743 u68 68) u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z473,(R Z4939 u96 96),Z473,Z473⟩,⟨Z1198,Z5479,Z1198,Z1198⟩,⟨(R u126 Z2393 126),(R Z6020 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,(R Z7137 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z625,(R Z5038 u117 117),Z625,Z625⟩,⟨(R u84 Z1435 84),(R Z5572 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2608 u116 116),(R Z6228 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3708,(R Z7568 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z788,Z5280,Z788,Z788⟩,⟨(R u100 (R u99 Z1792 99) 100),(R Z5650 u96 96),(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6444 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4261 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4633 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5318,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u69 69),Z5751,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2953 121),(R Z6514 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4837 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5407,Z1076,Z1076⟩,⟨(R Z2212 u44 44),Z5855,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3259,(R (R Z6842 u28 28) u68 68),Z3259,Z3259⟩⟩,⟨⟨Z500,Z4965,Z500,Z500⟩,⟨(R u57 Z1251 57),(R (R Z5512 u93 93) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2431,(R Z6094 u116 116),Z2431,Z2431⟩,⟨Z3475,(R Z7251 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z696,Z5200,Z696,Z696⟩,⟨Z1556,(R (R Z5604 u96 96) u117 117),Z1556,Z1556⟩,⟨Z2732,Z6300,Z2732,Z2732⟩,⟨Z3763,(R (R Z7742 u28 28) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R (R Z5336 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5786,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u57 Z3019 57),(R Z6568 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4886,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R (R Z5427 u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5872,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3322,(R Z6990 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z544 u67 67),(R Z4984 u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1338,(R Z5540 u93 93),Z1338,Z1338⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3547,(R Z7359 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z5226 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5620 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2829,Z6348,Z2829,Z2829⟩,⟨Z3829,(R Z7794 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4793,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z5364,Z943,Z943⟩,⟨Z2045,Z5810,Z2045,Z2045⟩,⟨(R u121 Z3058 121),(R Z6680 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z447,(R Z4924 u96 96),Z447,Z447⟩,⟨(R u71 Z1165 71),(R Z5460 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2344,(R Z5986 u68 68),Z2344,Z2344⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z584,Z5020,Z584,Z584⟩,⟨Z1388,(R Z5557 u93 93),Z1388,Z1388⟩,⟨(R u121 Z2542 121),Z6188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R (R Z7448 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z768,(R (R Z5243 u96 96) u117 117),Z768,Z768⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5638 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2872 u117 117),Z6404,(R Z2872 u117 117),(R Z2872 u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4820 u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5384,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u121 Z2125 121),(R Z5832 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),(R (R Z6759 u68 68) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z479,Z4945,Z479,Z479⟩,⟨Z1206,Z5487,Z1206,Z1206⟩,⟨Z2402,(R Z6028 u68 68),Z2402,Z2402⟩,⟨Z3425,(R Z7164 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5043 u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u30 Z1450 30),(R Z5576 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3716,(R Z7591 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z807 u96 96),Z5291,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 (R u99 Z1797 99) 100),Z5712,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6454 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4734,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z5322,Z882,Z882⟩,⟨(R (R Z1923 u69 69) u117 117),Z5758,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6526 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4862,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1081 30),Z5411,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5859 u117 117),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R u126 Z3291 126),(R (R Z6848 u68 68) u98 98),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z515,(R Z4970 u93 93),Z515,Z515⟩,⟨(R u121 Z1276 121),(R (R Z5516 u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2438,Z6104,Z2438,Z2438⟩,⟨Z3495,(R Z7260 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z703 u94 94),(R Z5204 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1564,(R Z5608 u96 96),Z1564,Z1564⟩,⟨(R (R Z2744 u54 54) u61 61),Z6308,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3780,(R (R Z7754 u28 28) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5341 u96 96),Z907,Z907⟩,⟨(R u7 Z1987 7),Z5793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R Z6584 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4891,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z5432 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5960 u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3326,(R (R Z6996 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4988 u96 96),Z548,Z548⟩,⟨Z1353,(R Z5544 u93 93),Z1353,Z1353⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6160,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3568,(R Z7401 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z740 71),(R Z5230 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u93 93),(R Z5624 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2837,Z6358,Z2837,Z2837⟩,Z3835⟩⟩,⟨⟨⟨Z247,Z4798,Z247,Z247⟩,⟨(R u84 Z950 84),Z5370,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2055 u36 36),Z5816,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3071,(R Z6702 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z456,Z4929,Z456,Z456⟩,⟨(R u71 Z1172 71),Z5468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2377 126),(R Z5994 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z7123 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z593 u68 68),Z5026,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1392,(R Z5563 u93 93),Z1392,Z1392⟩,⟨Z2560,(R Z6196 u28 28),Z2560,Z2560⟩,⟨Z3665,(R Z7456 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z774,Z5268,Z774,Z774⟩,⟨Z1720,(R Z5642 u96 96),Z1720,Z1720⟩,⟨Z2876,(R Z6412 u28 28),Z2876,Z2876⟩,Z3883⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4824 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1034,Z5389,Z1034,Z1034⟩,⟨Z2136,Z5836,Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,Z4949,Z484,Z484⟩,⟨Z1212,Z5496,Z1212,Z1212⟩,⟨Z2406,Z6042,Z2406,Z2406⟩,⟨Z3433,(R Z7192 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5050,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5580 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2637 u35 35),(R Z6256 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z814 1),(R Z5303 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5722,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6472,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4738 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R (R Z5327 u93 93) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z6536 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4867,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R (R Z5418 u93 93) u96 96),Z1088,Z1088⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5863 u117 117),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u126 Z3302 126),(R Z6907 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z525,(R (R Z4975 u93 93) u117 117),Z525,Z525⟩,⟨(R u30 Z1293 30),(R (R Z5520 u93 93) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2444,Z6114,Z2444,Z2444⟩,⟨Z3503,(R Z7297 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z5208 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,(R Z5612 u96 96),Z1571,Z1571⟩,⟨(R u126 Z2815 126),(R Z6318 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3799,(R Z7767 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z5345 u96 96),Z915,Z915⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5798 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3033 57),Z6598,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4896,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5436 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z5968 u68 68),Z2310,Z2310⟩,⟨Z3339,(R Z7048 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5006,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R Z5548 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7418 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z748 71),(R Z5234 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u30 Z1620 30),(R Z5629 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2850,Z6368,Z2850,Z2850⟩,Z3859⟩⟩,⟨⟨⟨Z270,Z4806,Z270,Z270⟩,⟨(R u84 Z997 84),Z5375,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6721 u28 28) u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z465,Z4934,Z465,Z465⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨(R u126 Z2386 126),(R Z6008 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z7131 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z618,Z5034,Z618,Z618⟩,⟨Z1424,(R Z5567 u93 93),Z1424,Z1424⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6216 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3690,(R Z7530 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z779,Z5275,Z779,Z779⟩,⟨Z1732,(R Z5646 u96 96),Z1732,Z1732⟩,⟨Z2885,(R Z6430 u104 104),Z2885,Z2885⟩,Z4057⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4829 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1047,Z5397,Z1047,Z1047⟩,⟨(R (R Z2161 u46 46) u58 58),Z5841,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3211,(R (R Z6796 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨Z488,(R Z4953 u96 96),Z488,Z488⟩,⟨Z1224,Z5502,Z1224,Z1224⟩,⟨Z2413,Z6056,Z2413,Z2413⟩,⟨Z3445,Z7206,Z3445,Z3445⟩⟩,⟨⟨(R u30 Z655 30),Z5054,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2661 u116 116),(R Z6276 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3750,(R (R Z7650 u28 28) u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z840 65),(R Z5309 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u57 Z2945 57),(R Z6488 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4443 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33533 ok33533)
