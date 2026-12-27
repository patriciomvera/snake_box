import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035926877187407924) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651620) (lf 999890383049900068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1777753) (lf 3178785)) (node (node (lf 647215) (lf 136353133035596) (lf 647215) (lf 647215)) (lf 3691323417) (lf 17114587351) (lf 3424613)) (node (node (lf 48930482233367) (lf 1144030867275546700) (lf 48930482233367) (lf 48930482233367)) (lf 1026937276964839618) (lf 8121000009) (lf 136349643374616)) (node (node (lf 2617548835) (lf 720652914447876108) (lf 2617548835) (lf 2617548835)) (lf 114362968211596) (lf 2023543) (lf 100066832859176))) (node (node (node (lf 106663500726404) (lf 9150611980239078457396) (lf 106663500726404) (lf 106663500726404)) (lf 7449600047) (lf 66526963769417) (lf 3424565)) (node (node (lf 12013723795) (lf 17047519332) (lf 12013723795) (lf 12013723795)) (lf 102816351084699) (lf 7181475939) (lf 3424627)) (node (node (lf 720660063086346376) (lf 9150548947436481200212) (lf 720660063086346376) (lf 720660063086346376)) (lf 15436669122) (lf 130857655943338) (lf 1144034162320818200)) (node (node (lf 56628540203047) (lf 1071975466825269336) (lf 56628540203047) (lf 56628540203047)) (lf 132506252353741) (lf 16712122584) (lf 8855464068462118993960))) (node (node (node (lf 319495) (lf 128655075131446) (lf 319495) (lf 319495)) (lf 12550856883) (lf 1117015867454570648) (lf 3547567)) (node (node (lf 117108525703317) (lf 963886874261880904) (lf 117108525703317) (lf 117108525703317)) (lf 1432179320012849198) (lf 107598678076771388835266596) (lf 11274616843)) (node (node (lf 14698111123) (lf 9150621006130030886998) (lf 14698111123) (lf 14698111123)) (lf 44535120437257) (lf 13503516619794991923246) (lf 119857237147676)) (node (node (lf 22542605918217) (lf 7674737322161552801800) (lf 22542605918217) (lf 22542605918217)) (lf 14698569923) (lf 2089201) (lf 139649520042028))) (node (node (node (lf 614411) (lf 9150639005135377612858) (lf 614411) (lf 614411)) (lf 4228309031) (lf 6241869901) (lf 3359063)) (node (node (lf 10256632912558071889926) (lf 1035953265466703944) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 14161633475) (lf 135805726941351) (lf 756688305114120216)) (node (node (lf 1564833) (lf 1144046261780742240) (lf 1564833) (lf 1564833)) (lf 119860459299010) (lf 16174948529) (lf 8855392004271011168284)) (node (node (lf 11812544648) (lf 8191020978444014092300) (lf 11812544648) (lf 11812544648)) (lf 52232775720983) (lf 3211535) (lf 100067638165556)))) (node (node (node (node (lf 155659) (lf 8855355988668131672116) (lf 155659) (lf 155659)) (node (lf 11812577450) (lf 7674737355146901635140) (lf 11812577450) (lf 11812577450)) (lf 53332287348809) (lf 3162407)) (node (node (lf 3288473609) (lf 17047388244) (lf 3288473609) (lf 3288473609)) (lf 8120606761) (lf 53332690018337) (lf 3309929)) (node (node (lf 2214797321) (lf 1144037464345411660) (lf 2214797321) (lf 2214797321)) (lf 1026937276964839556) (lf 8121098281) (lf 1008889885857742872)) (node (node (lf 12013854883) (lf 972859991139221526) (lf 12013854883) (lf 12013854883)) (lf 7449747535) (lf 17114800375) (lf 116559507521576))) (node (node (node (lf 1409392645) (lf 9150666023434607001652) (lf 1409392645) (lf 1409392645)) (lf 11216124826914660876304) (lf 103972048137830297584074776) (lf 3227961)) (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 102816283967642) (lf 15369789635) (lf 3187075)) (node (node (lf 972865490711134344) (lf 9150611997831264501844) (lf 972865490711134344) (lf 972865490711134344)) (lf 44535120453701) (lf 7315742821) (lf 1144050654995480600)) (node (node (lf 88859811120685952419553286) (lf 7305586267904576503816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 131956429430988) (lf 893021) (lf 9150395803058917769260))) (node (node (node (lf 79791760605864921497911300) (lf 1026920777310076982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550824083) (lf 52232909840411) (lf 3227975)) (node (node (lf 99516339626117) (lf 1117009263874179144) (lf 99516339626117) (lf 99516339626117)) (lf 17114325175) (lf 15369781444) (lf 16107044871)) (node (node (lf 18143888187405) (lf 1144050659156230230) (lf 18143888187405) (lf 18143888187405)) (lf 5973352521) (lf 1144046262788374758) (lf 131951865233436)) (node (node (lf 2751782921) (lf 5682263784414951669772) (lf 2751782921) (lf 2751782921)) (lf 102762974726248130400632852) (lf 1974497) (lf 9150503889449974857772))) (node (node (node (lf 95118293049477) (lf 13690830920) (lf 95118293049477) (lf 95118293049477)) (lf 105015642841255) (lf 6510321693) (lf 3359067)) (node (node (lf 100615582834835) (lf 1080990361923141704) (lf 100615582834835) (lf 100615582834835)) (lf 46734412161093) (lf 1108016365720846502) (lf 8043591147639215128600)) (node (node (lf 1826971) (lf 9150666049822886068324) (lf 1826971) (lf 1826971)) (lf 44535388921925) (lf 111830139851395718072385586) (lf 8265123215508996046876)) (node (node (lf 90068884478223274941366282) (lf 7969714097152671875092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 65426780905495) (lf 3162391) (lf 116560312827956)))) (node (node (node (node (lf 548883) (lf 9150539922645040398388) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 7969930297422576746566) (lf 3288719399) (lf 3288719399)) (lf 48934106505241) (lf 3309863)) (node (node (lf 5436219409) (lf 136354072559706) (lf 5436219409) (lf 5436219409)) (lf 11511308763640348606488) (lf 12986944728738600517712) (lf 3162479)) (node (node (lf 84122774184073) (lf 9150611993433217990732) (lf 84122774184073) (lf 84122774184073)) (lf 56630687948871) (lf 13282196221107966115880) (lf 8265096191712208519192)) (node (node (lf 1017911383730471075) (lf 972865488697360416) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 6375989319) (lf 17114783975) (lf 131952670539816))) (node (node (node (lf 10000343173) (lf 12214403126) (lf 10000343173) (lf 10000343173)) (lf 16107577512) (lf 123709622509721) (lf 3440955)) (node (node (lf 46732801122309) (lf 17047683192) (lf 46732801122309) (lf 46732801122309)) (lf 4094124061) (lf 15504007331) (lf 3416479)) (node (node (lf 50031738724379) (lf 1144042962440503380) (lf 50031738724379) (lf 50031738724379)) (lf 48933703852103) (lf 7584194637) (lf 8043591149838238384156)) (node (node (lf 127005875314855) (lf 7231844327605877866504) (lf 127005875314855) (lf 127005875314855)) (lf 6107603027) (lf 17114783967) (lf 11543314476))) (node (node (node (lf 92369178402948) (lf 1144050657008746550) (lf 92369178402948) (lf 92369178402948)) (lf 4094074917) (lf 104576584816600607743361050) (lf 3195211)) (node (node (lf 6641530511650192507012) (lf 1117010363385823304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5033746499) (lf 7449927751) (lf 85772107743256)) (node (node (lf 86322065875085) (lf 9150639022727563657306) (lf 86322065875085) (lf 86322065875085)) (lf 1663051) (lf 139654017663206) (lf 7822338307344378200092)) (node (node (lf 2751766537) (lf 6272559594774731063308) (lf 2751766537) (lf 2751766537)) (lf 119311307415701) (lf 3318163) (lf 8855464070661142249516))) (node (node (node (lf 94568470126724) (lf 15033172040) (lf 94568470126724) (lf 94568470126724)) (lf 855784546461073558) (lf 1826911) (lf 3490139)) (node (node (lf 118209782161559) (lf 1117024657037197384) (lf 118209782161559) (lf 118209782161559)) (lf 97926681115941660810297348) (lf 8121016421) (lf 1144013271599579160)) (node (node (lf 999903581619568790) (lf 1144046262183395430) (lf 999903581619568790) (lf 999903581619568790)) (lf 100344827939109294114947084) (lf 1859795) (lf 1144039660147474460)) (node (node (lf 129205167022243) (lf 999881586956861462) (lf 129205167022243) (lf 129205167022243)) (lf 122610110881943) (lf 3326231) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 1144034164199866420) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 53332287332377) (lf 3178801)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665770) (lf 123709622460577) (lf 3309935)) (node (node (lf 119307280507017) (lf 9150666036628746534988) (lf 119307280507017) (lf 119307280507017)) (lf 98531217821735768226848774) (lf 131407411765419) (lf 1144030863785885720)) (node (node (lf 88253503491431971867082756) (lf 936856482887630916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 53331750395977) (lf 16577781943) (lf 1080956277062434856))) (node (node (node (lf 13221666949) (lf 119858981978166) (lf 13221666949) (lf 13221666949)) (lf 12282405043) (lf 136904298930329) (lf 3244351)) (node (node (lf 117108525670547) (lf 1035940071326974024) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 1876069) (lf 3539325)) (node (node (lf 14698127515) (lf 9150593984532266614870) (lf 14698127515) (lf 14698127515)) (lf 48933166964745) (lf 7315497005) (lf 1144013271868014620)) (node (node (lf 126456052383911) (lf 8191075019440519381000) (lf 126456052383911) (lf 126456052383911)) (lf 14295916739) (lf 140204310388959) (lf 136350985551916))) (node (node (node (lf 11275534473) (lf 9150503897146556252218) (lf 11275534473) (lf 11275534473)) (lf 12148162708) (lf 120410617757850) (lf 3391829)) (node (node (lf 7822230220957683957892) (lf 1035951066443415624) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 15235326147) (lf 131407143526599) (lf 9150287705672744402968)) (node (node (lf 86321998758028) (lf 1144039664710877280) (lf 86321998758028) (lf 86321998758028)) (lf 120410282221763) (lf 7583965233) (lf 9150503880653881835548)) (node (node (lf 97318121824393) (lf 7305577262904345001996) (lf 97318121824393) (lf 97318121824393)) (lf 117112082825364) (lf 3293449) (lf 1144042959756148780))) (node (node (node (lf 139275) (lf 16107044936) (lf 139275) (lf 139275)) (lf 1107989974220062870) (lf 1576312652513853518) (lf 3342687)) (node (node (lf 1253401) (lf 8486457149184428113996) (lf 1253401) (lf 1253401)) (lf 125908377247941) (lf 8121016393) (lf 125354526933016)) (node (node (lf 1297089471455625232) (lf 1144050660498407530) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 114362968260804) (lf 991349) (lf 98967321215016)) (node (node (lf 128655344099490) (lf 7674737329858134196246) (lf 128655344099490) (lf 128655344099490)) (lf 9076798002144061571270) (lf 3440925) (lf 136351522422836))))) (node (node (node (node (node (lf 155653) (lf 1080962874132201524) (lf 155653) (lf 155653)) (node (lf 90673421238057828838834188) (lf 999907975236206628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332287348821) (lf 3244321)) (node (node (lf 9961593105863934033926) (lf 123159530176596) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 8120623145) (lf 1144037465621479638) (lf 3457381)) (node (node (lf 1677910025) (lf 9150548943038434689100) (lf 1677910025) (lf 1677910025)) (lf 954875284410613892) (lf 8120999977) (lf 17046896664)) (node (node (lf 2885984291) (lf 76974068629516) (lf 2885984291) (lf 2885984291)) (lf 5436465227) (lf 7986798679) (lf 819747495990444072))) (node (node (node (lf 1089541) (lf 1144039661758087220) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 53332287234073) (lf 3506485)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 104466155454634) (lf 7181492323) (lf 3506547)) (node (node (lf 7969714099905612644488) (lf 8265123246295321624660) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 126458200121538) (lf 129207784521898) (lf 9150593950447406153752)) (node (node (lf 88858040197222780681601030) (lf 5460866824533992112136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 131956429430988) (lf 1007723) (lf 9150611973642008690728))) (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (lf 12282388643) (lf 1117015867454554264) (lf 3195205)) (node (node (lf 99516071190661) (lf 1008922871206674504) (lf 99516071190661) (lf 99516071190661)) (lf 12819325111) (lf 15369781444) (lf 12080021515)) (node (node (lf 14698373275) (lf 9150639020528540401750) (lf 14698373275) (lf 14698373275)) (lf 5973286981) (lf 132507192090855) (lf 123155772080156)) (node (node (lf 3288670247) (lf 7969885227341442498568) (lf 3288670247) (lf 3288670247)) (lf 14698569875) (lf 2089185) (lf 8412634126500250615852))) (node (node (node (lf 1155085) (lf 1144042960695672890) (lf 1155085) (lf 1155085)) (lf 4228309015) (lf 6241869853) (lf 3424599)) (node (node (lf 10256777027746147745798) (lf 1080989262411497544) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 15235375299) (lf 131407143297191) (lf 8264898033328603856920)) (node (node (lf 1826977) (lf 1144050659827318880) (lf 1826977) (lf 1826977)) (lf 128656552321218) (lf 1007667) (lf 9150539909450900865052)) (node (node (lf 1400875) (lf 8781316788803793485836) (lf 1400875) (lf 1400875)) (lf 48934106488855) (lf 3244303) (lf 9150422829054728552500)))) (node (node (node (node (lf 286731) (lf 8043735278220454035508) (lf 286731) (lf 286731)) (node (lf 11611226252) (lf 7969885260326791331908) (lf 11611226252) (lf 11611226252)) (lf 66526963769431) (lf 3211559)) (node (node (lf 5435957257) (lf 136353804124246) (lf 5435957257) (lf 5435957257)) (lf 8120606745) (lf 53332689952801) (lf 3342697)) (node (node (lf 48930482233353) (lf 8486529206778466173004) (lf 48930482233353) (lf 48930482233353)) (lf 56630151028807) (lf 7583899689) (lf 1026904284635660312)) (node (node (lf 15235080355) (lf 891800695001890848) (lf 15235080355) (lf 15235080355)) (lf 5302214727) (lf 16712130791) (lf 117659019165736))) (node (node (node (lf 2483200005) (lf 1144046258827952180) (lf 2483200005) (lf 2483200005)) (lf 132503030833321) (lf 123709622509781) (lf 3277113)) (node (node (lf 46731190542357) (lf 136355146301546) (lf 46731190542357) (lf 46731190542357)) (lf 855786745484361882) (lf 15369789603) (lf 3219847)) (node (node (lf 972865490711117960) (lf 8855473099850629562452) (lf 972865490711117960) (lf 972865490711117960)) (lf 48933166964805) (lf 7315742797) (lf 94568469331996)) (node (node (lf 88859811120685952352403462) (lf 7674521149379438624776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16107962577) (lf 892989) (lf 100067101294636))) (node (node (node (lf 79791760605869319544422404) (lf 1116992771199664182) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 6863008549520194945170) (lf 104576584825608357357961290) (lf 3260743)) (node (node (lf 117108525670533) (lf 139652204494920) (lf 117108525670533) (lf 117108525670533)) (lf 139650796044470) (lf 1876164) (lf 16643981319)) (node (node (lf 85837127663781805736280084) (lf 9150593986731289870426) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 48933703852041) (lf 131957436268774) (lf 136349911810076)) (node (node (lf 26940786647049) (lf 5903624713299868942348) (lf 26940786647049) (lf 26940786647049)) (lf 102762974726246480931749908) (lf 139654621692128) (lf 9150548925446248644652))) (node (node (node (lf 112710479093893) (lf 14227767368) (lf 112710479093893) (lf 112710479093893)) (lf 100617327796375) (lf 6241820749) (lf 3391835)) (node (node (lf 118207768879251) (lf 1117019159478976584) (lf 118207768879251) (lf 118207768879251)) (lf 55530505183301) (lf 1108012517094375590) (lf 8412526029114077249560)) (node (node (lf 1564823) (lf 1144046262049177700) (lf 1564823) (lf 1564823)) (lf 44535388921869) (lf 2023651) (lf 9150566931048665137180)) (node (node (lf 102815948431523) (lf 8191237155624174780436) (lf 102815948431523) (lf 102815948431523)) (lf 103367511432038939215151174) (lf 3227927) (lf 117659824472116)))) (node (node (node (node (lf 548899) (lf 1144030865664933940) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 8191327255104513048646) (lf 4228259887) (lf 4228259887)) (lf 66526426882073) (lf 3326247)) (node (node (lf 1543675923) (lf 17047437402) (lf 1543675923) (lf 1543675923)) (lf 1405189058061467672) (lf 12986944728738600517664) (lf 3244399)) (node (node (lf 119307280507029) (lf 9150621000632472748108) (lf 119307280507029) (lf 119307280507029)) (lf 98530627489893313900199942) (lf 1925227) (lf 8412670144302153367576)) (node (node (lf 29140078338083) (lf 999887086058979360) (lf 29140078338083) (lf 29140078338083)) (lf 7449731143) (lf 17114783959) (lf 136350717116456))) (node (node (node (lf 13221568645) (lf 112162400469046) (lf 13221568645) (lf 13221568645)) (lf 1466419) (lf 136903762043033) (lf 3506491)) (node (node (lf 99516071190675) (lf 954875276826345544) (lf 99516071190675) (lf 99516071190675)) (lf 4094074925) (lf 15772442819) (lf 3441021)) (node (node (lf 10404369013426299748362) (lf 9150666041026793046100) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 5436416071) (lf 7584194605) (lf 8412526031313100505116)) (node (node (lf 127005875298467) (lf 7305631303900850290696) (lf 127005875298467) (lf 127005875298467)) (lf 6107619411) (lf 17114718431) (lf 125355869110316))) (node (node (node (lf 10201669764) (lf 12482838586) (lf 10201669764) (lf 10201669764)) (lf 3557072917) (lf 122060489244874) (lf 3457357)) (node (node (lf 7822122132367603810436) (lf 139652338729032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 13356277955) (lf 7449927719) (lf 8043483061248158040088)) (node (node (lf 720662262378037388) (lf 9150666044325327929434) (lf 720662262378037388) (lf 720662262378037388)) (lf 58829174317131) (lf 1974385) (lf 8265060165114212745244)) (node (node (lf 3288670217) (lf 6493920523659648335884) (lf 3288670217) (lf 3288670217)) (lf 118761551708356) (lf 3178761) (lf 9150611975841031946284))) (node (node (node (lf 112160656171140) (lf 15301640264) (lf 112160656171140) (lf 112160656171140)) (lf 1107989974220161190) (lf 53332690034775) (lf 3211615)) (node (node (lf 118209782145171) (lf 139654083772488) (lf 118209782145171) (lf 118209782145171)) (lf 117111747289283) (lf 6913040457) (lf 100065759117336)) (node (node (lf 1318945) (lf 1144050660229972070) (lf 1318945) (lf 1318945)) (lf 100344827939109294114897932) (lf 1859763) (lf 8855491083462813499420)) (node (node (lf 102266125508770) (lf 7305793441184017317910) (lf 102266125508770) (lf 102266125508770)) (lf 135804250415303) (lf 3162395) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 1144037462734798900) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 66526426865737) (lf 3244337)) (node (node (lf 10403094675) (lf 17047486560) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665754) (lf 1013431976446263456) (lf 3408241)) (node (node (lf 119307817394325) (lf 1144046260438564940) (lf 119307817394325) (lf 119307817394325)) (lf 98531217821735768159698950) (lf 129207851638955) (lf 8265105198911463276568)) (node (node (lf 88255274378863047984037892) (lf 972885279906660420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 62127843418185) (lf 16577650871) (lf 1116985074618269736))) (node (node (node (lf 882786900221427845) (lf 123157516910646) (lf 882786900221427845) (lf 882786900221427845)) (lf 12550840499) (lf 1117015867454570708) (lf 3277119)) (node (node (lf 117110136283283) (lf 1080976068271767624) (lf 117110136283283) (lf 117110136283283)) (lf 34638576148527) (lf 6778806341) (lf 3383707)) (node (node (lf 102814874558611) (lf 9150611998930776129622) (lf 102814874558611) (lf 102814874558611)) (lf 4899528713) (lf 1957999) (lf 102265050841116)) (node (node (lf 126456052375714) (lf 7305793433487435923464) (lf 126456052375714) (lf 126456052375714)) (lf 14295916691) (lf 140204310257855) (lf 17047060524))) (node (node (node (lf 106507) (lf 9150539925943575281722) (lf 106507) (lf 106507)) (lf 12148162708) (lf 999919527894007962) (lf 3424597)) (node (node (lf 7822230220957885309060) (lf 1053965465221333064) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 13624729795) (lf 131407143526567) (lf 1144000077459849240)) (node (node (lf 87971467526284) (lf 9150621011627589025888) (lf 87971467526284) (lf 87971467526284)) (lf 129206375243971) (lf 13577312605488510795824) (lf 8043735265026314502172)) (node (node (lf 11812544678) (lf 7453151215494289850380) (lf 11812544678) (lf 11812544678)) (lf 118761551593620) (lf 3178765) (lf 9150666019036560490540))) (node (node (node (lf 385041) (lf 16643981384) (lf 385041) (lf 385041)) (lf 3691421737) (lf 1576312102422495310) (lf 3408225)) (node (node (lf 18143619768341) (lf 8634031101774372962380) (lf 18143619768341) (lf 18143619768341)) (lf 117111747289221) (lf 8121098341) (lf 126454038577176)) (node (node (lf 10805813401) (lf 666609718516678668) (lf 10805813401) (lf 10805813401)) (lf 936861435992506508) (lf 958565) (lf 810740296735686696)) (node (node (lf 1417261) (lf 999883785980117018) (lf 1417261) (lf 1417261)) (lf 9076798002144061571222) (lf 3473693) (lf 17047126068))))) (node (node (node (node (node (lf 286725) (lf 1116991671688036404) (lf 286725) (lf 286725)) (node (lf 90673421238059478307602444) (lf 7674728331454972461094) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48934106603593) (lf 3277089)) (node (node (lf 2214731789) (lf 131955623329876) (lf 2214731789) (lf 2214731789)) (lf 8120623129) (lf 1843297) (lf 3506533)) (node (node (lf 48929945346057) (lf 9150566957436944203852) (lf 48929945346057) (lf 48929945346057)) (lf 1026932878448541828) (lf 6778593321) (lf 954846689523990552)) (node (node (lf 2886000675) (lf 936825696562053132) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 7986798647) (lf 102265856147496))) (node (node (node (lf 2483101701) (lf 8855473082258443518004) (lf 2483101701) (lf 2483101701)) (lf 11215841098488869093392) (lf 66526963769369) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104466155454618) (lf 15504023779) (lf 3252619)) (node (node (lf 972865490711134356) (lf 9150593983432754987092) (lf 972865490711134356) (lf 972865490711134356)) (lf 15436792007) (lf 1071985919098699946) (lf 1144037460855750680)) (node (node (lf 88859811084653856798556166) (lf 5903633718300100444168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15034097868) (lf 1007707) (lf 9150666016837537234984))) (node (node (node (lf 79790579942186610048679940) (lf 136351656640566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12282388627) (lf 1794139) (lf 3162439)) (node (node (lf 117108257235077) (lf 1035944469373550664) (lf 117108257235077) (lf 117108257235077)) (lf 140200551866551) (lf 1876194) (lf 12214255627)) (node (node (lf 120409073868947) (lf 9150666042126304673878) (lf 120409073868947) (lf 120409073868947)) (lf 48933166948361) (lf 140203907735787) (lf 125354795368476)) (node (node (lf 2751782921) (lf 7969930263337716285448) (lf 2751782921) (lf 2751782921)) (lf 46734814781461) (lf 2040049) (lf 8633995055385167888428))) (node (node (node (lf 42334217805837) (lf 1144046259230605370) (lf 42334217805837) (lf 42334217805837)) (lf 3691307031) (lf 6510321749) (lf 3490135)) (node (node (lf 10256777044238889312262) (lf 1117018059967332424) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8338874188302428700867) (lf 135805189808295) (lf 8412471985918548705304)) (node (node (lf 1269911) (lf 8855473108646722584676) (lf 1269911) (lf 1269911)) (lf 128657491845314) (lf 811091) (lf 1144030864054321180)) (node (node (lf 58827831877675) (lf 8191237151226128269324) (lf 58827831877675) (lf 58827831877675)) (lf 47834326425623) (lf 3260687) (lf 12080185396)))) (node (node (node (node (lf 548875) (lf 8412670159695316156468) (lf 548875) (lf 548875)) (node (lf 11812577420) (lf 7969930296323065118788) (lf 11812577420) (lf 11812577420)) (lf 53332287348761) (lf 3227943)) (node (node (lf 3288604689) (lf 17047404630) (lf 3288604689) (lf 3288604689)) (lf 8120508441) (lf 53332555735073) (lf 3359083)) (node (node (lf 5972959257) (lf 8634103159368411021388) (lf 5972959257) (lf 5972959257)) (lf 56630687899719) (lf 8120770601) (lf 1116976278525247512)) (node (node (lf 12013887651) (lf 891800695404544032) (lf 12013887651) (lf 12013887651)) (lf 6375989323) (lf 16712130775) (lf 125355600674856))) (node (node (node (lf 4630814725) (lf 1144050656874528820) (lf 4630814725) (lf 4630814725)) (lf 131953275011240) (lf 136903762043093) (lf 3309881)) (node (node (lf 46732801155093) (lf 136355548954736) (lf 46732801155093) (lf 46732801155093)) (lf 4094124085) (lf 15772475619) (lf 3375485)) (node (node (lf 1269787) (lf 1144040763417215060) (lf 1269787) (lf 1269787)) (lf 4899528773) (lf 7315742765) (lf 9150359765465805717532)) (node (node (lf 100616656707747) (lf 7969669054559328321544) (lf 100616656707747) (lf 100616656707747)) (lf 1728595) (lf 14020074998952721350716) (lf 9150404810258172526636))) (node (node (node (lf 79791760605869320014209030) (lf 9150566945342316298294) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1482805) (lf 104576584825608357357961242) (lf 3293511)) (node (node (lf 117110136348821) (lf 1008923970718318664) (lf 117110136348821) (lf 117110136348821)) (lf 1597507) (lf 1892455) (lf 16643981323)) (node (node (lf 85837127663780156267462668) (lf 1144039664308224090) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 5436416009) (lf 139654084813034) (lf 17046929436)) (node (node (lf 2751766537) (lf 666609713080860684) (lf 2751766537) (lf 2751766537)) (lf 102762974726248130400518164) (lf 3187075) (lf 9150566939844758159404))) (node (node (node (lf 112711552835717) (lf 14362001480) (lf 112711552835717) (lf 112711552835717)) (lf 105015642742935) (lf 6241820701) (lf 3440987)) (node (node (lf 12282175639) (lf 139653412601928) (lf 12282175639) (lf 12282175639)) (lf 55531042054213) (lf 9076870067985174806694) (lf 8855247886883911794712)) (node (node (lf 1826967) (lf 1144050660095754340) (lf 1826967) (lf 1826967)) (lf 59928820162573) (lf 2023635) (lf 9150593952646429409308)) (node (node (lf 129204227498147) (lf 7969714098252183502870) (lf 129204227498147) (lf 129204227498147)) (lf 119311441748167) (lf 3277079) (lf 119858847760436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412679166894570913844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449485359) (lf 53332287332425) (lf 3162411)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 12986944728738600452128) (lf 3260783)) (node (node (lf 88520954929289) (lf 8855491109851092566092) (lf 88520954929289) (lf 88520954929289)) (lf 98531217785703672605851654) (lf 109412288176133265261609034) (lf 8855392002071987912728)) (node (node (lf 29140078338053) (lf 1071944680097038368) (lf 29140078338053) (lf 29140078338053)) (lf 7449862223) (lf 17114783927) (lf 17047027752))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 3691421747) (lf 123709622493337) (lf 3522875)) (node (node (lf 117108257235091) (lf 981896874993221704) (lf 117108257235091) (lf 117108257235091)) (lf 4094074909) (lf 15772442787) (lf 3473789)) (node (node (lf 10537361555) (lf 1144046260975435860) (lf 10537361555) (lf 10537361555)) (lf 44535120453641) (lf 7315693645) (lf 8855247889082935050268)) (node (node (lf 100066833784994) (lf 7674566185375712411656) (lf 100066833784994) (lf 100066833784994)) (lf 14430150867) (lf 17114718399) (lf 126455380754476))) (node (node (node (lf 11275411588) (lf 131953878499386) (lf 11275411588) (lf 11275411588)) (lf 93091568025196665124454420) (lf 122060489244826) (lf 3490125)) (node (node (lf 7822230220957885309074) (lf 1117012562409111624) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 13624713411) (lf 6912794663) (lf 8412417942723020161048)) (node (node (lf 87971467575444) (lf 1144046261378089050) (lf 87971467575444) (lf 87971467575444)) (lf 58829979623499) (lf 7584210993) (lf 8633995046589074866204)) (node (node (lf 401449) (lf 7010429357724455305228) (lf 401449) (lf 401449)) (lf 118761551708308) (lf 3227913) (lf 8855491092258906521644))) (node (node (node (lf 112161729912964) (lf 15435874376) (lf 112161729912964) (lf 112161729912964)) (lf 1107989974220161174) (lf 53332690001999) (lf 3277151)) (node (node (lf 14429905047) (lf 139654620708936) (lf 14429905047) (lf 14429905047)) (lf 125907840311491) (lf 8121098343) (lf 10201137176)) (node (node (lf 53328528777241) (lf 9150666053121420951658) (lf 53328528777241) (lf 53328528777241)) (lf 114912724082885) (lf 1728691) (lf 9150638988642703196188)) (node (node (lf 128654404575394) (lf 7674728322658879438870) (lf 128654404575394) (lf 128654404575394)) (lf 119311441649815) (lf 3375389) (lf 128654940913716)))) (node (node (node (node (lf 1597587) (lf 8486529193584326639668) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 48933972287513) (lf 3260721)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (lf 94905178115550791936065562) (lf 1859683) (lf 3482023)) (node (node (lf 119307280490633) (lf 1144050658485141580) (lf 119307280490633) (lf 119307280490633)) (lf 127008023044291) (lf 130857656139978) (lf 9150548914451132366872)) (node (node (lf 88255274414891845003001860) (lf 972886379418288198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 62128917192781) (lf 2039929) (lf 9150503887250951602216))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 12148170915) (lf 1008925627905638552) (lf 3309887)) (node (node (lf 86321931657349) (lf 1117004865827602504) (lf 86321931657349) (lf 86321931657349)) (lf 1432179320012849198) (lf 6778806309) (lf 10200743943)) (node (node (lf 120407060603027) (lf 1144039664039788630) (lf 120407060603027) (lf 120407060603027)) (lf 48933703852101) (lf 62129856929895) (lf 9150422815860589019164)) (node (node (lf 1384489) (lf 7674728314962298044424) (lf 1384489) (lf 1384489)) (lf 14698602707) (lf 1148553160883421374) (lf 1035922479140896812))) (node (node (node (lf 221195) (lf 1144034164602519610) (lf 221195) (lf 221195)) (lf 1482900) (lf 6510321755) (lf 3473749)) (node (node (lf 1237015) (lf 1117015860944044104) (lf 1237015) (lf 1237015)) (lf 14161600707) (lf 127008828350631) (lf 6862945483724127797272)) (node (node (lf 1319067) (lf 1144040764222521440) (lf 1319067) (lf 1319067)) (lf 129207314784459) (lf 16175194289) (lf 8265096193911231774748)) (node (node (lf 11342758024) (lf 7674512144379207122956) (lf 11342758024) (lf 11342758024)) (lf 1761367) (lf 3195149) (lf 1144046258291081260))) (node (node (node (lf 647185) (lf 2080840) (lf 647185) (lf 647185)) (lf 3691421721) (lf 140202833862875) (lf 3490145)) (node (node (lf 18143619768329) (lf 8855392030659290234956) (lf 18143619768329) (lf 18143619768329)) (lf 125907840311429) (lf 7584129097) (lf 128653061865496)) (node (node (lf 123156108116120) (lf 666609718919331852) (lf 123156108116120) (lf 123156108116120)) (lf 114362968260748) (lf 958549) (lf 8412526037910170271784)) (node (node (lf 26941055131685) (lf 8191237162221244547104) (lf 26941055131685) (lf 26941055131685)) (lf 9076770979996205891734) (lf 3490077) (lf 954862082686779444))))) (node (node (node (node (node (lf 548869) (lf 139650056912948) (lf 548869) (lf 548869)) (node (lf 96768634470540) (lf 7969930279830390702118) (lf 96768634470540) (lf 96768634470540)) (lf 66526426882133) (lf 3195173)) (node (node (lf 2214731785) (lf 136353669906516) (lf 2214731785) (lf 2214731785)) (lf 3557105689) (lf 53332690018385) (lf 3539301)) (node (node (lf 5972893719) (lf 9150593979034708475980) (lf 5972893719) (lf 5972893719)) (lf 1026937276495052932) (lf 8121098313) (lf 963853888912949272)) (node (node (lf 11476983971) (lf 720657312494387220) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 7986667575) (lf 11274879016))) (node (node (node (lf 4630585349) (lf 9150620987438333214772) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795094032) (lf 66526426767385) (lf 3178809)) (node (node (lf 1220629) (lf 17047535718) (lf 1220629) (lf 1220629)) (lf 104466155389082) (lf 15772459235) (lf 3449251)) (node (node (lf 972861642219094152) (lf 1144037464882282580) (lf 972861642219094152) (lf 972861642219094152)) (lf 126458200121538) (lf 7584194667) (lf 1144039659879039000)) (node (node (lf 88859811120682653817520134) (lf 7231799291609604079624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16107839692) (lf 1007675) (lf 98967589650476))) (node (node (node (lf 79791760533807327459983364) (lf 17047142454) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550824099) (lf 52232909905995) (lf 3211591)) (node (node (lf 117110136316053) (lf 1080980466318344264) (lf 117110136316053) (lf 117110136316053)) (lf 17114325179) (lf 15369781444) (lf 15033171975)) (node (node (lf 981886983818403986) (lf 1144046261109653590) (lf 981886983818403986) (lf 981886983818403986)) (lf 4899512329) (lf 140203773485287) (lf 128653330300956)) (node (node (lf 335911) (lf 5534689831825006821388) (lf 335911) (lf 335911)) (lf 102762974726248130400632900) (lf 2040033) (lf 8855355984270085161004))) (node (node (node (lf 80999653353768227677749252) (lf 1144050657277182010) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34638307581975) (lf 6510321741) (lf 3342681)) (node (node (lf 10256777044238822162438) (lf 139653278367816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1613893) (lf 1108016365720846534) (lf 98966247473176)) (node (node (lf 1564827) (lf 9150621013826612281444) (lf 1564827) (lf 1564827)) (lf 1679437) (lf 679987) (lf 9150548916650155622428)) (node (node (lf 90067113590792198824411146) (lf 7674566191972782178324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232641372183) (lf 3293455) (lf 112162266251316)))) (node (node (node (node (lf 286739) (lf 8855392017465150701620) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 8191291225207982391364) (lf 3288719403) (lf 3288719403)) (lf 66526426882121) (lf 3260711)) (node (node (lf 5436088337) (lf 123159932829786) (lf 5436088337) (lf 5436088337)) (lf 1405152774043533336) (lf 53332287299617) (lf 3457387)) (node (node (lf 5972893705) (lf 8855464088253328293964) (lf 5972893705) (lf 5972893705)) (lf 56630687883331) (lf 13282160192310947151912) (lf 8043735262827291246616)) (node (node (lf 15235113123) (lf 936836691678330912) (lf 15235113123) (lf 15235113123)) (lf 7449731147) (lf 16712130743) (lf 126455112319016))) (node (node (node (lf 9463472261) (lf 9150422830154240180278) (lf 9463472261) (lf 9463472261)) (lf 16107577516) (lf 119311441764505) (lf 3359035)) (node (node (lf 46732801187861) (lf 17047617648) (lf 46732801187861) (lf 46732801187861)) (lf 4094124077) (lf 15504007363) (lf 3391869)) (node (node (lf 32437539397651) (lf 8855491114249139077204) (lf 32437539397651) (lf 32437539397651)) (lf 40136939708425) (lf 7584194661) (lf 98966515908636)) (node (node (lf 127004935774371) (lf 8191029983444245594120) (lf 127004935774371) (lf 127004935774371)) (lf 5839167571) (lf 17114783983) (lf 102266124582956))) (node (node (node (lf 92919001325701) (lf 9150666024534118629430) (lf 92919001325701) (lf 92919001325701)) (lf 3557187605) (lf 104576584825608357357895706) (lf 3342663)) (node (node (lf 117110136283269) (lf 1035945568885194824) (lf 117110136283269) (lf 117110136283269)) (lf 4765294659) (lf 6913024071) (lf 2080779)) (node (node (lf 85837127663781805736230924) (lf 9150621008329054142554) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5973286921) (lf 139654084813030) (lf 1116978477548503068)) (node (node (lf 335909) (lf 6124985642184786214924) (lf 335909) (lf 335909)) (lf 119311307530437) (lf 3195139) (lf 8634103141776224976940))) (node (node (node (lf 112711552966797) (lf 14630469704) (lf 112711552966797) (lf 112711552966797)) (lf 135801968320663) (lf 6241755165) (lf 3473755)) (node (node (lf 14429659287) (lf 1117021358502264904) (lf 14429659287) (lf 14429659287)) (lf 55531042086981) (lf 7584145509) (lf 9150395792063801491480)) (node (node (lf 1827007) (lf 9150666050922397696102) (lf 1827007) (lf 1827007)) (lf 100344827939109294114947140) (lf 2023603) (lf 9150611967044938924060)) (node (node (lf 129205167038635) (lf 8191075027137100775446) (lf 129205167038635) (lf 129205167038635)) (lf 122610110881991) (lf 3293463) (lf 123157382692916)))) (node (node (node (node (lf 1204357) (lf 1144031965176578100) (lf 1204357) (lf 1204357)) (lf 3154468903) (lf 66526963769429) (lf 3457325)) (node (node (lf 3422740499) (lf 131956428636256) (lf 3422740499) (lf 3422740499)) (lf 34638576050203) (lf 12986944727638820388896) (lf 3285391)) (node (node (lf 119307817394327) (lf 9150639015030982262860) (lf 119307817394327) (lf 119307817394327)) (lf 98531217821732469624815622) (lf 109412288176133265261609002) (lf 9150539907251877609496)) (node (node (lf 55528894341157) (lf 972881981371777086) (lf 55528894341157) (lf 55528894341157)) (lf 53331750412361) (lf 16577781975) (lf 1026913080728682536))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 136903762026649) (lf 3162431)) (node (node (lf 99516339626131) (lf 1008918473160097864) (lf 99516339626131) (lf 99516339626131)) (lf 4094009373) (lf 8634112179769926238370) (lf 3506557)) (node (node (lf 12550643867) (lf 1144050659022012500) (lf 12550643867) (lf 12550643867)) (lf 5973286983) (lf 7315693613) (lf 9150395794262824747036)) (node (node (lf 126455112851618) (lf 7969714090555602108424) (lf 126455112851618) (lf 126455112851618)) (lf 14698586323) (lf 17114587327) (lf 131952938975276))) (node (node (node (lf 92369178402948) (lf 136351925076026) (lf 92369178402948) (lf 92369178402948)) (lf 1482930) (lf 122060489179290) (lf 3375445)) (node (node (lf 7822230218758660702340) (lf 139652607197256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 14161584323) (lf 56631493189671) (lf 8855139800492854706200)) (node (node (lf 87971467575436) (lf 1144050659424665690) (lf 87971467575436) (lf 87971467575436)) (lf 99740291233317385788735498) (lf 7584194641) (lf 8855355975473992138780)) (node (node (lf 335881) (lf 7231790286609372577804) (lf 335881) (lf 335881)) (lf 972894631594852500) (lf 3260681) (lf 9150638997438796218412))) (node (node (node (lf 918828892453707908) (lf 15704342600) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107986125593821334) (lf 12913153249393756520526) (lf 3318163)) (node (node (lf 963870386017198226) (lf 8265096220299510841420) (lf 963870386017198226) (lf 963870386017198226)) (lf 125908377182403) (lf 7584145481) (lf 117657945423896)) (node (node (lf 1297054836503805968) (lf 1144046262451830890) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 112713566560397) (lf 135255098540210) (lf 1144050655263916060)) (node (node (lf 128655344107691) (lf 8191237156723686408214) (lf 128655344107691) (lf 128655344107691)) (lf 122609976533143) (lf 3391773) (lf 131953475846196)))) (node (node (node (node (lf 1597603) (lf 8855464075059188760628) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 66526426865689) (lf 3309873)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 105015911276715) (lf 6913040483) (lf 3359091)) (node (node (lf 119307817394313) (lf 8265105231896812109908) (lf 119307817394313) (lf 119307817394313)) (lf 14362927298) (lf 130857656139946) (lf 1144031963297529880)) (node (node (lf 56628003282983) (lf 972891876976427088) (lf 56628003282983) (lf 56628003282983)) (lf 62128917192777) (lf 991321) (lf 1144031964371271720))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 12148170899) (lf 9150593986187843240088) (lf 3350935)) (node (node (lf 99516339658901) (lf 139651667558472) (lf 99516339658901) (lf 99516339658901)) (lf 174826577117230) (lf 6778560549) (lf 10200743947)) (node (node (lf 120409073885339) (lf 8855473100950141190230) (lf 120409073885339) (lf 120409073885339)) (lf 5436416069) (lf 13503521126143398363182) (lf 116558702215196)) (node (node (lf 2751782949) (lf 7969876220142187741192) (lf 2751782949) (lf 2751782949)) (lf 14430134419) (lf 2089209) (lf 1116987273641525292))) (node (node (node (lf 352267) (lf 1144039662160740410) (lf 352267) (lf 352267)) (lf 1499191) (lf 6241869909) (lf 3490133)) (node (node (lf 47832447000599) (lf 139653009899592) (lf 47832447000599) (lf 47832447000599)) (lf 15235342531) (lf 135805726941383) (lf 92369177608216)) (node (node (lf 1319063) (lf 9150666047623862812768) (lf 1319063) (lf 1319063)) (lf 129207314768067) (lf 132507191877809) (lf 8412670146501176623132)) (node (node (lf 96768366002312) (lf 7969660049559096819724) (lf 96768366002312) (lf 96768366002312)) (lf 52232775721031) (lf 3162383) (lf 1144050656337657900))) (node (node (node (lf 385035) (lf 131955086458956) (lf 385035) (lf 385035)) (lf 8120623157) (lf 140202699612375) (lf 3514795)) (node (node (lf 2214797335) (lf 9150539935839179931724) (lf 2214797335) (lf 2214797335)) (lf 125908377182341) (lf 7584129065) (lf 131951596797976)) (node (node (lf 1335331) (lf 720652914045222924) (lf 1335331) (lf 1335331)) (lf 112713499443340) (lf 958517) (lf 8855247895680004816936)) (node (node (lf 26941055131661) (lf 7969930276531855818784) (lf 26941055131661) (lf 26941055131661)) (lf 9076798001593970114710) (lf 3522845) (lf 1026919677798449204))))))
set_option maxRecDepth 524288 in
private def p16864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b3625580209597196c1e44ac9873a14c41b84ac781960f62562c4ab09520082561c3b708a52b06066825a8beb18bc2fa4abf83de147a55ec4a709892aee35682370c5e0a7255cc6530cdd2ade11b829c956b033412e45fb8ca617ea322c0410c9a19245348a83001606922edc03700e503ee0338645009100a6014803f010a2ad407d85e90bb52ad60a4805a9567084c15e4ab1895a147231dc2130c752abe3228046955b00bc0394aab84c60382554c26701c12a661f080e689bf12d454c44d989b2137c2bb4aa785be0b742bb4a6584ce29942f681a2954b183c551c5e1057d2a8611c82569527129c2614a8d8c7a0afa099c4450265027606980db013a095a53fc2cf062529ae00b805294cf0b4c18f4a1d84ca2a7250bc3ef063d190e00f830485e3069430586130c86193c31f82f1062a101c28846bb87ce039a35cc2cf00cd1ade54985ed15391996332856883d30b4c182418380be07f40c181e885af0b6416b85768d6301140cc8a9c8d5f1ad433e84908d57195435a427981fa2a72138c2710ade09e2354c1a91502019a353c59f05251a961ca8a6a83d3083c0f446a18082299a304c0410c11173602185cc83cf017c0f3469f8426089a28bc21d1519012601e8048808b00f4022404b807a012a023c03d008d013601e804c8a2b168c28b44c18b461452227c5a5089d112e2d2844a862f15ec26041a38082068a099c05d02650c56021831680cf010c18a405b80b6019a189c04306250c6e021831a8633010c18c41a78082069a0d5c0410355069602081a4835301040d440e7807e039a071c03f01c5039601f80e48d3b0e7450b42558afe09521e6c57d07990f2e2be83ca879315f41e4435780c20d5a14cc5a7053111462d28450889b169422646998b4a287214ec5a705390a6e2d3829a878f15f41e346978d4e1a82331c6a70cc51a0635386808d231ac435745f78d6217da314c6a50c5119fe3548a7e8c831aa434846358c8218d2312c6410c4917fe32085fe8cfb19fc33e46718cfe19c2332c67f0cc9197e33f865e8cab19fc32a45fd8cfe17f2347c69d0d1d194e34e86528d071a74341468d8d761a7a345c6bb0d1918fe31f868a8cf318fc33c46678c7e199a33bc6770d311a2633b86888c5b19dc31646758d2e19d2315c6970c55181634b86048c871aac32146078d56181a2d6c6b90b591ad635b85ac8d5f1abc2d646ad8d5a16b2359c6b50b591a8e35985ac8ad31a8c2b4469f8d3e15a254fc29704320af2549c04115252a7604a80e1807e038251ec5a514792a6e16d831e8c2b00cc51841e98c2a07a254cc4b3004118de3548637057d185e34e8616952f129c2914a898426089604682248c1b09843064a658082099c544463b8c760b0224cc499075518f633b863c8c1b0874020860c8c230994308460d852e2994160860d0d4a18e22f9c6a90be503ee04980fb01c117960198052810717940414a958862014a322c6450ba5180e30181788c1318240414a93842e2992328c6470d5619422efc03d0106177c35485d3009200145334a9188560c0a546c05d15192a3e1338610951b02541338a728bc7020c2f185d500912a2e01e80fd01c529fe2ef808294cf299c0d2463b8c76020a0e0c03d038200940224a6b8a7e154c1184611807a29b433b86110346003c0028a6a94db00f42ec85ef14fd182630481a88c7717942f0c6970c75173e0418a6d02f1005600a80830bc2173a327c63f0c9d2a2604a80e083cf0a5c0f34a3d88ba0ecc239844c8c0717ac301466b8d6219aa2f3c5e70105185630a8a3d04492a1e0d88272950b045402b4a798d52185253bc6a50c19175635285d494e700fc0418a7901cd18be35d862e8bbb1aac2ee4a278ad216b4513869e8c1329dc3064185808206122e8c02f006205622e6c6090c2217342e885d30c9a29ca541c5e3010529ce53980488c931a943244a818c2219dc3264185830a069253fc0450006038253eca79010529d653a80828bd71a942f54a7b811a298a53cc5eb14ef1a942f14a758bca28dc070461f8ba2187a539c007062917a635485e894e300fc012808701fa2986022808314c2174a537c6a90c11191635486448bc31aac2f04a6d94c218022f6c5ed0d2e183a535c0e1008a06662f486a90ba500ae129802b033129a62e8861094cf184404185d10bcd29960c281a294c70894041861914c31aa42ef4071806a01c252fc03300a929760c4818b0aed296e078827694b304c40a54a578b060c341f54a518472096224ac5ad092a29443574a55876a10b406683d494a708ec12c465989221964528c6b10cf5293e1da842f149b03041ea46a18d4215a232dc6a70cb5292e338867f0c6519a635d86688cc30fac32b86bb0cc1292615282a7048e07d2310c6a70c41291e2be8405075e0f1a522c017003a0c0a521c2db06c1290616d8364947f28fc4e28333138528fe1a48337138128f6354861894771aa431b4a398642165c18f4a378d2e17b251ac23b04ad28ce2c585a09463047c0294a2d85aa28b2517c2d3064128b61ba83609457112c514c5ad0cd2289e35d86ac944b061c0f94a23840216b430b869d0d6928862ba856d036209da50fc4e31435287622e844c8e931d24158885487770ee41dd80209437061c0dd4a1988ba169423983b30895285e298846706dd28561cd839f120d) (ReplayFast.packedGroup 6 0x1d0422e874297eb0d241a1833714112fce2b982a2911f118c234888e97cb1a8c340c6210d0209545f2831697d30edc5f44be397c622625f8c4ab09892fbe45384f910f92fb614586f897d717044504be987a62bac16a873297cf0a143f04be585ce029c1ec4be388d21d2a5f0cbe10eb2119c3b64be188de11a4483492388020f523aec92308ba118c3ae4923924611a43ad47a784560832397c7a70e5d2dd615a8b748ed311b43b44a0f8732283a5efc41505da0f1a3b4c45f08ca1da25eec3b10ca1289e037820a8f9f06c43e7424f849e289a5edc8a111622f66280887c8de302ac3784bd787ce27825eac6890c991a3613f87aa8b0b08d42c2868c959b132c26282fd15992f4e1208bd18b3209da328c57d0ca12dd6159872a96af11943a1490d8b3603c41fd48f796ae2dd23afc2e10ebd1d4629487508f4f0adc3d347cf8b322dd23a9c7530a6e14d43e247538f9e14e448647518a5a14ac3e1473f910611a439f46878d0e1d4c3a884670eb91d4e234846f11ed1a1e235846508da1d4a342c76308de23fa312c88717561fa22b3c6850d0e189432f856704a92f3e11582088acf159c1e54bcd84fe211a5e5c7e105061de25e4c3c3028a1152577caef07992f1e1208b00978b0b6c1b14bc38aea0a925e0c16705451bae2d184a10a521baa5dfc5930aed2ef61dd83d307aa0b5405c8020977715ac2644bb98b1e16825dbc7f70a0e1f925c5cb8b0e892b4656887e4958f0bec5634bb58af215ec4104ad1855a214a525c2f909950a76525829c90ab0ab442a466b8cd62b425d9c2ad10ad2ec63fb84f50fe52ebe1448794975b17143fc4bab84fe20d241cc27f10712ea62e188b084a70f341e3825307892e9e2e288b0974b0b542614b8f971e1fea5d1c4170836237a5d0c27f10852e7e17384c895ab0ad43a5414f95aa053a5cec39f16052e6e16182749733162c2734611843a184236dc0af015a1b6a460c40b0842230255bc2ad156d2e5e29e892c972b13ec3fb4b9385fa13225c8c5790afa204253ec03f14f92e3e15a874c971b06340fc4b8b82ea1be25c4c7e50fee13f43f84b87913e2e1613f883c9707061c0fc4b81882a105c20188d095770ab42d38aba8beb17d40a6484184fe2102598c08b166118460e2861083ab084c0ea4b0d80822c32532c21d14c929661588a58842f0cec10b4b0989e22c220f3c21903cd1a7e046869e96ff047c02c4b238a4e2c8a57cc46515f12df622a857505512dee1ce849096f315fc2d382ad0d652dde09f8b5a96eb09041394b738ae613aa59ec0fd1679011e0cc804696e315d413b4b6f859e0c525b6c1fd1511173628c854a81f703ec2e64b6b830206fc0d14b698b260ef423f83f896c711fc06d47a9856a0adc3d44b4789fa2d8a4b3c4fd09ee141c4b34a3f968e28fa5b3c7e505161bd25a3c33b168d2d965b188e50a121e5a5b1c50b0a0e1e8a470c4ef09fa13ec475436b91ca0dac4704b618c1e2d7e51b80e496bb060410e81a2822300c404c811101a52d6e1db845494b3118c52c4b59896200825abc18703e92d56084808700892d4e259835b0a392d460f78208969f006c18f4b4d88be0ec41e34b039606125a5a5c3e701c528b61ba8a2d15d60c0a5a4c347069a28225a2c4c3136b15c41ec49b3936226d419489b293570ca44d5421786662d120c2c21703092c4622f8b10968f0d341a78a10968b0cb44de4b43894a13125a0c5710ad60ff259fc4a509912cf610e8a8e96770d7428e4b3984ce087453e4b3780de0e0207dc013000a03ea4d2c3af078d17b608389a481cf06ac2f680e695e317141d54a5795e2095a332c4a509d5191e2c1866514ad06760c086470c9a181c5348689033a069c13f8510966b07640288b33803206d2598c5d70c960cd41898007008d146e28c851b09cd184608186108b9b17340d24b2f859e0cac18940578066015a596c37705aa0d820eac1d5044d0b0611082c0965702540734b29807e179a3afc2e30aed1cce01c83048e270bfc26446eb8d661a3c260466f8d1e19ba36ac6eb0e261b54056875e8e2702a405787128dd71bac39980ab10192c9e1de845315e60ffa1e2c565078a0c5a592c6b30ca60dca355c23f0176096a34ec4670d561a72591c53d09461302590c03700ed2c7e2c284a3144d2c761ce86ae96372c0c24945698ad2197c1e34b19818e097258bc57304ad2c560538158885710ac5714b1386aa112a588c3b107912b2e56586a28ca32bbc1e34357833203820c7c03700e906360c6818f0aed0c6e1c582d1063619441ab4b0f81b60d92586c21d15052c2e061825c820b04140724b098a0213ec474436b89ea13e427888e286d30dac1b489d6955f2abc1894b0793be04144e34b0589c606ea581c67d0d69024e049809513912c0625785990aed2bfe1c984d100cd2bf600c805494fb29f407245fb8bf6053257dc06f02b52be61d7840307912bde05f825881b70ef422a40d581b6005c06a45f78bee19ea57ac3b707a52bce16d8320861301bc10643018602006c1844af18ae61322577c65f0d692bb622e849295d70edc1ea4ae9876e0f62573c59b07fd2b962cd827487af0ed41eb4ae3876a0f52570c35d08b12b7e17c84c895bb166c078827495b707bc1544ad9894e147256bc35d08a52b562fe86b495a712ac2614ad18cf61242567c13f08a9)) (q (ReplayFast.packedGroup 6 0xa1c3804281908a1e4c14087008637112418d49a7827211624b7c0f515cd25461cc891a9243142c43d491f850e1c0a48ac28b123d028605083fc912f0a243c8486d8732225a420cbaf116120e61e18454883b20e420e42a783de210409f8b7d02de0a9a420c86d1081225e1748415141921b60f78a269083129c0f78523174a0d8241cc92117951bd64fa89a7066a27ca1fcc3fd02da0fe206fc86d1062037c37a47cb85661ec2119c2030b921f2c119482589e213ec41247cb8a0213ec43c4799827e1162346c2d306451a06279896e8a07140428184fb0f31128617784a0846708cc4a8444d889a1ab209bc2c7026e0a92250c2ed117908ce2e18203982e080c45084a1182e080c1198241047619be5c287f0894324542508233182e080c5c244a18406305c3f88ac1107108ce60b8897040712841198203048230ac60144a1840608ec3f78233840608cc250866f04822102337c233185622aa250c233040608ec3fa4233945219bc34084a10a52168c1018241047608cc2ba87cb0fda11743468a3d8af62f923e5c681040608ec3e54a2990721a04101824104762e22340cc2b0f7230ac51e8bfb1452128429485a3040608cc2ba857b032e1a04351845d112219be3378202947b080c11d8bcc9287257c27e88dc8faf15c41dc8c008407080c44d87d7040630ac48a8c028caf12bc5ac43c98cae0f223ebc7d704062b043f748f785e60f623ebc2031072226a101c7d7040609fc2808831122a21f2426cbe70dcd1f5e1018b950f971fec2e08bb68407080c61587cb0b3623dc16288b08f9728a41018a4f18562e54336c27d0ff1080e6158ba104062e54336812d18561fe45fd845d0b4a1f5c2bd86ad0cd228f448a89488cdb2ff44584203974228a46158b95179a19b409682028cdb2fec22e85a5088a1f5c2bd866d181a065c3e583b3109919b63eb8565094219b44a14c0d88ba16945fd87d70af61a8c4228c371115080e5ca8ba10552078c5e6845d0b4a30ac5fd87d70f72080c11a8844979b30ac3fc4ba1945230ac6068890972b2b0441c8bd914512e265e687fa8cdf15d43374af78b36296a514c83912a330ac45847d78a6e14a43eb483992a2305c41c8a290fe209fc48a883c9453305c48a823b107a0a1457b86f892a320e460b88979856227a41cc951112e20e42c98a2911ee17045d04a29946a13ec61d483992a20b1461e8a35182e30ec2a98b888fdb20e43f6495198561eb43e6c5c111591eb627e887a8cdb30442bd866d09421f5c4a882b3145119b642682b30f9a19b43d6484d8d461ad42c38671147a2132336c5870cd9225e5ca8c2b113213ec2e08896987717043fb4b95987628d42e08b94987b09fc2808830972b24545ca8ba189f62e8261dcc3b08ca28d42bd8c2b111622ac3dc87f9075e168c29484a105661ad435186710b0e21141208bfd187a04b451e8890987730ac61d4c3d827e0b1c1524c3b910e13ec2e0888491770bbc17688ba95732ae41b74c39887a168261bc2350af6161c1d686808b0f08d42c38696986b10b45714c3385da2402617c39d160530ae61585c50b7e30bc4574c3188661682617c5bf185b13f443e47bb8f761fea514ca29147930ae2df8c171141080e0cb820298530304613c43707a929262df88a08a2b128428a466f827e292456744c18cde13023a9c35506dd1d463a88752954f2a9c1934c2588462322379c2830de519ae22e866b08951136334844c9847032412d46598cb22d32610c03702b11a26344851092f3168c4bc465d87620d5420a82e907320f1c1b786530cb91a661d88698983f006400f8302916722cc23388c2983b0bd42644bab9756221a60dcbfb0ff1106620c88c09703105c20d841f0e1110765c087f88833106420e88dc9833249c21088ca982f04dc262857309562fda441c883084221aa5b3cb6710f52e06490884504f61e4a490c28904fe1e0248fc2890dbd2306391870d082a1c5a203c40717022304490440f8e860a8a203c40f080e305a207c91f124a103c4614407880e106c4664acd85ea2b3260bc8dd080a24e260ac4a90991248649084091191304e060818f02b12066251853d0a2915362a684e6902f206423988168eff0a943bdc16102a91c6e38d85070a121dea38dc77f0a1a200a383c7430549102e212840b08421c1a209c71b0826109c466471b8e12103c38d47cd8f9a28f43e54743848e0924010427d8e8609f44224c118b4a168c4a8427d84fa1c02607c36506fd30365bb813f14912c762338b1c8fbb0b541b147d98fb214b429387dc981711cc3358a188f770acc3dd46638cc614ac29685270f8d245e48b852b0a5a1f2248bc7d70a72245a604c57115bd2a1e2cc8a86980f163c21b85a0980b0ed421683d29807226413f883a98030c7c2754a4982de292258ac437146523de12088f6840715fc35186b30c42185c12a820300c62c525ffc43314652ff612082c505492f762d28bdc922b0904162859511ed0dc61ce806506e11f663ec89768fab01944c146638cc6245429c87d48fb314cc3ec47c5832e0c5a331c5310a661f121f5c3eb0cc619b25f2c2b3032e2f924a5c94b08c21174483494b9296119c482472d85661cb247bc8f705452fee15987b897f3166425885768ed71dac4a584630ed91dae22e84690ed52fde0fa82a88e8709fc14586f28e83) (ReplayFast.packedGroup 6 0x41c07241ab82c227540af821d02c605744e389e11392099c04980e7151a17ba073cb2b15320f744ef8b4f1461002e01f826700162a0c5398a77001e06aa005c0090016039a243c3ab13b90c663078a3704ca03920e6c1cd13990b46109867e859b017c10c8a8283972a6c4ed409182de2f5a006c487139e041c048800d00f602041078213042a03944e889d513c628dc0c385d70396268c16689dd06620b4418c89db099a14640dd8551058a2e0a048cb5f0c950036083800d134602240e585d30bd20392006c1070a1e0e1419880910626003453e450f820e2774166839101ca27842f7816f0c7a0afc4ea42cd88022cbc4eb8033066e0b4418989db059a28b2243c107042209945b08b6a833b143c033402d8852277c30a89d7059e047c33a8385139a317401681cf033a273c0ec8b3500a2294400c81b7099a2cfc033877d0dca19341458688885319d44f689bf138a0c3c0af89c702c6278424389b70be2167c08386670851271633a8385138a0c62547c1cf139927b633a8385137e0c4c4e2c3e30d2926fe3258a37136f058c0b0815f13c227540ae89c70126098c35d471182c6278234ac15f138d19d619a83310652268c4ef861513ad17b6599805489a313444eb8c5d065a2bfc287cbd50a1d11e60768274884f271c5838a8e87ef278c18f832107ba0fdc1fa84cd13c2277c1ca816b13aa088429f86950cea11e424284890756272c2e28ae3022a105a210c5c31105106620c89bf066a283220cc329065e271220bc419082e2e0421384210e210fce1f984e315e60c8400f82df0376148c164855087e7138c5798c1887db0fcc1f68576821f043c4db810313d9043e08785ec98cb221c3a580af0ff11c6636d871895cb30745724c63883e2b9260ccc1918c3138c1924c1989c617042a885230ae6062c0dd80f515c92f0607e80e494e32ce4271801f064d036601c80d88e730e5453845438a863062378cbc105511b6e36d86f10e71317e19f8a10887310e42198482985f131418044c188ce30ba24bc39d092d112e1aa852b0982112a375c57b0dd52d260328372825f0cec5a44015825e00525b9c56f16e531764e684bf13ad316e25284e6936b0be44da8ade911f0f044f94741911e1d0262cc021028a1c1a62bc1ef18ab01cc10544ed89da2a6c28e4c5384ca180a412c48b02f1207e412881d09ea207a628c4fd11911c963b180ad0e6d1c7e38f8724989f0c841ff451f895a151c28f4c4d87de2a6a3e7c2c50f9d312e1db89f284030abc1004c4983d60aa2321c0190c85311e17c83d2972b05a45ca4c45876a310e2cd80f107f900be0178074988300e41e94661934a0ebc3304b1387662c4a5d0c4ad17412dbe10e81a8950306a45408b6e945315b45144c3f83f60a540f946a989aa08743544c3d8a0a25a20e5c025039526b607f8109021a26b261dc09501c530de0c681f285af0b6418241cb839601120c1c9d3139a060c4e8424b803e007412582d68c07180c0704a6380be083c0fe8a6294d7083c1134833830e06d2350ca6b01ed191616d8326833b13540ce806680271914033800d00261a823a6c89b0e0605d43a64099813203da3f3c83304fe1f9a576c47315d930ae2b984c48167109401080b304b13096257831d09d530762ba856f07f5306625684e8982f286c0ed45e3807a178a578c5c715e130461c88b2e85a30e2c1688312976b129c28f4abf895a2afa34ec5310d392dee2338b7a853708dc156829a96eb11b41e64b3989c606da3b4cad50ff10dfe037837e8a2b14a428a475d8ed21d72397cb750e5d2cc62bf8bb4963f168c58f46a584421a92557c041167106760e7819c94eb00fc53a45e784c22d720eac2130bce187c0ea400381fa2cc419a8a37151600440018aae87430e842a18362981b08ac0f040d3807229140694c0b886a0f525fec0f306420ff2390c4c5094a1c825fdc0e904ed2436078890d0aea2b925f3cabd04052f962cc81b118012f7625482f709852f36518815a909b300c3f7466d89961314254830284fb19b413e884c9797117c5ee4bb785fe132a5d7c5730ad609d20efc11d03bd27ce22988b782d21162459c8b308ca11ac45b48c38b3213aa3c0c7431186008209dc02102761c1a3bcc24115ed1bce0fc820a851b1de44f94285851a1e0414286de851b0a34379420183ca0802431c5a70b46218a5d2c45d181521762d285a710b92e8e17b83b907b12e862a1851e924f0ccc4754925924e249423388fe924f1194235890692032404493846b12112e560b782a4972312a460e4839827a20e25c2c2d500412df606683d90aea096258bc27702d609ca48ac57f17211de648a86e7051a1de209ac13502aa057c05246dd852e1b72461c0b902761dfa460c5990827107c2bb440b8816104a382cb17098902de2628573095212ac12d80b70041109611e823f0041107e12182450041105e20b8705084a230a20bc41f082e1c2220cc419118230944924b598d56096c11e80209203119423389008cbb14ac32e4ae7827205ec0aa484190821fea560c59b077e09142bb4937926e2e8c60c437d80de0df255dc0f104e102fe05f825c945315d413948838e0622c414587fa90e315fc55d441b883621ec44384151131106e441841b082e21c249bc8f5126e10544b1472197de22c238fc72108e61c7a4f9c7f90f26))) (q (q (ReplayFast.packedGroup 6 0x1c4e68025008a174c2f481d102ce024404980e284d3268c0ce81b901fa2a3c0c5808704d20114004835684d3086c01e8a8f010e062c3588a61139208840b389d484c7268c1ee8a8f13be042c1f083e313c227640b4816314e227244e589e3010e062c0dc86b084330f7402b89d907ce27840b789d500ce273202bcb4f00a9001e0db8b3913b2001c02b89a306761b820e6c16d02de058c4e381d11395015e02b8b3f18ba1b92003c1b504be03b44e3800707ce27840b7816902c627544e489cb153a07442f781770c7a199c4e94007836a03b44e3825f036e133407285f1146e193c2eb81cd13460cec02580070629073652f8787065a275a02fc9a3139a00940e6805f13aa05840b5816702de272c4e3809313c2021c1f080450332038a02fc9a3039a061c4e881890572017c4e5815d13920aac36e405f830e274410c82b91346073402f89cd004a00f40438a6104c627840b681d1138d098e24486e30722276427183f30b86153a128c15f021a272a085c9df160e042c0af89ca843704244e5815f03af040c4e3419d87260e541c789d913c231344ed40798d4a274a01fc1bd007e05840ce89ca807f06f44ea8221007e00340ec89cb13a615540468263044e18dc30c403f93aa06f44d1803f00ba00040048079139205744e580fd008a174c2f48aaa807f268c08189a313aa07444e5803f037300944e6403f82c627841ca815d0126272411081bd007e2984044808b13a627741318aab0bde28dc31e85d7153e0b0402589d1052a0d3c0c381f313be08ac24c419d82ce05bc4e489e100ba06e44d1807b033a27320dcc39503b2274c10a8555011a2ca430f82268317097c0da8833037227444e6805f0436075c0ce818b1345075e13189d483a3268c0eb89d504c607444f189a3010e273401286b1008a27242e981690bd227845e083dd07ce31844ec41d384f227220e8c9a300f6075c4ea826313aa021c34441cf8aaa089a04ac09500ba098c53a407b934601ec10d822113a227540c3816102d6059c0b789cb138e272404989e101fa273401281d1008a1ac42e9825f0bd206ec5458b4b07ba276409084dd14ce275c2638c5d068e1c2a0cec16102de272c39c89e0831706bc57e40918316138c048418b87ba007c1938091812227620bbc1d9036e01540198b3f0066275c62e89cd003613344e3800d1396076412f80ff039e1b940928797065a2764271831f09ba278c1ee83ef07da03944f082690bde275433b86a4822b022c084882481c3275c16784d0802313540c081a70022183a04bc18109aa069a008c00d1396023c1c280ff12f625f451b86050c5603940708a9d02f205dc14783e907ca004404b848d056a05342fc85ff0d2e16b426784bd0aae0ccc0ce406784c6019c4e78181037e087455281a280cf098c00689cb0572037403389d714be06f40ec89d3035604542b9818b175e096c3d587e103fa065c4e8883d157a07d20d5c08d0426098c07f81fb040e2a240f1861b0c3218742f586291476181454e828f057a05e40bb8251156e11a42fa4115837a098c07f84c5022a20f441884fd0a021a7c149862b0c39045604681bd04c60ae407f80dd036204544e88a25052a090455982750c7217842c786290c3a0a4c34f84f512ce21d208ac04303fa298c3d8830b0f69019e13182b901ba019c5d7810785ce131c19684bf10e5019e1968830801b05844ea806713b2041c00689d718ba0cb4265815f1092039e13189c6801b00b407381d913a6273403389d902c2275430a85e513be04544e3826307c60032083c06713b205840b189e1020e18542f289df1772243419b859f07be2342083c695005a039c4eb806713b20b3c196816313c20e440b089d504be07644e9821307ce0c4c551864a81cf019c4ec8a8f16fe277c19b816113aa039c0af89c704c61e0a073ca8f16fe277c2cf806713b2297c4eb802d04be317407389c7150a09bc00c85a10f462cfc0db40e787c6143c2f8864f18221c42033ca8f02be1c440b089d5138e019c4f1822101ce041c31382630c6d039e4e3806708e2039a033c02d00ce17bc316810715fa2ce2083c02d02c227540ec89d304c6074c4ef81070d4d039e5bf89df07c22dfc016816115fa06dc0da84e50b7a2b943cf406782c227540ae89c90126098c073402d939e1df434a89cf005a06f426a81ab13be18544eb832d059e058c4f0839100ce1934534864b146e09940d3800f0d7506ae01681bd139e0bc44eb834303562764167816113aa058c0af89e1138e0e4413386a885e310044e785e5022a271c132859f05e22774214834913b20b4c190831f1466212c0b08aba85e317942cf89cf022a271c1328af10356276426a833707c623ac42588d116e62bda0d5c1ab139d01461a1859f0a2100b64e7802d13c60164269821f023e04544ef89c7038e167c13281a90c2618fc52f84d313ae0d0c62e8510805b273c01689d30efa070c5bf89df0422135419b8a5f13ae014408a89c707c60994540405183862dfc4ef8a5f13ae0b3c19b84d50422014401189cd18ba0604178402d939e08c42af89dd005a1df60d589d88ceb2bcc4ed41d3842619d44d180890206074c344ca8d14d919d608f8053003619d431c86668ceb17ac33a867f87ba0c7a33acb2b01ca272407f815d13950afe10e82be8ccf084c15f450f87c6) (ReplayFast.packedGroup 6 0x277c02184cd09aa00544ec801b064a03bc0294019800e273c0b589d5043a05944e48005134627340c0860f0bc2182c30381190bca014c130860d18ba006401182bd13a230fc0cd40438c1e18ac30980051346001c4e780430bca03e413086a6808718fc0254015899a135419089d8801f001c007822303b5003e00389cf0422070c00289a314be016402a89d718ba03e400d89cd0302132c3cb832d068627644ef831f02320c841ee89c7099a0c640d24005800e273c0e4800f010e272c0af815d02c2271c4e489d504ce086c03c8a650bde28dc0028a690bae02542668b6e8027157c1d5400f801e001c4e781c9002a276426a833b002608744ea8025020a00f60cc804c802b086c00a402582c205ac4e580fd138d005600a89db000e273c007802503822732012c061000e273c2e985d50bd22c344ea816b02ce271c50e89c8802b0b6c00389cf039200945798a9b1472133400a89d7004e0d1c02485d314de06144e8803d14822c3c1de8143171900f6256851909d1005654d8af306ea0e945e2842b095a30ba007c007139e072403e801513c600944f08391071a27644ed82db001e0d1c57989d706ea0e941d083a6801f00544f1807d004a27841c889d9001e174c1c689db05b60134024810b0046009c4eb8a9b06ea2a441d24025800e273c0b6816f02c6271c01e89d4802b01f40408007139e0e540ce89e102da05bc21389d4801f29bc2f985e90102001c4e78015099a06140d281a913a205fc0078025138e099c4ea816102de272c4f08a8b071a0f740e5402582ca05b44e489e1071a276c16d851903f20d9414a8132802b17a403e8007139e00944ea801513c205b40b189c7007b2cf44e5402582c205ac0b3816f1396271c04989e115160e341ee864513b500561c68674800f005400389cb001a057c0eb89a2800f0054003803d1346076407f89d3138e02340b5816502da27544e489e100ba00944ee8387091615640ea86c90b921b1a012c015000e00f44d180ff138e07644e980f9151e1794029801b004a278c2aa80e107ee2762012c007007a268c00a80f90bca31744eb810d13be03fc4e38165139201740b689e103b205ac4ea89d3011a273401289d900860e44083832d03aa136c4398553157a152a01ec1090029009627183f50649005600380e50bd201144e981d9134600540e6803d004a27544f085d70baa181402889cb010e05e40e88115090a271c4ee8165139201741d5855f13c601ec1ca8a8280a3057c0738078808b01140468089007f272c00689a2802b03942f48015000e05ac0b38105138e024c4ec803f01c6278c0488b04808b03942f480450c3618742ea8605004a268c00689cb139a05e4033805113b1019e242800d139604144ea80f513c2122c03389dd0aa60eaa07ac16d02d2271c0498aaa80cf010c00689cb072212240ea89df0d7e019c08c89c680a3121400380e50c82005407a84cd09c601444f1803f138e05b44f08395042a14fa07ac1bb003e0c82022c04504460784003404581ca17a400a8a8f001a272c4e6804513c603d44e88187143e2764021810513aa2a240fd81f50a32276c030838b05a104160b5816702de271c0498b4b13c1039600a8007151e174c3008619004a268c00681d91396274c4e6808d02f212140728a1b13a203d610781fd04490396547800703b2274c00689cb011a01144f184cd035e138c27089d900a21a7c1148a6b13aa07ec4e8816b02ce05bc0fa851b138e27244f0851313b60f9c18d40518aa61564243404b93ae31740284045842a073a012c007151e2734012809516aa012c4e5833b02be27644e384e3007e278a00ac0151346001c0d8825f151e273401280950ba617a402f8044812b012c1a3833b13ae28bc4ec4045802a27344d1802504be2a3c2f480791396021c0e88b55138e175c07a80ed0c0a18ac0bc86a705261214022407982be05744e38a9d1391017e0b0816b02ce272c0e989c6802b001c0d8825f001a076400a89cb139a271c02f85ef153a03944e483dd02ce0c944ea806713b1017e003803f13c6274c04689cd036206b412f8a8f0c7a187c02f89d503562acc5b689d1052a289202fc9d305920b0c2a785510aa6144c114818303f607ca022c59d0882277a00ac00714a206c412f800d139607644e9808d139a2a3c0b5816504d609bc07a80ed13aa27240a986bd0dce1bdc3688aa70d7e1bec10989d906220c3c53d863b0326065400a4007800e01144d185ed01da0162022c00702be272c08481b9000e057c4e58087007a05b44f08165139205ac4ea8a8f008a174c2ec85d514f2187c02f81b5106605fc4e889cd16da0b340f389d3072a0e1c0fd822d13c6157c4ee405f800e2a3c07686de800f2a3c4e3800713c601e40c5805e80f317b412f800d1396001c4f189c7151e2bf40bb89d3011a08542aa80ff04320394113861f0bdd017e4e38a8f1346086c03c808704d2277c1318105146e175c0dc8044800f271c547805f000e025408189a2812b271c00680ff1395017e00c8055138e268c04a89a3138e05cc07e826913be048c02f4095820601e64e5816113aa058c4f0815d13922a3c0c481b7036a001c266825f13c62a741ca82210bde025433b808900f106264e5816113aa05744e48a8f0312061c4e882ab052e1e12134c9a3151e021c07e826913c6)) (q (ReplayFast.packedGroup 6 0x38c2448698834b0b4c1e941a3864225ba0d0c92f0a5623f20cfc5270a5620220cec6db0e321d94054881283370c845a040d9948a0362028c0510e1e02bc37440ab83361c9405580a91021066e38b86d9015e1bba0ccc57d0afe1fa20cac73f08da2d5a0c9c8fb0a4e23f20c5c7e7110106263f886f9050e1e3206dc3f102ca036a0c3c89f17da1fc20c2c8e712b2108c393404388e60e640214183816a031401040e3856a038a0bfc46517bd05e61ac888e82ef14b4100416b885e31120a9c5971849053e29b8a3c829715f42b4413388d20dc2092c57f0b0d048e2338ac8822b117c32e410f84862fe2086c7ed1121042e06880d500722bd2084c56d16e1011e023841906720cc419589bc808f011c0848345067a2702084ca09069626ea023c0471415041e37e81750e8d04162338496820316342d040fd8afa2b2a07dc4630262113207aca9b06f1039e15b85330d45011e0238a1081cb02bc5ba40e3815e11b40a540e18fee0376421827f1159035e5c488b0815b148c29085710b66114a04fc5471561025e2a7851c812b1634618409380720f4452280d68013002413b409194b217dc576408f877a2b5a046c2ed0101022e0f28ab6811322ec46382eb11f9021e22e840908e61aba041c72b055e1cea040c57d15dd01fe0ab803502a9009e0f2802680fb165c0d88a5b157603c42ba816f07f501ee2918b2d0415002e005896700f6140427c896480f7259c4b484b912ce1a0203cc01f03e5019e56284c680c307bc105405f876a0ee45f2405d81da09045cd405985f60f6202bc01d0036034202ac055015602b439a40558ec202a44074051809a1d6c054880a809b02ac0568730809711cc4a34049809227bc08189b88093042407f89ae808f10641a089c2808b25fc4c0814e80871184295835515722c4a020cad905ae147201fc9ad021d00f62e08720805b10bc57140278a4e2062012c241172a2b3a011c1ef0a45006601084b503e2004200ac0cf14a500461ae8522801f033c12d400d80420eec47b400b86d62c2447088f0800f1924003400994ba06da003c38506521ae2002c51903f1000e122809f04da0a92000c007139e00144ee8011000200244d1800d1396002c4f0816d02de05a44e389d51392024c10e826700ba000c53a83970c05000e00589e102da271c00489a3001a272c00189d901f2040402989df0036285a005c0091346000400289dd001603e40298033067e275a005c00513ba00244d1800d1396122c1c38011000e273c020800b138e05ac0b289d51392087402e85ce801700144ee83870012268c008800313b2001c4e7800f02ce275410e8267001613341928af307ba276c0308a7c801f001c4e78009134627340c089c9000a277400689cb09160e1c00189d904ca28740df85ef0be229a433c81a7099a0c9457983dd13b6112423b4009800200141a689dc800300144ee80010706276c1c389e1000627640048c4d13bd002600389cf000a2774000838713c205bc4ea816d138e099c0b189cb02d2024c008848f0202180a000c00513ba004400a89cb000227540b589c701fe05bc4f0848b02ce024c0038c53139d000600289dd0022003c00089a3001200544e5800313b2001c4e78041043a020c302800b138e05b44f0848b02f203e400c83f500460c7a00cc25113bd002e00389cf000a27740088009043a000c4ec8267001618241ee81bd00ad002600289dd0022000c4ec8007139e018402e807f13b6272416d816502ce271c4ea867f0015000600a89cb000a27740088007139e006402e8001001227240b28167138e275407e80471551006600289dd0022003c00389cf0392177c10e89d502d6059c01289c7139201342e985e91439005600289dd0022001c4e7802d02be05844d189c70c222752008c08b011e00fa007c4cd001e268c00189d9000a277400389cf06420c94579801b05a60b741ee89db06f6014c030836901f203bc4e38aaf13aa059c0b789c908b6278422488b4801f133400189d9000e273c007832115e60b4c4ed89d700c2009c0e285e2801f001c4e7821d0342067c4ea8025007a017a001c007139e000c4e3816b13aa087400289dd02be272c047800f13460cd41c28011038a03ea008c00709aa273a007c007139e010400289dd0006271c0af89cb011e0e140b289c900ba05ac4ea821d150629dc324800f02320044029825f00661a844eb83dd065229fa007c00513ba000c4e3815f139605b44f0848b13be126c007833107be1c2407788cc801f277c0018251138d000e00289dd070a001c4e78041001e272c047800307ce27840b7816913aa2724049821d04ce01745418a7514ee03e407e89a30023001c4e78059139a06f45ae4003800a277400789cb070a023c00189a3000e273c4e681bf04ca0042007c00513ba0e1400389cf005a05740b18161134627244f089d501160f9c28b4005800e273c0e38019000e273c00289c702d627542f389cc800b003c00289a3001a006400389cf01ba099409289cd0302069c00a80238036014a007c019001e274c00289a3000e273c4e685e7030227540b589c704ca068c0d38097043e133400a89d913c6006c192855f152a0eaa00cc005134600344e58007139e183c51b85e10032271c07f8a1d04ca27240b382bf13a9006600289a3000e273c0b589d50032) (ReplayFast.packedGroup 6 0x3c12d8ba305fe109202cc05904b10cc622183f8865b08c4184432b819602e456241c3966e2e141be40558386015438a406780ee232a007c6ab00ce13242b9800e86532e2c44a40598aea01620cdc4a503350c9e1dc88f681f7169c07d40878b4a021a18dc46108950c662bf8584831f063c45241338a7204ca18ac039013907ae1b18c4a80d701ac01d4059847a02ec02c8424835f06bc0f5431390aa1fda188c42504ad07ae0f5819085e30b2c0be817080d301a43d342dd82860b7422b857517290b760a18458831f20fc13f87f282b30f6c0c7815885af226c23288888193095c12e80c908490b462b2831683930724056c705015902de05b84c50ae6308a159c309041a0aae034866c855308ac60b8bce8393072427c82a90fe60aa427c815304fe20fa0a6c12d02990a3e3db82b30fed085e17b823d017504be097821713760cfc4e040fd88da03f20e4c1530391083e32b84e882a7054c16e82aa83430b2423c41538556068405685950362054c14782d683430bc4107419f833e1fd20c9c1930a620682147c4a50cca0b4c600420f8622141c168415385e202b40a9820f076a1294147415385e2054c107c20f15422ec20a9c0ad02a6083c15585c115421c6a178c5c10555083e155820f05bb1704178420f815a129410783b5051f043c26182f7051d083e05682dd02a706c40a98b3f041e00cc0ee431185a214343c842dd8556170414482dc861f12745cf430b8b4625da178c2f109ea141c43a42f190f213e445142dd85a2141c3c842d7967e02b2168c7870a1221e2147c4a505fe0a3a167c0bb16b10b360c18c0a8583058413842bf8b362ff215ec2ff15890abe56684ca85570aa45f7419b8952066a154cb43015903f615a80af01f90a861158b508107020c15882b70f5d0a5e1dd8576852700dc0ad428f87762302145c0ed04e102ee06780ba850f0a1c1ea83d305e6060a143c3b90776060c17d83da84f312c42b884af03060f52083c241020e0a9213acc4107a9071606081c4815b02b42e08bd91141091604d8146815b09d428080ac817702ec010413d848a2fea052c13d014909de29884c084eb227428380ac84df20c4141878682af1f2c3f2406f80de055a110c22100de0562136c07710f909ae03b88e684cf01dc47a404580ca01120f2c1e50a29098e02c802084c316442a385bc82b309840ac422187aa0f6c1dc8305044200dc130424988e61252110c21b06090726418827f0fc90716563800c83831ef40cb8800828b014c0ee405f8ae2017a085c1670ef5041e0b2827481bf09041628adc80ef17042df8076815b21e427d887280ef21cc43c84fb10f501060f78bf3004500d603b8b21006a0f6200ccb211525001e43e85bf0b4621dc55e8006802b232425088e4800f170c00a81c1000e100420383bd0b2611fc5b18b6908a60b6c190854702ce16f2003c1c1003211fc2e080150b8610ec0e085a30016133425685471676268418083a31336267c1c48267132e0884558854115361a4c003899c8033170400585910a8e099c2de40158b7e0064131801500822d9a00cc26d008207041db80ad15d6098c00c84a717461d0c5df85770b12170c220401984c607041db80ad07b20104575801905aa2b0c23e847f0b7e1102020c1c1076e02b41ec826304da037c083804100330c1457081450031010613181c1076e02b41ec826d020e042c06f8aeb086e0bcc16a800b0a8a0102085c591095a151c2bb824704921d0c5c281c505421162083c0df04da07040568aeb086e0edc1ec8263002a0bec01b8061020e22f440288e50f7e065c4c180650e9e04fc609410784c6005406f87e510e60a2413f84f10f0e20c43e7887481bf098c0e080ad076e0f6417f8ba304ce2fc462c40ad8b7e170c08581c9015a07041db826308820f4c01c82d50e86037c09f8b7704d62ef206fc1c1076e02b40e4844107a600e4131810b05aa1d0c0df85a302fa2644083835d17d2129c2bb85950132037c4c4410b839202b40e083b704c6168c561879908b211f40be8145088206fc4c8810b0476005408384df0b6215da083c10711b507260e0826302862d8a056c1c1076e09b41378459038209b40e48263076e09bc13b8577054202b213bc1c104de16c4561426f83820314131835f03061d0c0f88267054509b62d1887684d71c1c15485bb031909a62a38abe84cf098c16288310b7e21ec13f8a350fc90996177886a8383169443741bf838206fa131c5a710a509860ae815a84a31694515422d85e60f4a114c3af01f9089e1d7814a844b11141b0421f81fe26c210ec1f10551086e01c8c20843330dc29142158b822102109c81710350846108850316ca238c28687a0842308444788c3d0f4908465a38b6509fe1e6a014c9e513ee27f401489ea841f2d0c1834201865a317a0fec7e50f0e0a2443d41e787760f620ebc83711160a0c3c541d58ee614ac3ab41d385620ab439b41d18dfe0a2c3fb41cf8b4e219a052c3c30149073645c88f905da242a0e5c47311a5072625984b50305071e342846d08d61d620e2c4b306be14920e1c0550dae02bc37641c187ba102c46e840d0e1906fe205871d11a2108c49c41b98372244429c87d2837314dc29a87c8836b302462341ab88120ecc2398646835314bc293876f15261dd2071c6310c66196c2fe86711622)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a088c4f310f503de1a88a9681071704005400f83d21f2429887da800b00142df8082800b2a840e48005001e17045a1889f115a13f413640c38aaa05da007c0830b7e003a05fc4651131003e04e85c1001d014e2ca81a0801f003c0e4820104ae0c7c02940bb882a0202029c57317261092007c05304ae02fc0074053946a014a04cc16d08a9005605d801480a7014c041caa10009014e12b809904ae08f412e8aa1010603dc0298111023a120460e40999632003a046c5bf0015020e2df82cb04720974061808d0b82170c0e482cb010608e412e80c7038e029c203809914ae245c10b82e70102221a165c5c10b7e170c11c825d018e072455e8099860201dc203843b0746026211cc257001f08e40074245808a27fa11dc4f312b5085e2d385a310c1080645681f3113d07d62b585af0a3907ce27788a483d314e4299891880e301c460741c382ce05bc22a41af8b22151c25684e9144a147a0b8c1710a6614dc44e41718f6e14bc3d941458b4a255a022c701008a1d2a097c3d304ea07a208dc1f50de1034e25881ae819f0d143ed852f0fa503261ea8ae30ada1f5a04cc32f01762832018c5c71161003e11e805301ed00160188a35001e032408d8004805f00bc5e6407989fa01662798970803f13bc43a4005803e2e441a68005003e003c0e488b1095e2e6402c82d307560de200fc01f00f20b7c16984c70699007e03c800f0392007c45840798e0a003c069807904ae15d419f4079800a0b8c04e8b990e0a0d32002c00f000a032200fc2d316fa0c7451980bf0879001600780bf000a007c582801b8036051202cc2db0191001608d800480731acc04086510d060f12002c00f000a02642e580390a92162c2a480c9095e153201cc70500f200e402c8307003e007416c80cf0386004c184407986fe03242598079056d026600280990237171404e4099801e03241ad83590a92172c2c58216800b1c14002800f0132034e55a83008133095c2ba8573013102ce017811f02b5026617280c8800b003c05f8099001e032400f8005179e0e8c02982d5025e21f204cc00f0192026416a887d074a02ca04cc00f01920b545be80d30131040e49a8b97126102ce5fa80b2801f28d400740b3840228341998a0a801f095c2b984c5001d023662a8257047a07e2007c2570ade2f6c2d08257011a0b3c007408d8236003c585810304ba095c11e8bdb0b8e02cc42e8b19047617140538a3308022284444887d09fa1d2404688a88237003c58581030622097412b823d17b602cc12285c505962d4c2a78a330236044c21c81708207003c0f98257047a2c2c19c800f161607cc62a825d04ae15d42b7857316322f6c188810306990b3e11e825d023a03da081ca3317fe047418081dd02062a6c50f851c819b14bc29a8918817702ec0668928847f13f445641f3813a171404e81f304ae15bc2d0423b8eba05e418841f383e6003a10bc4af148215320f9c25d023a086207bc1bb03b902ce0bc80b2819f07cc29140cd85d20bb448840bb85d60bb447f408d8a520232024ca15068101160ba8898807f14bc29a891a801f003c018c5c70139003e018800f00a63034167400f8062095c2ba823b047a097401f80cf0176003c1168338801f00c412e8257047a02ec0298c0d008a1c0c12e800f07a2172c216825702fa08fc07b887d019a0b6c6258483009101160298c0d075500c6022803104b902760e488b0806300c40e48ba7043100c6018809c808b0974038809905e200fc06780a70392095c2ba8425042e1714116804485e3026401f80530b8a09741e884cb014e0bc403881c9070201163a8804485e315840f042178aea085c1e9409980a60862022cbe102fa0112024c049009613f4450403f8132014c606803f059f0c5407fc87d114213f4457403f84ae15d411e825d019e0b3c2b78053047e15cc0be80ff05e203dc01f42f187f20b6c18e809681ff095c11f823b0aea08f412e80cf059e0cf40a385cb085a03dc17840d38b8a110a066c0ff0e0502660be825d04ae28d42ba856f047a033404e803105e6171422180d3013200fa069c5c50662034c0f98ba0807f00fc38142f3819a097404e8031043308bc0f040cd84ae097406682171525033612b825d146a08f405d834b0ae615bc2ba821906b6095c2ba85730ade28d410c8a4304da097417983a501990d3645388a109e621f2178c48305e10d2e1af8c4a867b0d7c4f942b786b6148a022c7df0eee0cf448e82b700890d262d3885e868f0d1c29985310a5e1f0a1a3c3470fa214e448743478a6a14dc3e343458a6614dc4b4434392c6255c23989488207146c172405380a600c412e40ff820603fa069c09d00360c82066c12f147e0f440694059819a01621a0c8f1117a0e7446e421f87360e7c48440ff9366087c07f89ab135106fe0df840b068507660ec8b72865f285448c893310da257a18fc2f514ad011e18f80468397235c0e588de8207040c19786f4843f087c37a432f86820cbc4fc403980720972179c053019e097202cc2f300b10d0e1a1842308121c721a1c723082224e2025c04b12c10cfe2b982e4867b1ca44b181750eed0cee1cc89188097012c4aa400f94ae0f44007431594ae0c5412e433980e61bca19bc9b515be02d40628ac4866b119441d42658b86228212dc2eb04c909661d98318801f) (ReplayFast.packedGroup 6 0x18c5028401087606041ee80f115761de40d389f50572182c3078607146e18ac0158c3b0522020414d885a80eb20a41298932804b054c00680250972018c25c80699772002a031c3a3060201f45198049802a101c01d8a0c804b00340fa81b1004a10cc0344025804a16fc21d4025836212e40a98025000a018c04484ef0091018e200857b0f7601e400388b300c61acc35186830cb60704277806b918e094c40140638af6001c359868300720c5c24f88c480bf096c619404989720732006c00d0b92003402484b90b8e04a40054049801a012425c843504f206c40c8812f118501262e38068801b00342e08043001b003402f8c070b9500ee024895f067623c2006c075007606c4043800d00c608ac0ef81b280c705e4035400d807601d406280b50cae021c0d88599001a08ac0c88be509d6077c0d2400d801a00ec03a80c5016a195c05e808703620294031828b016502f62cc824101a60a5a059cb1502a603342bd83a30362064405e8483068602cc47a82eb141e250a05ec1eb0226070c13840a5962a021c0644075814a170403a40b39206241c3ac8859120a11cc07d40a580ea16fc25c800b02f201d60218074811b054c458407580ea172c21b83d502720a1a03ac4b900d601a421b8c2707720f6c182804f024e057c0954063801a06c401d84b90c8607740278aad060a0eec5e382d3160207640fc8206807700ec2e084b9007616fc031800a80bf12e4046403b8076010e0a98ba68077054c006803b180e01a42cc81b1008604f40878b15028a1dac02f807480d72c542e5403b80d600ea043c22f02d60c740c1406b8b7e05e42e080698972002a01dcc07001a054c5f085cb007601a4088897280d302d406285990362010c32b805f0a86230c4bc8a9b189601d201dc5cb0972054c012800d000a1cbc034808700760ed42178281040100ee397857b007623ac035895a810f2f842bd8ae905ce2c8404386b30d0625cc279849f100a1f143df40878eee20b43ef82b1123901d61a18483000a1cbc2cc81b1027a03e40de825f03ba076c02782230cae2f945e381470fbe20b4076819705be27c450086b713f501a62cc81b1027a07740ed804f0aba083a021c42f00f900360068043018205ec57d4043801a030425c8043086e0882021c4b900861704164800a808700340608a4f000a054c03a894b0592172c11580690412078c16681e103ce0eec1738a4d023e055405e8043010e14d444040438542010a043c12d105a21c442b4043911621ec44088ab0086224203ac0c115cd00360a984b9001a01d42df85c1019d01d625c8153001a009429b80a4804b0d1c2e281b8801b003425c802480d7253c48989410732021a031c1b10b8207d2012cc070b82002c0d881f4801b00946038153000a306c527806b035a00342418343028a018c03a80bd016604e41dd40b381820c9c5278323149a0f6420082e7016502f611d88dc816715ec22e86b30d5e1a0c4168197062e280c24f892680eb293c0e24063980e293c46a84f3038a253a006c4b9045a0032012cc0702a600943ef403b89e623d2012cc0702a600940028c1b00ea04e41dd804f03ba06c402781e1044605144a5857b0d66185c0608005017a00ec0318973040a13cc05940bd81820f3c0ac40b3832e201203ac0c1149e001452683d91852306c4a58343028a01d446e84f3016501d6200857b163605cc0ad80bd00e902ce059895a804b03045758437076e00940028153029e20b411b8866829f03045758437076e00940e78005105a08cc0a7849f016625ca0fbc27303b906b60a980a5814a1f7a0c8c0ed144101ae060804f05f601aa09cc1ad01da0422052c437050e06b4131400d81822ba417d8327083e029400681ad149e07141db82430ad604e40fb8190814b03a40524273823209c209cc13915c1090e06083b7064e0bcc2bb84b7035a070c139423392c6119c48e422f84860b3a116c2dd046507d611781da838b030419385990362017c5f2813d09620712064c1f50b9502ce06081b103ba02cc06441cd84b607320d9c22d0b3206ca166c1ad03b506ce13c8c0103660a1a0d1c16f03450b260d88263818203b4085827082f306c41454129886a08b40bc816101da06c45e88129009e107a0bcc1b1150e28a412182cc821f0edc0bc810f0306098a145c2c905150c1e12181ad162d0bce1ae83b7134d0bc61ad802085cb05dc2e542dd86ba0b72171c5a7055a1a4216ac2d502750b7e2bd8537032e288a030c1ef00c201b4149c2930e861bc216cc49f06310b560f8840e859f06b457b42cb82a619ba15fc2ef079507d62ca8547036207d203bc077117d0ade3f5827f106d0ac60cb87d481f70ecc07d429389660ada116c3b904590a162df8176847b14c458e41ab8b4a06aa07dc2b101f5038e05780e283ab08f40ea41d18a0e074205ec0bd052509d63c782890fe5034621780d080a3225c3fb404d879a2d3402680510da507ae6258af505aa07aa068c3b502d60c8417b83d280af0ed4571827500ae0afc06840b3823a02ca140ca2f188505b60b68b5a84bb07c43c0425786562d1211ec5270a621d5203dc1ef00f502861df80a08473315c01b80608143164c0508bbe808f011c03b4201885e0f5a0fac4ad09d907a61ae81f4838f0a1414041778b8205dc0d0c1c9115905de0e480051242)) (q (ReplayFast.packedGroup 6 0x13c5a1802f0b1e132c55e85bf17e2131460385a1003e19b401b805d0de5007e200849d05ce0abc034896110560c2c49a894711e625c4232830d003e160c330823708e2012c5e4886480d3229c27b887c80cf1694124405780160992027c00b0052054c44f402f805e01362e38420807311cc18d402f809a07240178b4300372d9c00d88ac805f013401c858f0996013c2628c2b0b4215c4049843d026a00ba014c5bf005100e601c804d000e07240be83a300ae11040df803b0489015e2c784cb157a0c1c2ed86f30586041a01cc04d009e11045b381b503a200e2027c58f0996168417c843c809b002c01485bf030d001e0a980068063171c4204007800e170c018800680271694239823c800f054c009800710f501163c682890fe1004e0a980128073105c2218044802700e42e08012808b05f405580d5008a27a2009c007002622b201cc007116100ce0da83370881004e0a9800700262d0c003801b89ee2292009c00b113d001e2df85c500522d0c00388df12c213dc4ae4007803600a46038b430b8a001c23280330026232a019c4651269004e23284f71259001e2e2803311e6006c0148c07006600e400381570b1e16842008b43012a23b446587c1100e234c1d785330b0619441878012807315f42bf87fc8067006c01480951686163c2d08c070b8a00cc01c804d051e100449a8947105625c455e8583061625dc2518012809b15f42bf880e806700a45a184f7114d006e2df801b009d00be15e8256803717140148b430036005c2628ac5099600cc10c4017802e007407983bf0346318a00dc5c5003600a4017858f187100be2c785a100ae095c17f82f9012600bc10c40298016228200dc01b1686226c00d802904822fc426284a7023500a600d802900732af43ec40298e9a006c5dc8029085a065406a84010e5e05f42c7803901b62c9c23884930cfa013435a819d130d013655e804c8073006c5dc8029085a1004397817d157a00e4026c5490afa040c4ca403990ba065435a865f032a132c173804d111100a600d8bb90e5e00a421e8bdd00ae129c01c866305f201c44da4029977210f45dc840100ae129c43180390e821d34241817d005215fc109899280532c6c014804a807315c401c81c3175d015e5dc806b098500a613b8b9d149621a200dc72f0b1e002c0b88189112a015c0d8802904822f4c00d8241060e05945fb4029801628cc200889500ee0ca41a48029085a01a403e402980160d240c48a330802225403b832902fa00a4241806713262c6a02bc00b00ee05c4194872f02fa01e4043805700d2035436a898700e9021e120800b00ee0ca40be858f154e021c044800b00e902264c68007114e0c3449e40878afe262c40e8815061a1ffa03ec873173a227202bc42d00ad01e60b8800b06920ca439788230afe01dc03ac18500e901de234874480eb25ac5ce826a80e70bd417e841e80d7163c17f83cf05ee104a034c57d0afe2032033c2130e3e1dc4054877110be25644a68727127a05d4048404982ee22c2005c049001605dc046400b80ce012400584b90b820842033c04900162102031c7a90e59017e2df804e80b316fc43e404f8f2a247c3fd40498b7e002c024850510f901262df879480870ab43fc401b836228cc00d84ad07da230a01fc0cb04360f62014c1b10052059404c858f0aea2c5a01cc16502d900a60d882710212070a005c00b0b7e002c2e28c2d115d006e0d884ad00362f92005c0290b82002c0028882805702fc4434029800a002c5b38153047d009641484ef104d007e20280688017002c2e181530062002a00ac1d30fc60ad439e400d87460c0421d80488017002c2e08043001700940058015001a00fc02c82ed003d004e1d7824f0451002e0058599036204f40128bff0025009600a800d02a612e444382ed04cd00560128039002a00940058029005613bc27e88748057163c0d8804e802b009400584b900c600ac005802500be018c01f80670a5e15ec232801509de1ad432f806b075e13f4467406b88ca05fc1e38403119d00fe012800b00c600fa034c3af0b06052a033c4ef09fa2362031c58f03622ffc027c13d0027076c0ee804f0cae083c60084eb00260b4c07a405f801a009402cc5bf111100960a987ad1159005627e8006801700340058015097216fc02f802505de01da012c4b900cd005600584b9004a005413684fd005300a401fc5bf00b221e201cc433177100a600281b1146600e427e802915a100e60d88005062600a65e9811903b900962df803e802b002c2df800b097200340128015120200a4015c43300d100a61d184b9060200a40158007043e2662015c0050af612e435986a309de1a0c32d806909fa10044628253100100a61d184b9060200a4003899912a22582014c0050af612e435986a30d06196c014806909e61004035402991d224fc523892a802b12e41808bff146606c40fd825f03ee0774027811d023e0464510816f0386042c0398029009613f40e5400b874612e40068301000a054c00a803b001606c401c802b0ef20c4c27e8ad0807310ec2038a0c805712e40068153002a0c041d1803b13322494066857b0d46196c359868300160014031802b080200e462880748057054c06684b9001a005418083a300762664492857b0d5a18bc01281fb01f206f412f84cd0362) (ReplayFast.packedGroup 6 0x1db2078c1c90ff103be0e4884481db07243dc40e983922472070c1c9105d037e0e4885a81b7072442740d983921d2a06bc1c90eed03560e4879c81a707243b340d183921d8a066c1c91155032e41c807481930edc03a408f811e01d2063c45300e903165ad807480f7093403d40c1880a00f2035c06b12d902f608a803c815b2d8c03a406b850a01aa03ec88d0b7e01f40254049815a012204dc2eb007902661cd803c80eb026404d8074810f0bbc1688086816b0bb401e40ab848e0872048c3c7014900be2e1802e80db0a14036402f839202ac01585890b2202d4017809103d2030406280bd018e03242c48593111616242c880550946168c11a85810ad6089c17384c9113d032602a84f711dd031e06285890b2207ca05ec0c50b12164405e8054818b16243e64091812203062c48595108902fe05783c8812317042c48593001a16242c88055012224cc05ec4f71191024604880bd177602ac01583af016a08d42c4859100aa16542c98581017e052c346843b074600ec60f8a110376135c50340bf8156164c2c4843b074600ec4cf40bd8ad62e7a04ac2e9007902462c985890b2201542b585c1128a13bc262893a805f00bc01e85890b2602d42c88055050a24542ca84f70b8225d44af884f128a254c2518235035500be2c4859100aa02ac2c9802f08760c942e0894512a621e44af830d0ad611cc0488351012a284a017c5890b2200ba05cc4fd007902d62c482850ff102ce142806e8157164c2c484068153170c0374037800200dc5a182a8814b222400d8789000a16fc027405d850a013a020c04114f5014e231862f0cd204c40298ab68037029402e82830036248445640a58b7e006c01e850b115d006e02e828300362eb402e85c50506012202ec0a5050a0172052c01b00021f8200dc01b0b7e09ec02e401b837a006c13d80010512214204dc285112502662df8892812b16e428e401b850a16fc00d40418082000404a86c50d860a0c00286c0812b0104000827f0d8902462398a190766160c186840907d5010602086cc80ef13dc01e40418b7e1b3a003c04102ce001a036c5c100b100b6048802d0012031c03d402d805a0022035c2cb00ee2082018ca4f0012301461a8001076a163421683f905a602e452a806d007e0084046818d144e01ac5a1803080db0ed40b28095019602e40a88093085a163460283fd05a601b40104095986a024a048c5bf0121024e527800881230024077842f0b260ed424083fa811b00843a18c488113169412c407d800a01f2043c46b057d01ce237807280e31184038407d8002075a03dc00101ad01e60008c0280ef00045c3407580020432039c539169101c6295875280df0004426406d831a082a035c24b0e65018e1d1898480bf00040c5405d8002211a00bc42d0201002600b800880b3000407040578b8600aa012c81f0049013645b848280570b5c2e0805900ae013413f85bf005501662df82e480af000419a8834809b1fa423287ee8017002c57d806f01360aba005cabd02f6002c026800506590136026800b00ae2e44157836502c620e202bc3ab06f90156000818f02ee25ca029c1e301ee1142028c57f05c5005e0028016809f0004312404b80020adc4454025804a208201cc3b30071011603187a90e6d00f601e87e500b20004418827f10f500f6000800504de016443d4011894e0a9c0f78a9300f6004411c4031876a10b42c68c0505ee0c841fc40238002170406b401b8002107200bc001038d002e2e2803c8013000413e400795b615cc0114003894e07bc5c9829280032a8400185c3000200c4001c0031686000c0008007002e00f40fe84f70015001e00085c50462001c001801b0b1e168421b82b3001100de2e28214801300242e0800100121714420400980122fc4001402988e208f2004c0031686002200fc5790051005e13a88a48013000400d8009036e0a2c2e5400b80a222b2004c0030996163c2d080010006006c004800b01b2005c00f8a5f0241007e076801a802f045c0db82c08017001c00080030036163c005801f182a005a00fc06d04620832005c2f505fa005a004c00b003e2edc5ee8021083e03a400485950b95007e21b8c2707a60bdc0c1401b8002017c1464017804206dc09e400b8ae21c4c1dd40038002002c0228a49113d000600085c5007a002c5f580018002000c00b801b086203c40cd84c480370134000401780ae00060a980070006007c5a18001012a08bc0688017003600dc2e580df05561bca01bc22f012a172c06f86f303f2315401b84ca80372af400f40178996025403980530b9500060038003003e005c5a1801b0b36132c55e85bf17e2131461585a105ce12a4200842d01260c0c01b86f30002056c0ae877e8003226c0be83a3171e013c0c9819f03aa02bc000804b0e9a279a025c36d009621fa027c19902fa1a1c1d1804f00aa1d344c740558e9a2c0a027c6870096015418580811109012e1ce839f10d100a62bf87f8802f000c00f8b43002e0aba00fc00b0052227a001c04b003e001c26284ab099608ac10680370952008455e81db179e2e0c0018baf0b8a0b14390404b80162fac00fc1c9003e171c5d4404380862ecc3f1402f914a13dc43d401f803e0724456804f0392007c5a188a5003e00bc02781c9009613142b98052809713dc47a401f800e))) (q (q (ReplayFast.packedGroup 6 0x1a6c009855b00ee02e429d805500d6164425284e715362b640668019002e2a6c0648141018d004e01c828500220a5402180350b4e020c233857f0d5a18bc5bc8653004a005c0368001009600f40098277047a03242388475020603bc06380c506a204b4091829b10e207fc15d801a804b0a140788011050a245401c8295008600d4242802b00da170401d8029019a017c02785a70d5a18bc351865b0d66194c012813f012a09dc11e808101ca1a741b989a50ca2021423880b106a20d4c23d83ad0ce604d42ee812d0116016a014cabd00da007e05c806a8033129414a80430b4e1acc32984c905ce02640384011850a170c037806d003200c42e180fb00720a14008800d008a044c00f86b50cbe19542fe808300921704076804b01b201940998351006e0324014814d027100de027810f15f100a608986b50cfa029c01440318062036400680fa806300041428011020e03ec0248019007200d400f803700da00fc07684630d6a195435180f500fa03bc03980310766049425d806a807f0e7407a401f850a007a01ac285015100c655e81470265006607d828501e2170c142806f001a036400880ed0022020c006801900d601942d285c30ac617040d0805d073a032401a80628033020c03285c3001a00442d180cd0b8200640d0839d00c500a601480408023004407d80cd007e005c142806d0062012a033c5c300f100c614280f10062042c2bf80390226168c359868f01ea019c2e180c900de02241a880c708e200f411e40898b461a7459182e700aa2cfc04d406780620a14078810b0afe044c2d186b50ce2005c1aa85c3011100a608986b50caa029c064814307b21004173803b164a0dbc0a4835101e600a40634041873a04140208066807f0004018828501e2042c01c80cd0b4602342e180830166024c1a88bab0afe170401f81a08127168c01885c301660a14078810b0afe044c35a865f0126046406c4093850a03c45d58af900fa021c06a80c6811b170c01c8083006202cc14280f1021600940274083850a017a008c0fb04d2004404140398b820a1401c40678192248a024c00d009101761268045022603b408780a5032e0bbc12a85670c46197c0334049805a01242e0807a80930684000809d01de03b4016823501b2005c02e85330b86093402280490b4a024c03fc41b01f90126126853300de005c02e80af0afe044c04380d5015a031c09683510092017c04780cd0b461ab4351868b0c422c8c12a8055032e01d65a1806a809301942fd8132805b01240784017802e00b202cc20b06ee148a023c0430062043201fc0950d3900e602c853100bd009604a808c801b027401885c10b86080c01c800d024202ac056800f004a04bc03a821b00fe17441d4817b152610fc0234025824204f409c85b71785003e08f81290271003601885c30406170400680cf001e00942da85b7176a00fc56c40258b86080c2538025054607c405e84c8804b091c01280bd85ea0bf409d40258b862a4c101400d806200041428039122a170c015800d012602f41018abd004902f601882850219022607c8a1900f900962d286ad00aa0a14035802505b203ba01fc039005e00342e085cd058e16f2006c5c3007200ac1428915005e00c410185c10a3e027c0868351007e033c006809304a211c40448261053e1d7a044c0310072003404982850b86080c08685c1007e033c48a802b013e0d440448743026d024e1d8805c8113169435a867104a21144238812d04c2058403f400d8062170c10185c1007e027c01c8121025e02b4006407585aa00842db80ca807f00c42e18be6807300c42e182030b820a1401c803f0a3e164404f854700ea316c16d8a9b04ba08941da8ac680eb00c40868b3101e200c40678351040600e403c85a508ba1ad43388a19012601f201fc03101da170c01b8001007e01ac0188be6807f0154018820300720a1408685c10a6e024c01f845d00f100fe24f857f0b4a13bc35680db0112040201cc121019204e4055803f02521e0201bc28501e100c604e85c1006201ac05c81a0806302741538a35006e03342e18075001601bc02c805f16860154251853d017a00e4027803100f9023609f8bca80eb0a9c005812100ea16dc15285750ae604e43ee84c880eb048409e80cb00ea15c4170808d0436132209ec1210279052e2e28022828f0d5406640c1818208a205ac0b500d5051603580b9004608440028058828703241ea409b813601aa0a0c0c908e22dec200816907a61f7409c403d881200f209fc415007901d622a8074827b115c03a413988b201d209ac45b00e904be1ae80748257050c03a412986be01d2093c14100e9048609f8074823f0f0403a411d878601d2043c3bd00e9019e29a808680831174033401b80360102012c5c10049046e1cf803c823302bc126804e81772a4c17380bb0079044e08981178b860272070c237046a038206ac47f00e902de00d80d4804701240114037816e00da035c1c900d501560e4805480870724021400d83920032022c1c9008900560e480148077072401d41158392085a007c1c9001d044e0e48be2819f07240674111839206a2087c1c918c904360e48c1a8217072456a410983921da2083c1c90f51040e0e486ca820307244a240fb8392215a07cc1c9113103de0e488fe81eb072444040f38392) (ReplayFast.packedGroup 5 0x9340878007013a03b42bf800101de08d400480e70c4209540cb806b017600d2004c0110b4a04bc04f800a800f003400485a50b4e027407d8011025e001a004c02d049a001408780a5021615fc006811300061ad432f809d0022018400483cb05ce2a4c05a400d813a033400682850006168c00281130212043c052800f00fa004c1d8812b0159004e142800501e2170c00180d900fe0292007c0cd0b460302006c285122a000c2d180050226042435a865f01e2043c05280fb046e0004077800907962c7c1738055167e02d2004c28501e2029400283af0762004c03e40058002003404e802d004603740088009000a03b2004c003005a03ec02b8009019a07ec0d7800b80ee0152004c57f049a011c2d386b30c2e1ab4345800901da009c02a8075032e030c0f2400980220016005801e800702740368005090a0094203852f00d6149c0668019005200542538b93000600c40104003877e0094200802b005e14bc0358527019a0064014801b01e2002407583fb08e2000c2538ac101c2028400e800b000a005400785a90b5604fc19080d101be027c28f813106a2078c14e844e80570014015802480630bd4549402b890a24da007c4a7172604bc0078b91024e0082014c025000a14c409f80f6804b14c4012803901d1009600c8005090a14bc0358527019a129c2a98b93002a00940978ad9001e2e44010811d0146031c2bb85b3009a165c04b40258a5e01ac29380cd0032000c07d852f00d6149c066801b01e2001401286310052196c297806b0032002c068802b169900a609880e301490096052852f00d6149c06684a700322e4c002801500620bc41ad802500522e9400d80f1001616a41d8866b08e200ec0f1803700a602fa01bc0d301ae0efc01780090a3e00da01dc2370b560a6455b82b90262034c06b83bf005e0024130803781d6313a018c52f00d6149c0668019003603c400584a70a46078c55b813101b100a6012852f00d6149c0668019003603c40058005094e16a41a8852303c600a43198ab702621124068865900570b9c08840298a4e0334297806b004a00142d4865f0cfa12442238a9305ce0242012c11b0009006629980ec800b14bc0358527019a14c400c80f1000a02dc00dc4a717262e44188401980ce01ea00ac4a715a607b402c400f801e04e408e8020802715fc0898285002a00bc00885c101aa021c00980ad018e033408a816507fe2bcc07d80190c6a16b429381a0803303540088087018e0d44056812d0026033414d82b90b7a14ec26c86eb185601aa009c0d5011d004614280f1006a01b4041839d08ce009400b8285002200e42bf80510cf6)) (q (ReplayFast.packedGroup 1 0xc5a180fe800716fc000c001022e03e2000c485028a000400b8003006603d2001c36700220272000c023034200140898003001a00b408580a501b2) (ReplayFast.packedGroup 0 0x10b7e052c45780690296)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16864 : (runProg 6 (evenMask 217) (s16864,get4 s16864 0) p16864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h52 h63 h64 h79 h82 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s16864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5358 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1098,(R Z7498 u82 82),Z1098,Z1098⟩,Z2242,Z3469⟩,⟨⟨(R u7 Z316 7),(R (R Z5606 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1402 28),(R u79 Z2446 79),Z3778⟩,⟨⟨Z553,(R Z5716 u63 63),Z553,Z553⟩,(R Z1759 u100 100),(R u52 Z2680 52),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6043,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1976 u110 110) u118 118),Z3018,(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5406,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1149 7),Z2259,Z3566⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5642 u32 32) u63 63) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1490,(R u57 Z2512 57),Z3837⟩,⟨⟨(R Z593 u92 92),Z5759,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z2769 u118 118) u125 125),(R Z4882 u63 63)⟩,⟨⟨Z935,Z6699,Z935,Z935⟩,Z2070,(R (R (R Z3121 u92 92) u116 116) u122 122),Z5180⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5439 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1274 121),(R Z2293 u100 100),Z3620⟩,⟨⟨Z479,(R Z5663 u100 100),Z479,Z479⟩,(R (R Z1579 u15 15) u63 63),Z2585,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u79 Z638 79),Z5809,(R u79 Z638 79),(R u79 Z638 79)⟩,Z1831,(R Z2851 u63 63),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z973,Z6864,Z973,Z973⟩,(R u121 Z2126 121),(R u128 (R u126 Z3292 126) 128),(R (R Z5257 u63 63) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u28 Z1346 28),(R u62 Z2356 62),Z3716⟩,⟨⟨(R Z514 u15 15),(R Z5693 u100 100),(R Z514 u15 15),(R Z514 u15 15)⟩,(R u65 Z1703 65),Z2657,(R Z4756 u100 100)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5851 u63 63),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R (R Z1919 u69 69) u103 103),(R u128 Z2924 128),Z5018⟩,⟨⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z6898,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,Z2196,Z3384,(R (R Z5314 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5370,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7798,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2247,Z3498⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5616 u32 32) u63 63) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1409 28),Z2461,Z3799⟩,⟨⟨(R u28 Z563 28),(R Z5737 u63 63),(R u28 Z563 28),(R u28 Z563 28)⟩,(R Z1764 u100 100),(R u52 Z2684 52),(R Z4842 u100 100)⟩,⟨⟨(R u65 Z851 65),Z6219,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1987 7),(R u121 Z3045 121),(R (R Z5117 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5415,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1208 u32 32),Z2267,Z3583⟩,⟨⟨Z452,(R (R Z5647 u32 32) u96 96),Z452,Z452⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2541 121),Z3866⟩,⟨⟨(R Z597 u92 92),Z5777,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1819,(R u62 Z2777 62),(R Z4903 u63 63)⟩,⟨⟨Z942,Z6757,Z942,Z942⟩,(R (R Z2080 u72 72) u103 103),(R u62 Z3191 62),Z5206⟩⟩,⟨⟨⟨Z164,(R Z5448 u100 100),Z164,Z164⟩,(R u121 Z1280 121),Z2310,Z3645⟩,⟨⟨Z483,(R Z5670 u100 100),Z483,Z483⟩,(R u79 Z1598 79),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨Z663,(R Z5816 u63 63),Z663,Z663⟩,(R u52 Z1835 52),(R Z2872 u103 103),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u52 Z980 52),Z6885,(R u52 Z980 52),(R u52 Z980 52)⟩,Z2159,(R u128 (R u126 Z3304 126) 128),Z5266⟩⟩,⟨⟨⟨Z290,(R (R (R Z5587 u32 32) u96 96) u100 100),Z290,Z290⟩,Z1378,(R u62 Z2364 62),Z3733⟩,⟨⟨Z522,(R Z5699 u100 100),Z522,Z522⟩,Z1723,(R Z2661 u116 116),Z4791⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5860,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,Z1925,(R u57 Z2948 57),Z5029⟩,⟨⟨Z1046,Z7078,Z1046,Z1046⟩,Z2209,Z3422,(R (R Z5342 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5380,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z7823,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2251,Z3505⟩,⟨⟨(R u7 Z344 7),(R (R Z5630 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1418 28),(R Z2475 u64 64),Z3818⟩,⟨⟨Z574,Z5741,Z574,Z574⟩,Z1782,(R u52 Z2690 52),Z4861⟩,⟨⟨(R Z859 u82 82),Z6335,(R Z859 u82 82),(R Z859 u82 82)⟩,(R u7 Z1995 7),(R u121 Z3055 121),(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1233 u72 72) u87 87) u96 96),Z2275,Z3593⟩,⟨⟨Z460,(R (R (R Z5652 u32 32) u63 63) u96 96),Z460,Z460⟩,(R u62 Z1510 62),(R u121 Z2548 121),Z3875⟩,⟨⟨Z609,(R Z5785 u63 63),Z609,Z609⟩,Z1823,(R u62 Z2786 62),Z4944⟩,⟨⟨Z952,Z6785,Z952,Z952⟩,(R u57 Z2089 57),(R u128 Z3243 128),(R (R (R Z5235 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z5508 u63 63),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R u28 Z1299 28),Z2320,Z3663⟩,⟨⟨Z487,(R Z5678 u100 100),Z487,Z487⟩,(R u1 Z1672 1),(R u52 Z2619 52),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z683,Z5833,Z683,Z683⟩,Z1871,(R (R Z2877 u87 87) u103 103),Z5002⟩,⟨⟨(R u52 Z986 52),Z6889,(R u52 Z986 52),(R u52 Z986 52)⟩,Z2177,Z3326,Z5300⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R Z1388 u92 92),Z2401,Z3739⟩,⟨⟨Z529,(R Z5705 u100 100),Z529,Z529⟩,Z1736,(R u52 Z2668 52),(R Z4798 u63 63)⟩,⟨⟨(R u79 Z754 79),(R Z5867 u63 63),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1948,(R u121 Z2961 121),(R Z5046 u63 63)⟩,⟨⟨Z1067,(R Z7212 u82 82),Z1067,Z1067⟩,Z2222,Z3430,(R (R Z5346 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5396 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1143 7),Z2255,Z3545⟩,⟨⟨(R u65 Z415 65),(R (R Z5636 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1469,Z2498,Z3824⟩,⟨⟨Z581,Z5750,Z581,Z581⟩,Z1790,Z2761,(R Z4867 u63 63)⟩,⟨⟨Z885,Z6611,Z885,Z885⟩,Z2041,(R u121 Z3059 121),(R Z5135 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5435 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1265 121),Z2287,Z3609⟩,⟨⟨Z473,(R Z5658 u100 100),Z473,Z473⟩,Z1553,Z2560,Z3879⟩,⟨⟨(R u79 Z629 79),Z5800,(R u79 Z629 79),(R u79 Z629 79)⟩,Z1827,(R u62 Z2792 62),(R Z4951 u63 63)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6790,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,(R u121 Z2117 121),Z3254,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z5540,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2346 u110 110) u125 125),Z3708⟩,⟨⟨Z491,(R Z5688 u100 100),Z491,Z491⟩,(R u65 Z1695 65),Z2651,Z4749⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5842 u63 63),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1902,(R u52 Z2897 52),Z5010⟩,⟨⟨Z1002,Z6894,Z1002,Z1002⟩,(R (R Z2187 u110 110) u122 122),Z3357,(R Z5309 u63 63)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1392 u92 92),(R (R Z2426 u15 15) u63 63),Z3757⟩,⟨⟨Z546,Z5712,Z546,Z546⟩,Z1755,(R u52 Z2674 52),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5871 u63 63),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R (R Z1971 u110 110) u118 118),(R u62 (R u57 Z2966 57) 62),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z7273,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2236,Z3454,(R (R Z5350 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5360 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,(R Z7549 u82 82),Z1101,Z1101⟩,Z2243,Z3471⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5610 u32 32) u96 96),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R u28 Z1403 28),(R Z2448 u103 103),Z3780⟩,⟨⟨(R u28 Z554 28),Z5723,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1760 u100 100),(R u52 Z2681 52),(R (R (R Z4837 u32 32) u63 63) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z6047 u82 82),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1981 7),(R u57 Z3032 57),(R Z5090 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5407 u63 63),Z35,Z35⟩,Z1182,Z2260,Z3569⟩,⟨⟨(R u65 Z430 65),(R (R Z5644 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z2518 57),Z3840⟩,⟨⟨Z594,Z5761,Z594,Z594⟩,(R (R Z1815 u67 67) u100 100),(R (R Z2770 u118 118) u125 125),Z4887⟩,⟨⟨Z938,Z6713,Z938,Z938⟩,(R (R Z2077 u100 100) u103 103),(R u62 (R u57 Z3129 57) 62),Z5181⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5440 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1276 121),(R Z2294 u100 100),Z3633⟩,⟨⟨Z480,(R Z5665 u100 100),Z480,Z480⟩,(R u79 Z1591 79),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u79 Z641 79),Z5812,(R u79 Z641 79),(R u79 Z641 79)⟩,(R u52 Z1832 52),Z2852,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R u52 Z977 52),Z6865,(R u52 Z977 52),(R u52 Z977 52)⟩,(R u121 Z2128 121),(R u128 (R u126 Z3293 126) 128),Z5262⟩⟩,⟨⟨⟨Z247,(R Z5583 u63 63),Z247,Z247⟩,(R u28 Z1347 28),(R u62 Z2358 62),Z3719⟩,⟨⟨(R Z515 u15 15),(R Z5695 u100 100),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u65 Z1704 65),Z2658,Z4761⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5852 u63 63),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R (R Z1920 u69 69) u103 103),(R u57 Z2944 57),Z5019⟩,⟨⟨Z1023,Z6900,Z1023,Z1023⟩,Z2198,Z3385,Z5338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5374,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z7799,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2248,Z3500⟩,⟨⟨(R u7 Z341 7),(R (R Z5623 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1410 28),Z2463,Z3800⟩,⟨⟨Z564,Z5738,Z564,Z564⟩,Z1771,(R u52 Z2685 52),(R Z4843 u100 100)⟩,⟨⟨(R u65 Z853 65),Z6321,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1990 7),(R u121 Z3046 121),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5416 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1221,Z2269,Z3585⟩,⟨⟨Z453,(R (R Z5648 u32 32) u96 96),Z453,Z453⟩,(R Z1499 u125 125),(R u121 Z2542 121),Z3868⟩,⟨⟨(R Z598 u92 92),Z5780,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1820,(R u62 Z2780 62),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z943,Z6759,Z943,Z943⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),(R u62 Z3192 62),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨Z165,(R Z5452 u100 100),Z165,Z165⟩,Z1282,Z2316,Z3647⟩,⟨⟨Z484,(R (R Z5671 u63 63) u100 100),Z484,Z484⟩,(R (R Z1601 u87 87) u96 96),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z675,Z5821,Z675,Z675⟩,Z1836,(R (R Z2874 u87 87) u103 103),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z982,Z6886,Z982,Z982⟩,Z2161,(R u128 (R Z3315 u96 96) 128),Z5283⟩⟩,⟨⟨⟨Z291,(R (R (R Z5588 u32 32) u96 96) u100 100),Z291,Z291⟩,Z1381,(R u62 Z2365 62),Z3735⟩,⟨⟨Z523,(R Z5700 u100 100),Z523,Z523⟩,Z1724,(R Z2663 u116 116),Z4793⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5861 u63 63),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,Z1928,(R u121 Z2955 121),Z5034⟩,⟨⟨Z1054,Z7149,Z1054,Z1054⟩,Z2210,Z3425,(R (R Z5343 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5381 u63 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z7827,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2252,Z3506⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5631 u32 32) u63 63) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u28 Z1419 28) u32 32),(R Z2477 u64 64),Z3821⟩,⟨⟨Z576,Z5745,Z576,Z576⟩,Z1787,Z2719,Z4862⟩,⟨⟨Z869,Z6337,Z869,Z869⟩,(R u7 Z1996 7),(R u121 Z3056 121),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5432 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1235,Z2278,Z3595⟩,⟨⟨Z469,(R Z5653 u100 100),Z469,Z469⟩,(R u62 Z1518 62),(R u121 Z2550 121),Z3876⟩,⟨⟨(R Z625 u15 15),Z5786,(R Z625 u15 15),(R Z625 u15 15)⟩,(R u52 Z1824 52),(R u62 Z2787 62),Z4946⟩,⟨⟨Z958,Z6786,Z958,Z958⟩,(R u57 Z2095 57),(R u128 Z3245 128),(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z5509 u32 32) u96 96) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,(R u28 Z1302 28),(R (R Z2342 u110 110) u125 125),Z3675⟩,⟨⟨Z488,(R (R Z5679 u63 63) u100 100),Z488,Z488⟩,(R u65 Z1689 65),(R u52 Z2620 52),Z4743⟩,⟨⟨(R Z699 u94 94),Z5835,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1874,Z2878,Z5005⟩,⟨⟨(R u28 Z987 28),Z6890,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2183 u110 110) u122 122),Z3351,Z5301⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R Z1389 u92 92),Z2402,Z3752⟩,⟨⟨Z535,(R (R Z5706 u63 63) u100 100),Z535,Z535⟩,Z1743,(R u52 Z2669 52),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z758,(R Z5868 u63 63),Z758,Z758⟩,Z1950,(R u121 Z2962 121),Z5051⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z7265,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2223,Z3441,(R (R Z5347 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5402 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1145 7),Z2256,Z3547⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5637 u32 32) u63 63) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1470,(R Z2502 u110 110),Z3827⟩,⟨⟨Z585,(R Z5751 u63 63),Z585,Z585⟩,Z1791,Z2764,Z4869⟩,⟨⟨Z887,Z6615,Z887,Z887⟩,Z2042,(R u121 Z3060 121),(R Z5136 u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5436 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u121 Z1268 121),(R Z2289 u100 100),Z3610⟩,⟨⟨Z476,(R Z5660 u100 100),Z476,Z476⟩,Z1564,(R u52 Z2563 52),Z3881⟩,⟨⟨Z631,Z5805,Z631,Z631⟩,(R u52 Z1828 52),Z2825,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6856,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2119 121),Z3256,(R (R (R Z5246 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5549,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z2347 u125 125),Z3710⟩,⟨⟨Z492,(R Z5689 u100 100),Z492,Z492⟩,(R u65 Z1698 65),Z2652,(R Z4750 u63 63)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5845,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1903,(R Z2902 u64 64),Z5013⟩,⟨⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z6895,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R (R Z2188 u110 110) u122 122),Z3372,Z5310⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 Z1396 28),(R (R Z2427 u15 15) u63 63),Z3759⟩,⟨⟨Z547,Z5713,Z547,Z547⟩,Z1756,(R u52 Z2677 52),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u79 Z785 79),Z6029,(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z1973 u118 118),(R u62 (R u57 Z2970 57) 62),(R Z5076 u100 100)⟩,⟨⟨Z1076,(R Z7317 u82 82),Z1076,Z1076⟩,Z2238,Z3455,(R (R (R Z5351 u32 32) u63 63) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5361 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1102,Z7607,Z1102,Z1102⟩,Z2244,Z3472⟩,⟨⟨(R u7 Z336 7),(R (R Z5614 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u28 Z1404 28),Z2454,Z3782⟩,⟨⟨Z555,Z5730,Z555,Z555⟩,(R Z1761 u100 100),(R u52 Z2682 52),(R Z4839 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6083,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),(R u57 Z3033 57),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5409,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1203 u32 32),Z2261,Z3570⟩,⟨⟨Z436,(R (R Z5645 u32 32) u96 96),Z436,Z436⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2535 121),Z3854⟩,⟨⟨(R Z595 u92 92),Z5772,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z2771 u125 125),(R Z4888 u63 63)⟩,⟨⟨Z940,Z6749,Z940,Z940⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),(R u62 (R u57 Z3130 57) 62),Z5190⟩⟩,⟨⟨⟨Z162,(R (R Z5441 u32 32) u96 96),Z162,Z162⟩,(R u121 Z1277 121),Z2295,Z3642⟩,⟨⟨Z481,(R Z5667 u100 100),Z481,Z481⟩,Z1592,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z644,Z5814,Z644,Z644⟩,Z1833,Z2853,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u28 Z978 28),Z6874,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2145,(R u128 (R u126 Z3301 126) 128),Z5264⟩⟩,⟨⟨⟨Z267,(R Z5585 u63 63),Z267,Z267⟩,(R u28 Z1349 28),(R u62 Z2360 62),Z3722⟩,⟨⟨(R Z518 u15 15),(R Z5696 u100 100),(R Z518 u15 15),(R Z518 u15 15)⟩,Z1706,Z2659,Z4762⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5854,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R (R Z1923 u69 69) u103 103),(R u57 Z2945 57),(R Z5020 u63 63)⟩,⟨⟨Z1032,Z7013,Z1032,Z1032⟩,Z2204,Z3386,(R (R (R Z5340 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5376,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z7808,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2249,Z3501⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5624 u32 32) u63 63) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 Z1414 28),Z2469,Z3801⟩,⟨⟨(R u28 Z565 28),Z5739,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1773,(R u52 Z2686 52),(R Z4847 u100 100)⟩,⟨⟨(R u65 Z854 65),Z6323,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1992 7),(R u121 Z3047 121),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5417 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1231 u72 72) u87 87),Z2271,Z3586⟩,⟨⟨Z456,(R (R Z5650 u32 32) u96 96),Z456,Z456⟩,(R u62 Z1507 62),(R u121 Z2544 121),Z3873⟩,⟨⟨Z599,(R Z5782 u63 63),Z599,Z599⟩,(R u52 Z1821 52),(R u62 Z2781 62),Z4935⟩,⟨⟨Z945,Z6760,Z945,Z945⟩,Z2083,(R (R u62 Z3194 62) u64 64),Z5220⟩⟩,⟨⟨⟨Z166,Z5486,Z166,Z166⟩,Z1288,Z2318,Z3649⟩,⟨⟨Z485,(R Z5673 u100 100),Z485,Z485⟩,Z1659,Z2613,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z677,(R Z5827 u63 63),Z677,Z677⟩,(R u52 Z1837 52),(R (R Z2875 u87 87) u103 103),(R (R (R Z4990 u32 32) u63 63) u96 96)⟩,⟨⟨(R u28 Z984 28),(R Z6887 u82 82),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2162,Z3318,Z5290⟩⟩,⟨⟨⟨Z292,(R (R (R Z5589 u32 32) u96 96) u100 100),Z292,Z292⟩,Z1384,(R u62 Z2367 62),Z3737⟩,⟨⟨(R u79 Z525 79),(R (R Z5701 u63 63) u100 100),(R u79 Z525 79),(R u79 Z525 79)⟩,Z1726,Z2665,Z4796⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5862 u63 63),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,Z1940,(R u121 Z2956 121),Z5040⟩,⟨⟨Z1056,Z7198,Z1056,Z1056⟩,Z2217,Z3427,(R (R Z5344 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5384,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1139 7),Z2253,Z3517⟩,⟨⟨(R u1 Z398 1),(R (R Z5632 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,(R Z2478 u64 64),Z3822⟩,⟨⟨Z577,Z5747,Z577,Z577⟩,Z1788,Z2740,Z4865⟩,⟨⟨Z881,Z6345,Z881,Z881⟩,(R u7 Z1997 7),(R u121 Z3057 121),(R (R (R Z5126 u32 32) u63 63) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5433 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1239 57),Z2281,Z3596⟩,⟨⟨Z470,(R Z5655 u100 100),Z470,Z470⟩,(R u62 Z1519 62),(R u121 Z2551 121),Z3877⟩,⟨⟨(R u79 Z626 79),(R Z5787 u63 63),(R u79 Z626 79),(R u79 Z626 79)⟩,Z1825,(R u62 Z2789 62),Z4949⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6788,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u121 Z2112 121),(R u128 Z3246 128),(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5518 u32 32) u96 96),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,Z1313,(R (R Z2344 u110 110) u125 125),Z3677⟩,⟨⟨Z489,(R Z5685 u100 100),Z489,Z489⟩,(R u65 Z1692 65),(R u52 Z2623 52),Z4745⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5836 u63 63),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1879,(R u52 Z2885 52),Z5008⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z6892,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R (R Z2185 u110 110) u122 122),Z3353,Z5307⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R Z1390 u92 92),Z2406,Z3754⟩,⟨⟨(R u79 Z538 79),(R (R Z5707 u63 63) u100 100),(R u79 Z538 79),(R u79 Z538 79)⟩,Z1744,(R u52 Z2671 52),(R (R (R Z4826 u32 32) u96 96) u100 100)⟩,⟨⟨Z771,Z5869,Z771,Z771⟩,Z1951,(R u121 Z2963 121),Z5052⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z7267,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2224,Z3451,(R (R Z5348 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5403,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),Z2257,Z3548⟩,⟨⟨(R u65 Z421 65),(R (R Z5640 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1472,Z2507,Z3830⟩,⟨⟨Z587,(R Z5752 u63 63),Z587,Z587⟩,Z1805,(R (R Z2766 u118 118) u125 125),Z4874⟩,⟨⟨Z888,Z6639,Z888,Z888⟩,Z2044,Z3071,Z5146⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5437 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1270 121),(R Z2290 u100 100),Z3611⟩,⟨⟨Z477,(R Z5661 u100 100),Z477,Z477⟩,(R (R Z1574 u15 15) u32 32),(R u52 Z2564 52),(R (R Z3997 u32 32) u96 96)⟩,⟨⟨Z632,(R Z5806 u63 63),Z632,Z632⟩,Z1829,Z2826,Z4977⟩,⟨⟨Z970,Z6858,Z970,Z970⟩,(R u121 Z2121 121),(R Z3263 u125 125),(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5565 u63 63),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R u62 Z2351 62),Z3712⟩,⟨⟨Z493,(R Z5691 u100 100),Z493,Z493⟩,(R u65 Z1700 65),Z2655,Z4754⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5846 u63 63),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,Z1905,(R u128 Z2913 128),Z5014⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z6896,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,Z2189,Z3373,(R Z5311 u63 63)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1397 28),Z2430,Z3762⟩,⟨⟨Z551,Z5714,Z551,Z551⟩,Z1757,(R u52 Z2678 52),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z6031,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,(R (R Z1974 u110 110) u118 118),(R u62 (R u57 Z2971 57) 62),Z5082⟩,⟨⟨Z1077,Z7465,Z1077,Z1077⟩,Z2239,Z3456,(R Z5353 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5362 u63 63) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z7623,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2245,Z3489⟩,⟨⟨(R u7 Z339 7),(R (R Z5615 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u28 Z1408 28),Z2459,Z3783⟩,⟨⟨(R u28 Z556 28),Z5736,(R u28 Z556 28),(R u28 Z556 28)⟩,(R Z1762 u100 100),(R u52 Z2683 52),(R Z4840 u100 100)⟩,⟨⟨(R u65 Z849 65),Z6111,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),(R u57 Z3034 57),(R (R (R Z5115 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5410,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1207 u32 32),Z2262,Z3581⟩,⟨⟨Z440,(R (R (R Z5646 u32 32) u63 63) u96 96),Z440,Z440⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2538 121),Z3861⟩,⟨⟨(R Z596 u92 92),(R Z5773 u63 63),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1817 u67 67) u103 103),(R u62 Z2774 62),(R Z4893 u63 63)⟩,⟨⟨Z941,Z6756,Z941,Z941⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),(R u62 (R u57 Z3131 57) 62),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5442 u32 32) u63 63) u96 96),Z163,Z163⟩,(R u121 Z1279 121),Z2306,Z3644⟩,⟨⟨Z482,(R Z5669 u100 100),Z482,Z482⟩,(R u79 Z1595 79),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R Z650 u69 69),(R Z5815 u63 63),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u52 Z1834 52),Z2862,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z6884,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z2157,(R u128 (R u126 Z3302 126) 128),Z5265⟩⟩,⟨⟨⟨Z268,(R Z5586 u63 63),Z268,Z268⟩,Z1358,(R u62 Z2362 62),Z3732⟩,⟨⟨(R Z519 u15 15),(R (R Z5697 u63 63) u100 100),(R Z519 u15 15),(R Z519 u15 15)⟩,Z1712,(R Z2660 u116 116),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5855,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z1924,(R u57 Z2947 57),Z5027⟩,⟨⟨Z1044,Z7077,Z1044,Z1044⟩,Z2207,Z3388,(R (R Z5341 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5379,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z7809,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2250,Z3503⟩,⟨⟨(R u7 Z343 7),(R (R Z5625 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u28 Z1415 28) u32 32),Z2472,Z3806⟩,⟨⟨(R u28 Z566 28),Z5740,(R u28 Z566 28),(R u28 Z566 28)⟩,Z1779,(R u52 Z2689 52),Z4860⟩,⟨⟨(R u65 Z856 65),Z6331,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1993 7),(R u121 Z3048 121),(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5429,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1232 u72 72) u87 87) u96 96),Z2272,Z3589⟩,⟨⟨Z459,(R (R (R Z5651 u32 32) u63 63) u96 96),Z459,Z459⟩,(R u62 Z1509 62),(R u121 Z2547 121),Z3874⟩,⟨⟨Z605,Z5783,Z605,Z605⟩,Z1822,(R u62 Z2783 62),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z947,Z6761,Z947,Z947⟩,(R u57 Z2086 57),(R u128 Z3242 128),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨Z181,Z5506,Z181,Z181⟩,(R u28 Z1291 28),Z2319,Z3651⟩,⟨⟨Z486,(R Z5675 u100 100),Z486,Z486⟩,(R u1 Z1663 1),(R u52 Z2616 52),(R (R (R Z4467 u32 32) u63 63) u96 96)⟩,⟨⟨Z678,Z5830,Z678,Z678⟩,(R u52 Z1838 52),(R (R Z2876 u87 87) u103 103),(R Z5000 u100 100)⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z6888,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,Z2164,Z3319,Z5299⟩⟩,⟨⟨⟨Z293,(R (R (R Z5590 u32 32) u96 96) u100 100),Z293,Z293⟩,Z1387,(R u62 Z2368 62),Z3738⟩,⟨⟨(R u79 Z526 79),(R Z5703 u100 100),(R u79 Z526 79),(R u79 Z526 79)⟩,Z1729,(R u52 Z2667 52),Z4797⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5866,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,Z1945,(R u121 Z2957 121),Z5045⟩,⟨⟨Z1058,Z7199,Z1058,Z1058⟩,Z2220,Z3428,(R (R Z5345 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5389 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1141 7),Z2254,Z3531⟩,⟨⟨(R u1 Z401 1),(R (R Z5635 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1461,(R Z2480 u64 64),Z3823⟩,⟨⟨Z579,Z5748,Z579,Z579⟩,Z1789,Z2741,Z4866⟩,⟨⟨Z882,Z6587,Z882,Z882⟩,Z2035,(R u121 Z3058 121),(R Z5132 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5434 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),Z2284,Z3606⟩,⟨⟨Z472,(R Z5656 u100 100),Z472,Z472⟩,(R u62 Z1520 62),Z2556,Z3878⟩,⟨⟨(R u79 Z628 79),(R Z5788 u63 63),(R u79 Z628 79),(R u79 Z628 79)⟩,(R u52 Z1826 52),(R u62 Z2790 62),Z4950⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6789,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u121 Z2115 121),(R u128 Z3247 128),(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z5519 u32 32) u96 96),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z2345 u110 110) u125 125),Z3707⟩,⟨⟨Z490,(R (R Z5686 u63 63) u100 100),Z490,Z490⟩,(R u65 Z1694 65),Z2629,Z4748⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5837 u63 63),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1897,(R u52 Z2890 52),Z5009⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z6893,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R Z2186 u122 122),Z3355,Z5308⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1391 u92 92),(R Z2423 u15 15),Z3756⟩,⟨⟨(R Z543 u67 67),Z5710,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1746,(R u52 Z2672 52),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5870 u63 63),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,Z1957,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5056 u63 63)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z7269,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2233,Z3452,(R (R Z5349 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5405,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),Z2258,Z3550⟩,⟨⟨(R u65 Z424 65),(R (R Z5641 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1484,(R u57 Z2509 57),Z3833⟩,⟨⟨Z590,Z5754,Z590,Z590⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z2767 u118 118) u125 125),(R Z4875 u63 63)⟩,⟨⟨Z924,Z6675,Z924,Z924⟩,Z2047,(R u52 (R u28 Z3091 28) 52),(R Z5164 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5438 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1271 121),Z2291,Z3613⟩,⟨⟨Z478,(R (R Z5662 u63 63) u100 100),Z478,Z478⟩,(R (R (R Z1578 u15 15) u32 32) u63 63),(R u52 Z2576 52),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z635,Z5808,Z635,Z635⟩,(R u52 Z1830 52),(R Z2850 u63 63),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),Z6859,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2125 121),(R u128 (R u126 Z3291 126) 128),(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5576 u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1341,(R u62 Z2354 62),Z3713⟩,⟨⟨Z503,(R (R Z5692 u63 63) u100 100),Z503,Z503⟩,(R u65 Z1701 65),Z2656,(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5850,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,Z1914,Z2914,Z5015⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z6897,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2194,Z3382,(R Z5312 u63 63)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5605 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u28 Z1398 28),Z2439,Z3763⟩,⟨⟨(R u28 Z552 28),Z5715,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1758,(R u52 Z2679 52),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z811,Z6041,Z811,Z811⟩,(R (R Z1975 u110 110) u118 118),(R u62 (R u57 Z2972 57) 62),Z5085⟩,⟨⟨Z1079,Z7479,Z1079,Z1079⟩,Z2241,Z3458,(R Z5357 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16864 ok16864)
