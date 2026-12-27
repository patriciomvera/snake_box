import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s10894 : Store4 := (node (node (node (node (node (lf 548869) (lf 14295916739) (lf 3359091) (lf 548869)) (node (lf 6107389979) (lf 9003074085041039229124) (lf 119860458373196) (lf 6107389979)) (node (lf 12550856883) (lf 141303419363505) (lf 1130496976098770982) (lf 12550856883)) (node (lf 15503909063) (lf 1941725) (lf 76969974874124) (lf 15503909063))) (node (node (lf 4630814725) (lf 65427317907479) (lf 102266795671606) (lf 4630814725)) (node (lf 99517413499013) (lf 9076870068535266164902) (lf 137997836304392) (lf 99517413499013)) (node (lf 34638307581975) (lf 2023603) (lf 1130512369932877872) (lf 34638307581975)) (node (lf 15638077577) (lf 3211535) (lf 108856349278230) (lf 15638077577))) (node (node (lf 11543879812) (lf 16711885013) (lf 1884262) (lf 11543879812)) (node (lf 1400875) (lf 61030211084363) (lf 1130500272888872972) (lf 1400875)) (node (lf 4094124085) (lf 2023543) (lf 1130517869235929162) (lf 4094124085)) (node (lf 1053962173263995074) (lf 3522869) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 696341) (lf 23623090256) (lf 8486484158687564480566) (lf 696341)) (node (lf 3288719403) (lf 15906726061) (lf 138004279394326) (lf 3288719403)) (node (lf 8338874188302428700867) (lf 1153058410315284696) (lf 972852292208476168) (lf 8338874188302428700867)) (node (lf 7449747535) (lf 3490133) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 1204357) (lf 14698569923) (lf 3506553) (lf 1204357)) (node (lf 1335331) (lf 1892455) (lf 136353669906516) (lf 1335331)) (node (lf 12550824083) (lf 9445818463007429755056) (lf 137999850127398) (lf 12550824083)) (node (lf 13356277897) (lf 2105585) (lf 972858889278242836) (lf 13356277897))) (node (node (lf 13221568645) (lf 135254427492550) (lf 1490998) (lf 13221568645)) (node (lf 1026919682631049378) (lf 66527500755045) (lf 1130500272620437512) (lf 1026919682631049378)) (node (lf 135252212596902) (lf 1859795) (lf 138001863180350) (lf 135252212596902)) (node (lf 1044953874766020744) (lf 3326223) (lf 127550328651798) (lf 1044953874766020744))) (node (node (lf 385041) (lf 121510733439179) (lf 98967589650476) (lf 385041)) (node (lf 128655344107691) (lf 9224444023324234498250) (lf 137998105296908) (lf 128655344107691)) (node (lf 1432179320012849198) (lf 7986667575) (lf 1130534361910591562) (lf 1432179320012849198)) (node (lf 42336231399437) (lf 3350935) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 116558232961156) (lf 7181475939) (lf 126456051843126) (lf 116558232961156)) (node (lf 7449468971) (lf 15906676909) (lf 138000118136858) (lf 7449468971)) (node (lf 15369543875) (lf 1007723) (lf 1071931485487349768) (lf 15369543875)) (node (lf 6375989319) (lf 3277151) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1597587) (lf 12544308436063486509076) (lf 3391869) (lf 1597587)) (node (lf 11208532131) (lf 128108608643239) (lf 131955757547606) (lf 11208532131)) (node (lf 134152566751396) (lf 1007715) (lf 138000118300714) (lf 134152566751396)) (node (lf 14564253833) (lf 3293443) (lf 882796790993436694) (lf 14564253833))) (node (node (lf 11074183301) (lf 729175) (lf 131955086458956) (lf 11074183301)) (node (lf 1324114368627269666) (lf 132506789404901) (lf 1130517864806744072) (lf 1324114368627269666)) (node (lf 8120623157) (lf 991349) (lf 138003205521470) (lf 8120623157)) (node (lf 58829979607107) (lf 3440925) (lf 91265773846566) (lf 58829979607107))) (node (node (lf 3288473609) (lf 14832853205) (lf 116560312827956) (lf 3288473609)) (node (lf 26941055131661) (lf 7584194661) (lf 137999849668630) (lf 26941055131661)) (node (lf 2097328) (lf 16577781943) (lf 138004682096734) (lf 2097328)) (node (lf 112713566560397) (lf 3260743) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 1252047979033059346) (lf 15772475619) (lf 112162668904506) (lf 1252047979033059346)) (node (lf 11216124826914795126800) (lf 16108085482) (lf 138001997414426) (lf 11216124826914795126800)) (node (lf 15369674949) (lf 2056411) (lf 666609714825691148) (lf 15369674949)) (node (lf 7583965261) (lf 3514795) (lf 7583965261) (lf 7583965261)))) (node (node (node (lf 872488965) (lf 1761367) (lf 3383707) (lf 872488965)) (node (lf 10773348927598900822020) (lf 9076870068535266394310) (lf 136354877866086) (lf 10773348927598900822020)) (node (lf 1499191) (lf 2056437) (lf 1130522265135022122) (lf 1499191)) (node (lf 15638143173) (lf 3211529) (lf 93462649454614) (lf 15638143173))) (node (node (lf 145136608681988) (lf 8120901717) (lf 128657491050586) (lf 145136608681988)) (node (lf 12215181474) (lf 16175145189) (lf 1130534357481406472) (lf 12215181474)) (node (lf 34638576115739) (lf 2040053) (lf 1130514570432561222) (lf 34638576115739)) (node (lf 129207314768067) (lf 3309863) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 14161191059) (lf 6376087639) (lf 8633913996089433210934) (lf 14161191059)) (node (lf 97318390243469) (lf 7315497005) (lf 138001997414422) (lf 97318390243469)) (node (lf 13624713411) (lf 8121032793) (lf 7674512142180183867400) (lf 13624713411)) (node (lf 8707854109071898083468) (lf 3244369) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 729111) (lf 1876069) (lf 119859250413626) (lf 729111)) (node (lf 12282405043) (lf 62129856913489) (lf 16845094938) (lf 12282405043)) (node (lf 1468229558850871362) (lf 2056429) (lf 7969660049559096819724) (lf 1468229558850871362)) (node (lf 5839167571) (lf 3506533) (lf 5839167571) (lf 5839167571))))) (node (node (node (node (lf 548883) (lf 14295916691) (lf 3252619) (lf 548883)) (node (lf 1270064576834265106) (lf 9003074085041039229092) (lf 136353133035596) (lf 1270064576834265106)) (node (lf 12282388643) (lf 132507191877809) (lf 137999849865254) (lf 12282388643)) (node (lf 126458200121538) (lf 1153058959936815324) (lf 972854491231731724) (lf 126458200121538))) (node (node (lf 9463472261) (lf 103367511432038939215151126) (lf 117659958689846) (lf 9463472261)) (node (lf 125906229502117) (lf 9076870067985174806694) (lf 1130493675550572552) (lf 125906229502117)) (node (lf 12282380454) (lf 2056419) (lf 1130514568956166192) (lf 12282380454)) (node (lf 15638143113) (lf 3244303) (lf 114354578505750) (lf 15638143113))) (node (node (lf 13691363460) (lf 136354006221012) (lf 1917034) (lf 13691363460)) (node (lf 10994736881380318601250) (lf 61030076801099) (lf 137998105034764) (lf 10994736881380318601250)) (node (lf 499771) (lf 8121147495) (lf 1130522267282505802) (lf 499771)) (node (lf 128657491845314) (lf 3277113) (lf 128657491845314) (lf 128657491845314))) (node (node (lf 5704687637) (lf 23623041104) (lf 119858981978166) (lf 5704687637)) (node (lf 4228259887) (lf 16175177957) (lf 138004682096662) (lf 4228259887)) (node (lf 1613893) (lf 1121531563521933528) (lf 747672309095251976) (lf 1613893)) (node (lf 5302214727) (lf 3539285) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 1335429) (lf 14698569875) (lf 3187075) (lf 1335429)) (node (lf 2617548835) (lf 61029942616103) (lf 8634058128869695373398) (lf 2617548835)) (node (lf 1482805) (lf 1007735) (lf 1130531060959739942) (lf 1482805)) (node (lf 14564335815) (lf 3187075) (lf 747687700647411734) (lf 14564335815))) (node (node (lf 10000375941) (lf 135254360342726) (lf 1523770) (lf 10000375941)) (node (lf 1026915284114751620) (lf 66528037642343) (lf 137997836599304) (lf 1026915284114751620)) (node (lf 16510279846) (lf 1859763) (lf 138001997414462) (lf 16510279846)) (node (lf 1044953874766004360) (lf 3227927) (lf 130849266188310) (lf 1044953874766004360))) (node (node (lf 148439304618000) (lf 137453719216338) (lf 102266124582956) (lf 148439304618000)) (node (lf 1053944578930204834) (lf 9224444023324234498218) (lf 1130534357749841932) (lf 1053944578930204834)) (node (lf 174826577149998) (lf 16712130791) (lf 138002668699728) (lf 174826577149998)) (node (lf 44535388872717) (lf 3547567) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 954862087049461892) (lf 15504023779) (lf 128655075131446) (lf 954862087049461892)) (node (lf 4228243495) (lf 15906480301) (lf 138000520839194) (lf 4228243495)) (node (lf 117111747289283) (lf 1007707) (lf 666609712141336588) (lf 117111747289283)) (node (lf 7449731143) (lf 3318163) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 1597603) (lf 119311307415701) (lf 3416479) (lf 1597603)) (node (lf 11476967587) (lf 131407277777063) (lf 126458467762266) (lf 11476967587)) (node (lf 134152566751380) (lf 811091) (lf 1130512369530224682) (lf 134152566751380)) (node (lf 15637995657) (lf 3318163) (lf 936839987327189014) (lf 15637995657))) (node (node (lf 13221666949) (lf 8120901719) (lf 1671244) (lf 13221666949)) (node (lf 1324114369164140578) (lf 15638257893) (lf 1130522262853320712) (lf 1324114369164140578)) (node (lf 991287) (lf 958565) (lf 16845094974) (lf 991287)) (node (lf 12175328519692063694914) (lf 3195173) (lf 1044953867785846872) (lf 12175328519692063694914))) (node (node (lf 5435957257) (lf 14832853197) (lf 136351522422836) (lf 5435957257)) (node (lf 97318390292645) (lf 7584194637) (lf 138000118136854) (lf 97318390292645)) (node (lf 1597507) (lf 16577650871) (lf 5460866824533992112136) (lf 1597507)) (node (lf 8707854109071898132676) (lf 3293511) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 188437) (lf 15504007363) (lf 8043744288718243676218) (lf 188437)) (node (lf 16174686381) (lf 16108085478) (lf 138002265882650) (lf 16174686381)) (node (lf 15369543813) (lf 2056379) (lf 7231790286609372577804) (lf 15369543813)) (node (lf 12396716465226540220432) (lf 3375461) (lf 12396716465226540220432) (lf 12396716465226540220432)))) (node (node (node (lf 2483101701) (lf 52232775720983) (lf 1409068) (lf 2483101701)) (node (lf 99517413499043) (lf 9076870068535266394278) (lf 138000118751274) (lf 99517413499043)) (node (lf 4228309031) (lf 2056439) (lf 138000118562858) (lf 4228309031)) (node (lf 14564237449) (lf 3178765) (lf 972870983906312214) (lf 14564237449))) (node (node (lf 1122436) (lf 991321) (lf 1785946) (lf 1122436)) (node (lf 15436406946) (lf 16712016101) (lf 137998104707084) (lf 15436406946)) (node (lf 34638576050203) (lf 2007269) (lf 1130517868967493702) (lf 34638576050203)) (node (lf 119860459299010) (lf 3195179) (lf 119860459299010) (lf 119860459299010))) (node (node (lf 115460667506835) (lf 1576312102422495310) (lf 8043699250522946633782) (lf 115460667506835)) (node (lf 130304007577765) (lf 16175177963) (lf 138002265882646) (lf 130304007577765)) (node (lf 13624729795) (lf 13872496543863466164312) (lf 7969660047360073564168) (lf 13624729795)) (node (lf 5436465227) (lf 3342673) (lf 5436465227) (lf 5436465227))) (node (node (lf 172041) (lf 57731139018789) (lf 128655343566906) (lf 172041)) (node (lf 12550840499) (lf 62129856716849) (lf 138004682096666) (lf 12550840499)) (node (lf 1468229559387799623) (lf 2056413) (lf 666609716973174796) (lf 1468229559387799623)) (node (lf 6107619411) (lf 3309929) (lf 6107619411) (lf 6107619411))))) (node (node (node (node (lf 548899) (lf 14698602707) (lf 3408249) (lf 548899)) (node (lf 1812111373) (lf 9003056068993060733092) (lf 9150548947436481200212) (lf 1812111373)) (node (lf 12282388627) (lf 9445818464107210014928) (lf 1130514568285077542) (lf 12282388627)) (node (lf 14027382981) (lf 17249018097) (lf 81368021385236) (lf 14027382981))) (node (node (lf 10000343173) (lf 118761685926086) (lf 126456051843126) (lf 10000343173)) (node (lf 125906229436549) (lf 1908841) (lf 1130494775062216712) (lf 125906229436549)) (node (lf 135252212596902) (lf 2056403) (lf 138000521216048) (lf 135252212596902)) (node (lf 1044953874766020804) (lf 3260687) (lf 118753161887766) (lf 1044953874766020804))) (node (node (lf 112161729912964) (lf 52232909840411) (lf 1966192) (lf 112161729912964)) (node (lf 129205167038635) (lf 61030076604459) (lf 1130512367516958732) (lf 129205167038635)) (node (lf 499757) (lf 8121147479) (lf 138002266046538) (lf 499757)) (node (lf 1679437) (lf 3244351) (lf 1679437) (lf 1679437))) (node (node (lf 117110136283283) (lf 1859683) (lf 8634112154473037873206) (lf 117110136283283)) (node (lf 3154468903) (lf 16175177901) (lf 137999715434522) (lf 3154468903)) (node (lf 55531042086981) (lf 1153058410180968664) (lf 972852292208803848) (lf 55531042086981)) (node (lf 6375989323) (lf 3359063) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 1597573) (lf 12544308436063486623812) (lf 3219847) (lf 1597573)) (node (lf 2885984291) (lf 57731273252903) (lf 119861129461846) (lf 2885984291)) (node (lf 4094074901) (lf 974947) (lf 1130534359494672422) (lf 4094074901)) (node (lf 14027382921) (lf 3195139) (lf 90164114522134) (lf 14027382921))) (node (node (lf 11074117765) (lf 1777753) (lf 125358016593996) (lf 11074117765)) (node (lf 1026919682631049348) (lf 66528037642341) (lf 1130512367248523272) (lf 1026919682631049348)) (node (lf 135252212596902) (lf 1728691) (lf 138002265882686) (lf 135252212596902)) (node (lf 1663051) (lf 3277079) (lf 747687702258040868) (lf 1663051))) (node (node (lf 1140957193) (lf 1126020867820241098) (lf 116559775957036) (lf 1140957193)) (node (lf 128655344099490) (lf 9224435015574619766954) (lf 1130496974890811412) (lf 128655344099490)) (node (lf 174826577117230) (lf 16712130775) (lf 1130534362313244752) (lf 174826577117230)) (node (lf 114912724082885) (lf 3211591) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 116560313360516) (lf 15772459235) (lf 131953610063926) (lf 116560313360516)) (node (lf 7449468967) (lf 62129856929895) (lf 16844832794) (lf 7449468967)) (node (lf 14295867589) (lf 1007675) (lf 6051198665889813790732) (lf 14295867589)) (node (lf 7449862223) (lf 3408225) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 106663500726404) (lf 9003002018649834406084) (lf 3441021) (lf 106663500726404)) (node (lf 11476983971) (lf 128108608413863) (lf 128657491050586) (lf 11476983971)) (node (lf 1098977826827436180) (lf 111830139851395718072385586) (lf 1130514568553513002) (lf 1098977826827436180)) (node (lf 14564335813) (lf 3350935) (lf 91265773649942) (lf 14564335813))) (node (node (lf 13221798021) (lf 8120901717) (lf 1736788) (lf 13221798021)) (node (lf 10847144912193109418018) (lf 16712016103) (lf 137997836861448) (lf 10847144912193109418018)) (node (lf 991285) (lf 958549) (lf 138004279394366) (lf 991285)) (node (lf 129206375243971) (lf 3227943) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 1812127763) (lf 14832804045) (lf 7527109351664846848054) (lf 1812127763)) (node (lf 97318390292621) (lf 7315693645) (lf 138000520839190) (lf 97318390292621)) (node (lf 4765294659) (lf 1117028512710705334) (lf 666607513118081032) (lf 4765294659)) (node (lf 8707854109071898132620) (lf 3342663) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 188425) (lf 15772442819) (lf 117660227125306) (lf 188425)) (node (lf 16107577516) (lf 16040935654) (lf 138002668584986) (lf 16107577516)) (node (lf 8412670172895966150788) (lf 1711434936395595836) (lf 7305577262904345001996) (lf 8412670172895966150788)) (node (lf 16174948557) (lf 3391845) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 2483134469) (lf 52232641470487) (lf 125356405981236) (lf 2483134469)) (node (lf 125905692565667) (lf 8781695141208057757862) (lf 1130480481410842632) (lf 125905692565667)) (node (lf 4228309015) (lf 2023651) (lf 1130534359763107882) (lf 4228309015)) (node (lf 15638143185) (lf 3195149) (lf 972874282441244694) (lf 15638143185))) (node (node (lf 5167751181) (lf 14564384981) (lf 131956697071716) (lf 5167751181)) (node (lf 15436529831) (lf 16712081641) (lf 137998104739852) (lf 15436529831)) (node (lf 16778748082) (lf 2007253) (lf 138001997611078) (lf 16778748082)) (node (lf 128656552321218) (lf 3309867) (lf 128656552321218) (lf 128656552321218))) (node (node (lf 1220629) (lf 6376071249) (lf 8486421108292781178934) (lf 1220629)) (node (lf 130304007577741) (lf 15906726117) (lf 138002668584982) (lf 130304007577741)) (node (lf 14161633475) (lf 9445854497302812360920) (lf 74770951618568) (lf 14161633475)) (node (lf 5436465223) (lf 3391829) (lf 5436465223) (lf 5436465223))) (node (node (lf 729109) (lf 107598678076773038304280644) (lf 136351925076026) (lf 729109)) (node (lf 12148170915) (lf 132507192107185) (lf 137999715647524) (lf 12148170915)) (node (lf 12027736550504854511682) (lf 2105581) (lf 8559955859918876213260) (lf 12027736550504854511682)) (node (lf 14430150867) (lf 3441003) (lf 14430150867) (lf 14430150867))))) (node (node (node (node (lf 1161964990027153412) (lf 14430134419) (lf 3449251) (lf 1161964990027153412)) (node (lf 156134677839884) (lf 9003074083391570215076) (lf 117661971955796) (lf 156134677839884)) (node (lf 12550824099) (lf 9445818464107210014896) (lf 1130517866820010022) (lf 12550824099)) (node (lf 14564253893) (lf 2105593) (lf 936830091722407956) (lf 14564253893))) (node (node (lf 11074084997) (lf 135254427492562) (lf 136351656640566) (lf 11074084997)) (node (lf 810742502000967812) (lf 62129454243941) (lf 1130496974085505032) (lf 810742502000967812)) (node (lf 16510279858) (lf 2056371) (lf 1130534360165761072) (lf 16510279858)) (node (lf 1044949476048404616) (lf 3293455) (lf 6308741142) (lf 1044949476048404616))) (node (node (lf 13691617421) (lf 12765696389844703002698) (lf 2031736) (lf 13691617421)) (node (lf 102266125508770) (lf 109412288176133265261609034) (lf 1130517865075179532) (lf 102266125508770)) (node (lf 34638576148527) (lf 7986798679) (lf 1130531063375659082) (lf 34638576148527)) (node (lf 44535388921869) (lf 3277119) (lf 44535388921869) (lf 44535388921869))) (node (node (lf 117110136283269) (lf 6913040483) (lf 8855473083357955145782) (lf 117110136283269)) (node (lf 4228243499) (lf 15906676941) (lf 137999849668634) (lf 4228243499)) (node (lf 14295802051) (lf 2056315) (lf 1044909887320473608) (lf 14295802051)) (node (lf 7449731147) (lf 3391835) (lf 7449731147) (lf 7449731147)))) (node (node (node (lf 1335443) (lf 12544308436063486623764) (lf 3375485) (lf 1335443)) (node (lf 2886000675) (lf 61029808136231) (lf 126458199326806) (lf 2886000675)) (node (lf 93091568025196665124454420) (lf 974931) (lf 1130500274902138922) (lf 93091568025196665124454420)) (node (lf 15638143175) (lf 3252619) (lf 91263626166294) (lf 15638143175))) (node (node (lf 13221601413) (lf 5973401685) (lf 128656551526476) (lf 13221601413)) (node (lf 1324087980348203042) (lf 1621361843598311524) (lf 1130514566271811592) (lf 1324087980348203042)) (node (lf 450613) (lf 9224480056518695862450) (lf 138002668585022) (lf 450613)) (node (lf 58829979623499) (lf 3195163) (lf 891803990382592038) (lf 58829979623499))) (node (node (lf 5435957261) (lf 137453652033738) (lf 112162266251316) (lf 5435957261)) (node (lf 1417261) (lf 7315742821) (lf 16844537878) (lf 1417261)) (node (lf 2105521) (lf 16712130743) (lf 138003205570648) (lf 2105521)) (node (lf 114912724082829) (lf 3227975) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 5838921751) (lf 15369789603) (lf 8043699252721969889338) (lf 5838921751)) (node (lf 7449600047) (lf 132507192090855) (lf 138001863180314) (lf 7449600047)) (node (lf 15369609413) (lf 2056427) (lf 6124985642184786214924) (lf 15369609413)) (node (lf 1712209) (lf 3490145) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1089541) (lf 9003002018649834406036) (lf 3506557) (lf 1089541)) (node (lf 1351717) (lf 131407143297191) (lf 131956025983066) (lf 1351717)) (node (lf 134152566636692) (lf 2023669) (lf 1130517867088445482) (lf 134152566636692)) (node (lf 14027366537) (lf 3178761) (lf 1071947978161569814) (lf 14027366537))) (node (node (lf 1122313) (lf 729173) (lf 1753174) (lf 1122313)) (node (lf 127005875298467) (lf 136905372803301) (lf 1130531058946473992) (lf 127005875298467)) (node (lf 171531867439156) (lf 958517) (lf 138004682096702) (lf 171531867439156)) (node (lf 129207314784459) (lf 3260711) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 12013707411) (lf 121510666338508) (lf 8043618185729653817398) (lf 12013707411)) (node (lf 95119232770189) (lf 7315693613) (lf 16844832790) (lf 95119232770189)) (node (lf 5033746499) (lf 2039929) (lf 666607515802435592) (lf 5033746499)) (node (lf 8707854107422429315212) (lf 3195211) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 5972877321) (lf 15772442787) (lf 8634058113476532584506) (lf 5972877321)) (node (lf 3959857203) (lf 1974385) (lf 138003205521434) (lf 3959857203)) (node (lf 1630279) (lf 2105595) (lf 7674512144379207122956) (lf 1630279)) (node (lf 16107839692) (lf 3424613) (lf 16107839692) (lf 16107839692)))) (node (node (node (lf 4630618117) (lf 52232641372183) (lf 1474612) (lf 4630618117)) (node (lf 125906229436579) (lf 9076843046387410583718) (lf 137997836271624) (lf 125906229436579)) (node (lf 3691307031) (lf 2023635) (lf 138000520953904) (lf 3691307031)) (node (lf 14564335753) (lf 3162383) (lf 107756703432726) (lf 14564335753))) (node (node (lf 9887797121270329483268) (lf 16711885015) (lf 1867876) (lf 9887797121270329483268)) (node (lf 126456052375714) (lf 1117024664621465828) (lf 1130496974353940492) (lf 126456052375714)) (node (lf 137451504287914) (lf 2007221) (lf 1130534361642156102) (lf 137451504287914)) (node (lf 128657491853515) (lf 3309873) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 434197) (lf 23623090264) (lf 117659958689846) (lf 434197)) (node (lf 1062946280693907596) (lf 15906726093) (lf 16845094934) (lf 1062946280693907596)) (node (lf 15235375299) (lf 1153058410315284712) (lf 936823494652641288) (lf 15235375299)) (node (lf 6376005711) (lf 3424597) (lf 6376005711) (lf 6376005711))) (node (node (lf 729097) (lf 107598678076773038304280612) (lf 116561923440716) (lf 729097)) (node (lf 12148170899) (lf 132507192074417) (lf 137999715909668) (lf 12148170899)) (node (lf 15503777987) (lf 2105565) (lf 747674506507763724) (lf 15503777987)) (node (lf 14698586323) (lf 3285391) (lf 14698586323) (lf 14698586323))))))
set_option maxRecDepth 524288 in
private def p10894 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11c0388177016202541b8831b06de0c9429985110a6e051c26b822b043e14b416282450915051e058809501c2011c03885370a2203a4025837106de051a040c4d30a36087c246404781c201c405880950292012c1d283ff07d206cc023837106e611e409d84d30a36087c12d40478162025407080710292012c0d98081029501061bd837106f20dbc0208047001a00bc0e181d2829702c404a80e100e2052402583a507fe0f1c0a541b381c201c4058837106de05ec0a3c147038506c6192831b02ee08ac1b8837308f211d4122821f09b505ee058809502a7174c26284fa829b0b140d9414981ce17420a3c3a308060f3c0a980130bd605e2070c07103d607a42a8407182ee0004058803706e20dbc17885e9060601c40f181dd0a82070c0ac81a680e30384000836f05e20c0c17b82f5051202c404a837102920534038817b02f2087c0a981570386136a038c37106de0dcc1e783d108060ffc1d183ad0096039c274851703e6134c0e28055043e06fc0388515028e091423c414d816202541b782f50512038428d80e700960ea41ea817902ae08720a4c37106de0f641ed840307920f3c1d481790096054c0ab80e703861452070c07509ad0006000851f016200041b8837706f20dbc07083bf0a4e0bc42f480e3061214840f181f50a4503c6162847a81c70dbc2f7400381ce04ec0018005010606c406140e181620254000850f01ce012c1d283ff078e000427580b1012a143c07385f4817f087c23a400181620ddc1bc836f017e0bd417885e905120a5c17b830903de03840718149000202c404a80e300960e8420683af09e214f428984d90276015404180f1048a03440e7853882930ddc1bc830906e20dbc0a4853d03ca17ca0a4c37706f20c241b8836f03d2078c0fa854481c302fc058836f05ea0a5c144809509ae03842958533043e07a41c5817a817f02c404a837106de03840a484ed0a6e144429984d700aa10e405f4149816202540708149029a079c0f6414d81620254070804b074a0ffc1e3814b029a134c09d84ce829b02c404a80e100960e941ff83c7023a05320a4c0b1012a178427185510b92012c1d283ff078e17b40a4421d86e20dbc2a285bb038614f40a9817883db0dc41b781ed072504e602a824505860b04041825b0272088410e8314872707ac1d541198b76151205fc4d100960e8c20183cf06e20dbc29680bf0b760464295821f07250e3e1c7853f03c61522270c5cf0a59038607080e30a211356274808f015913461b8836f03ca07a429685bb0a5503b626880ed01de140a268c50d01d614da1d5c3ab0a8911de122852287730dc428a824509250e9e1628476816301d41b7837309a2137c2fb85e3074e134c06680130162138c07683b9015a014402685e509a90ee618d832505120a3c14584d909c2060c0c78226816301d426f836f09a2178c2fb82f505e20a242fd80ad01d6135a056c0ad01610e9e03a84df0bc613442fb836f01ca17e427182f505e20a2405883b907d60e9c02585fb80a2014c26a830309b917e603a84d101ca137c2f184cf06e20dbc2fc843909b517e62fb837106de16ec0e184d902a60a3c0bc83d307d60ee405845df86de177a2fbc36f06e6022404780cd09a517d609d814a878b0f142fa4421827610822fac13b0291176e1b783730112023c2ed45f383ea14e2070c0e701c2147a2f8c36f03c6079c29e85510bdf0a5c17a45d181de14720fac1f5037d02fe1b8836f0a5a16ec0e1852b0026054c10f85d1017d17b608e85368bd70a2405d45e986de0a4c17a45e783da17222f2c0d50975178e1b8836f03ca07a426d85bb09b117862f084fa8197024c06545e1827614721eac3c907a903561b7837301aa03222efc2ff05e10e561ca804a877b143c09d851e81970dbc1b980d3019502561b7837301290e5e06c8396812b02540664391877a001c1f583908bbb0c0c17843e788260f9a1eec41307b9176e06685108bb314b40f385368b6f0ddc0a844c589d20b14279446b8b6e1282207c37106de14542dd85128727012c1c980708817047c23241cf86e20dbc2dd81bf098a073c29d44018436122a1cfc36f08d50e76282828f0a710e6e206839c862b0c541ba840f08010e5e0168040872b0e7c205839a871f079c0f5853887170f54025839507510006025839f07460e2c1c78397079e000401c45cf86e20dbc2e745d782ae087c0be43bf86e20dbc0f381eb0a4616ec29043ab8b7614f2078c0f100950e4e1d58403074503c61d380f107260efa000c00102f110e616282450871175616284388ba70dbc22145d1851205f22e7c1cf037d17361c983b8815b0ee40258393074d02a6054800b0159172e01580408b930dc41b781e903ca171e29f85bb0a91171604880b88b87024405d45c1867a05b412a82148b7f0cfc07c811284c30dd413085bf082110661a784188b7f104c1f645bd869a08fc20cc38706c30ce41b043df880e0f7a1f2c339057a0d721a4c41907c9088e1a4823100de088a1c0c33b05020e0410a45bb82b6070a088c33f022104fe1b9813e882b0dd41fb8407082916e61b781c286cb0e1c1b2436386960d8a114c33906c90896114831f044916de2578245096916d6052809f0029103e20c840e87eb1014101c41307e9080610082030029091e1b5825903f6091a1adc33106b5) (ReplayFast.packedGroup 6 0x3c402784f509f2067c09684cf09ee089c090821b08bd006e00084a10392071c277819709e9000e27380eb09e60dbc1b9807705ea13d414481db0006035406684bd01120122001c4f300ee13d40ed836f05ea0a2400184e70002128400d804f00a612f200dc0eb09a9001e0008007003612ac28185db00a203b429b85d900aa011c0c98535031a0a2c024852e80ab006c02885370a0614b400084ab000e0c9c191831b06de0b1409684d703260a6c29a828b0815014600d852d000212ac003837b06320c8c1bc80770bbe14bc29a80510182032c06a804709fa0a0c0ea81c7085a062413d852880a3020c00d836f05ea0a2403b852f0a0614b400084ab000e01442618053804601dc1bd837900a901460ed85db0093013c056401b800e000419383230636012400d84af0a0a152409684db0242014c0c9829b0a8e06341458051017e1502029c3730841006e193831b025a0124003817706de0dcc03880c10196035406480cf003606340008371094a127c2358052803705dc191831b0232064c14d801a80e3020409d80e900e1020628084d302420382038c37106de0dcc22c8457058a0522024c36f05ea0bc414480490a0a03ac26d812100a2023c05a83b508060f12028c36f06e6014428a404986de0bc41b9805100910156071804280930c9c18d812d00ee001c0bb804900830dbc178807701e60102024c37b06f204e40ea805502760474024405586e2145c28084bf00e2071c090845a80930dc41b7837308b2115c0d78454800f000c1c780490a5a140c29b852b0bb6055c14784d700aa02041628511008e032c27e801d000e0e3420683cd0bae14ca040c4d7064e0c6c0968503000614dc295828f06460a8c1b7840a80930c6c001832305460c9c046800306de0dcc061804901020334058c00b007502362828549073a04b404640818162146a00dc37706f20c141bd81d50272006c0a380e70242020428382f90a15051e0a3839f05da11b200dc50d02420dc42a6801b0292071c22d4119800212e40f38118828f0dc41b7846108ca06bc22e404986360c8c151800106e2129425c84ad08d6012209cc37906f607541b8814b09ba12ec0e384808233000425284b109461274075801d038e013c078c395007d03a60f280e7848a052c090850881c706240e940e186e201c423140c382760dbc1b980f10aa209140f240bf85f2119a058c3230636144c15180b10771020e04180e701ca140a041c0830a21023604684da816314741478500811b0484234408381d61402040c371092d01de1b785dc80a70484231405181e60322017c02f0085012e1b8843a80930a3c249404789860354288403786e216e200dc51d01aa132a001c32306360dbc17882f505fe0a7a000c36f000201440268053000613ac25e84f50b9e17740bd40038002014c026805101620dc41b783730006073c00d8037008e012429985450aa204ec1d3404980360dc41b98479008e02c4000805100a6000c01b801b009a073c1b8831b06de0c9409d84d70a6e14b41628049044e100429840498002014c0018047027614bc0c5852a808f02c400080530006006c04a83710a26134c28d8517008e123410d81e8808f02c400080530006025428b851306360c940c58226806f0dbc17880e30a420c0c29d401b800201340298003039e02c404a831b06e60c940708071008e04ec00d8545006e089c2a1821b08e900de0018001009a014c0e7801b0a82062c29c401b800600040268053008e091429e801b00ee153a00dc00100a6062c2a540038002014c02680b1012a0dc41b9801b000600dc0f18325063605dc115837106de14cc26b85370a5e130c10f85cf028e122a01bc325063605dc11583710101000e192831b02ee08ac0008053009a01440588095006e011c025813b0106012412280030a49020e04184c90b9e152a041c373017d01260d88544800702c404a8001009a014c01b804b0276011c02a801b0092055c122855109920b14001839709fd012e299852f098609142704047829612ec2e784dc806f146c25f8517048a173c28a401b864a0c6c0bb822b0002014c02880b1012a0dc41b7837305e217ec00d803700960c0c1de80470a49012e1b883730a5e152c09d8047843e11ca01bc00100a20dbc178804d006e0c0c26085250b9e11da01bc00106de02c42f4817700a6013401b83710a96131c1228541037e07440d3401b8a1e0c0c28b4003803602341c880c2800302c41b8836f008e000427885bb01c605ea000c047000202c404a81c501d2046402583a1074a10341ff83af07760f5c1f481eb01c60dbc1b881eb0b7604e40a6800300aa020c09d85d50a590536271814d0a6d04e61b8836706de126c288840f09a6146c28e8055010612540a1813883d71364289852b029b015409d80828007135c26d8003029907a60c5851883cb0dc41b981e3827611e20e2c047000202c404a80e101d201c408c804b074a0ffc1e385f4836704ec1b7837301e1052e26f824509b505262a88245029503a60a480e701d214ac071853682930254288851301c6052208cc37106de06cc2f3853d0be204620d9c36f05e2038c181853d03be14ea0a5c37106de171a070c37106de14ac29985bb048a14b2038c40f048a146a023c0b1012a01c4070804709f613a40d980e90095051e162852c808f)) (q (ReplayFast.packedGroup 6 0xfe0b78192805706dc01f820b00d200cc01581ec821f08e4243407785e601da040c2550101037606e81e081ef03dc0a0810e820b088c08840f186020bf41c140e98656041408181eb0419003e19a80e88013003c00480aa81df0e2417280f3061102b6056817a81ab03e40c640cd84760332069c25901a50336118823709090326064858700f6157a064c07300ea1562060c259092102e60e580ef01e102c61c4818a80fb085403c807f00f900161c5800502f902560e181bd04a6025204cc0c10199008614a80ba8017002c2b580750aa5002e2bd856b001615e410d800b013202c405c8113086d002e010800b0af90266010857d0132002e0cf85770322002c2ba40998ade048c01085790afa03542b8811b06b2109a010c1a30af2068412d85768017096c2bc819b0ae6055415281dd003615b413d8021013215bc0fc803b0192002c05d8289049605e420e83d3026a045212dc25d0af507360e6825a850f04442df827d806201a2089c1130319089e1a9822680d700cc03541e384fa078a131c1f104c506ce1c481b284f715b413d8572843f0fd40ea40c5818a04020d7c1af043d0a1619e837104a20e0a01bc03702b2000a140c11b0b15097e08d857e845f047c14040a982b6060a003c0a9000e02b607c803100e10266146809902f1001600280ac826f096412f40e78666039c186830b045d044e1968321044d022e08d808b022604da141c32102210a0608e85ae84ff05c40c9427d823a046c2ca423f85ca0e240798306840b05c40f2414b859e052a0f6c2df03d90276174809c838f09440e341d38026074a045c11b01150276137809d019502be057823e83df0dc4123820503dd085610a807b00e6158206ec00f01b909de09a841e806f00dc001427386a2091c197426981fa03fc00a42478206041400a420786a6081c082832e80af015c02c832e847f0d0c247422386420d820a5c2690295076e16781da8213042420f41db86b60fd40ed40d38462034c12340e3869a08fc07141fb83f609641114115822a0aba0c9c2e30325092e1358084827f0b8c1254131867609ac09f4109826210a2083c0c1020e042400a425b82b206f2127c171049d0886173822083d30ad40f440e1856a03820afc15f011107060ac81c0849f0b8c13582b10111073e15e81ce827b04f41fc424d86a204a20fac389060905760ae81f4849709ac15880ca848b0e1415e822881d303a40a44029834a00a40d4422f882a04e2115c15f02b20222110c16f03c908761c4821c838b0ce40e2421f880a0d6a10ec0f302a107b612981ec83ab0a9c0ea421784da0b7406540fb81f603020f0c03100d503ae0a18474815f0d1c1a2849880fb01f42aa408b811603ac0574093812602aa078c04f03c203c210ac55b00ea162209dc2d50275083e177820e842309a41678138841f0a8418e829c841b0b8c04440ed869e014a041c2e90146020c08840b384d60a7a04cc08b079a0f4c07685cd022a02640598131055d07e601d800b017107d60af832e82eb00cc0ba8213035107ce1a1835a83df0d4c19741ed836e075a0f2c26b03c907ae0b48173002907a61a58053870e014a0f3c11d0b590796159808883c7169c08f85b0827b045c09e41db84d204e2090c12107c5039e198835b080a080c07383110271034e1f383ed04bd031e0698093018d074e00881d3040201a20eac2d103a1074e139813f86a20cba080c101027d07461338138828f07e41178146839f0e1402941c981020ca404441c783fe02020e2c387070504b609683fc83670b8c18440838656020a074c11701d106c61a68360816b09440ff80b4835f0f74101813b062604f20c9c2b9011106361a98126819303e4064418b867e0e0a0c4c1710701053e18b838281bb0024053403f84a6023200fc04f003e072c01f401d84ee0072021c5cb0056037406c804300da095419e814e82f703e4088414f829e0e0a047c2df011d05de136808882af0bfc07a406d80d201b402b811082a708f40fe85c08227044c1db414d84aa02d2095c3850451048e09183210255052e1b482c6821f0cdc0874149866a08420a3c335041d04f619a820c82770ccc13e4139866609fa096c40707ed039e20980e682430f2c1e0411987e20fba08bc3f107c104561f583fa82270ffc1e140ed881a0eca074c41706e9039e208837481c70e141f240e186720d8a06ac33906c9032e19d828281930cfc08a40c386de0b2a060c373027902fe19c835c816b0cf410b409586e2092a047c36f059902361b8824c81130cec140408586760a12041c33b050d020619e821480ef0dbc1644071867e044a02ac33f022d014e19c835e80a30dc41274001800212e2024c0010969011e00084b2808300042584027800212a2012c0010955008e00084b6803b09d400a401b804e00ea001c01b0006000401184a08037006c0018001004612aa00dc5b70006007400d8023000212bc0d984b8803b000c000801d004612ba00ec00300360074011c327063600ec00581270171007609d8041000201dc258837b06e20de41b9849d03aa071c235846e8037000c04a8001094e006c0128023099a021425f401b8002025401d84a6800f024405540038b6e0004193831b06de0dcc192800709da13cc25084e701d6000c0a984fb0196035406481e709ca12f4067801d0036) (ReplayFast.packedGroup 6 0x8ac003820d006a003418081bd050a067c0078003000e0b8c1158035020e058c00582190036170c063802d00f2008c0c38005004e10a2002c5a30b4e16042c785990b42013c0ef80e50009002e00d80ef0052090c0e7832100160082013c075023e158a011c5a900ea159a010c0dd00e5003e0cf833b03de03b4048400385c608ac19d800706e208340b18035001a0c0414281bd01e209240cf80030b6a021408380ef0b860a14016803b0016038c02d805d08520074010807f0836003c11d8060801f0db400781330905007608e825e801703bc01d8029045a01c402e800b010e0ec41ef81490869002e01d802100fe0db4219800f0835000e0778107005a025c06e800301c600a4116805f0016007401080f708550086226803d08fd007607484488007025c02f810900c2000a006c2e303ea001e00082e3000e046c0ca800d04da09fc0cb811b042e01f40ac826d06de0cec02b85b500d5003617180070236085c2e28185041e0654112812b06a9001e0de81cd02bd000e229847d01ee1222000c01d000e03e412680b7015a0d4419f800101560acc1108155001a0c941b780890382000a00ec03702f6001a00ac36b0275001e13b8007088d0006000843e801b0cfc07c832f015a00542df4001800e0004223400781da0ad41a780070176048a003c103024d0006000800d047609dc0bd8279000202b40498101012e0004003803b01cd003616b841a800309dc06a801d04ee03e4000800d004205ec04b800703360102010c21d06ae05ec04b85bf00620cfc0038279013200440158059004e03540668243016216cc07e80a2803b00341758277000205ec04d80970b7e00c407c833f000e00bc011815300420102006c007013e09dc000821d02f6026c04b85bf006203e419f8007005e0194100800d00f6008402082e1003900860108188808302bc11d81db08850076003836f018a00740228189011a01dc1a08081045a0d6c20284090232080c07980e703a203ac09b8492804f0dbc05f40238136023c01740218036008a006c23d03fa089a000c21d0002035413b4001800205ec13b400184f20d5c15f82770b7e0004066824301f20cfc1a88099049a0164148801b008e0cba000c2770b7e026c07c8357067e09e415f835102520a4c01082910036064400682eb04aa05b409e80670312067400080490082076405182fb072e009a006c0a1013616fc1a880f9067e04f403d8201001a0582047c255011e05ac0da80d703ad02c615f80b10b6501de0bf807681ff0c6c0a740fd843e07ca05fc27104e5023e13a808e813b027405f40f385aa048204fc435013e10ca074c03d089d037e0f8842e81b304cc214404586de05e2016c02d00890306060843d05a604d2068c1c700f602d2060c2d5026902060fb81a480cf019c040813c80f7059c09e407380e601ea009c5ab00ea15a2006c00d002605740aa836f037d01de0ad807680ff11c401e844a80f301e42d280750ac901e603c807f0ab902360dc808c8167160c2ce80d10b35023e0da808e802b080400a40b189260964247408984d604c41bc8088805f09a401740a78506014a019c03300290046008800d00d1029609682108147030424b40838146020c088816902e609a204fc2350229027615d814a813303e4143403b828600ea022c0d9008902461218028810b0cac07e80ff03d6064a01dc145089500260888071001209f2017c13d00e1005602b8068800f001c017844505561102003c007054a09ac00a8171010a006c003802f002a0a94135817102360d4401d82f1053500ee00382a504d600540b880850132069c0bf820506f202dc0c680a504ed0056003809d02e600ec003809d02e605a412383510252001c017809901220d5c121835104d60cec04e817302d202dc0878047002a015c03e409d800e00bc04c809104d60d5c15280850486006c0d5409184d60d441528181016602dc04e81eb0122044a04ec18b01090266003802f044207da048c33b06de09b410340378b86048a014c183005100be0178007054a0594091402f86a20a94003817d01d20cec13582e303ca05cc09f802f013e0554127825705c6079401b80b0805f0a9400382e303ca05f4074802f01220b8c11f80f3013a0bbc04c80de81230b8c0f28173027e0d440538091024905f601f831d054a03a4093400f85b2003a055c32b015505961718091017502ae18e8126800f001c21f82a90881001e0b28277043a001a046c1ff04a20232003c35102f602b4003817d0155067e16d82ef0609066e1a8812683230cf41b881ff065d063619e820104e5062e00d81a682eb05d40d34189801a074a014c1a9005200ea09ec0670279043e119810e82fb040c0944165887e0ab4222413d80ca0052040c201010104ee12c8260822b059408a830d061e04f409d4179803a0cba040c16b010105060a082810b19030e17080c2822b0b5408a4177845e168205fc2bb02e2090405f837d06fe07220a5c31d063e09040c4409184de0244065412d825a052a00fc0cf003d05be176844282ab0dc4197820b04120052002c28d000901ce03a80730aad01ee2c2807b0ab9050608f81e680c308dc244405f80c2017c2284135885a0486168843081ef052409080f6815f0d5c057411b85ba05da082c387020904560b28235035d044e13582f10531))) (q (q (ReplayFast.packedGroup 4 0x31c04b82f300060904116801102ea025415280c304ca00d622280c1087e04e41fc811904c610ca015c023000a0904001803500620cb4015811100e200240508068806b008c2de800103d202f4007c033004d000e011838702a2000c00740338066078a014c029088100ce12c84368063014421d402f836e10ea016c249087500ae105843a80170c9c00540238046111a006c0230115002e005800c8043094c21d400b80160ce4223400b867e09da001c2b705c600840e7800b063e00ac0018050805702740108256802b006c0534005870e08a415e8005020a00b404d8097070e08a415d8445005600540d88419087e10a421b81d507e60fe41a48117005e03440fd843a805b10642148005070e0d841908071020a00c411482bb012606c407a85cb005900be21b8147086900b620d843700de08c40594005883e1064002402b81c2110200ac387002a06c421b4015805610d41c3836106420174038831f029a02d420f843308760cdc0868245088a07c416980148057018c1c3836106420174038841e805305bc2224027800210a2011c00101b1008615b8053063a00fa007c08301e900361958321042600ca005c38701fe014a003c001083e0016097842880070b8c11581bb000e06cc17180050196000c002c2e3045609b40de400385c6) (ReplayFast.packedGroup 3 0x6b400080d30845002601185bd000600040f480bd0065000e011838702a200141208003001603d40048321039d002e011838702a20014025802b0482006c02a81110022010c1968095005e008c002800103d20154120806d002e029c0ce81110016087417980cf017a042c010800d004e007408e85910b2e02e42c94021804608740028003087e00040f480a7054a02f41168141006a099c212401b80460e1c0a881e9043a0bcc07d8003009600ac0d680970036036c06381c5004200b40fb803700e20c84195805301860a94222843f0052032405280de806f008c10e838702a200140fb85bd03d200ac054801b01f6)) (q (ReplayFast.packedGroup 2 0x34005800f002216842ae8581051a006402680390b520e640cc819d02ae0e6c2cf801f0b45004608f8428801f163c03a8562801b008c00281e90b7a02a40c7800f00a60c7c018400b8046000c2de8009002607a422080bd085210dc0bb806f051e163a004c023000a068c00a4003804600242de802b0006) (ReplayFast.packedGroup 0 0x70002008c0018387000a07a405e81510012110401280730086))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10894 : (runProg 5 (evenMask 217) (s10894,get4 s10894 0) p10894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h79 h80 h84 h94 h96 h100 h103 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u14 := (R (R (R (R (R Z4920 u20 20) u63 63) u78 78) u84 84) u127 127)
  have u48 := (R (R (R (R (R Z5177 u20 20) u63 63) u84 84) u112 112) u127 127)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have good : Claims4 f s10894 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2117 121),Z3833,(R u1 Z7 1)⟩,⟨(R u14 Z609 14),Z2607,(R (R Z5731 u63 63) u127 127),(R u14 Z609 14)⟩,⟨(R u121 Z1274 121),Z2913,Z6404,(R u121 Z1274 121)⟩,⟨(R u100 Z1799 100),(R u126 Z3207 126),(R (R Z6908 u75 75) u95 95),(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z45 1),Z2208,(R (R Z5088 u20 20) u84 84),(R u1 Z45 1)⟩,⟨Z907,Z2664,(R Z5968 u77 77),Z907⟩,⟨Z1358,(R u121 Z2957 121),Z6508,Z1358⟩,⟨(R u100 Z1863 100),Z3384,(R (R Z7258 u75 75) u95 95),(R u100 Z1863 100)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R u100 Z2282 100),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1023,Z2722,Z6060,Z1023⟩,⟨(R u62 Z1507 62),Z3018,Z6656,(R u62 Z1507 62)⟩,⟨(R Z1922 u69 69),Z3570,(R Z1922 u69 69),(R Z1922 u69 69)⟩⟩,⟨⟨(R u14 (R u12 Z453 12) 14),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z5483,(R u14 (R u12 Z453 12) 14)⟩,⟨(R u7 Z1132 7),(R u126 Z2807 126),(R Z6228 u75 75),(R u7 Z1132 7)⟩,⟨Z1706,(R Z3120 u92 92),(R Z6760 u75 75),Z1706⟩,⟨(R u7 Z1987 7),Z3713,(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z2126 121),Z3863,(R u65 Z21 65)⟩,⟨Z811,Z2613,(R (R Z5788 u63 63) u127 127),Z811⟩,⟨(R u121 Z1280 121),Z2930,(R Z6440 u111 111),(R u121 Z1280 121)⟩,⟨(R u100 Z1848 100),(R u126 (R u96 Z3305 96) 126),(R Z7049 u75 75),(R u100 Z1848 100)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z2240 u75 75) u111 111),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R u65 Z65 65)⟩,⟨(R Z912 u84 84),Z2668,Z5988,(R Z912 u84 84)⟩,⟨(R (R Z1391 u75 75) u92 92),(R u121 Z2961 121),(R Z6572 u95 95),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u100 Z1869 100),Z3390,(R (R Z7263 u75 75) u95 95),(R u100 Z1869 100)⟩⟩,⟨⟨(R u7 Z305 7),Z2326,(R (R Z5207 u63 63) u127 127),(R u7 Z305 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z2766,(R Z6092 u111 111),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z1574 u15 15) u32 32),(R u57 Z3034 57),Z6672,(R (R Z1574 u15 15) u32 32)⟩,⟨Z1931,Z3613,Z1931,Z1931⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R u57 Z2512 57),(R (R Z5502 u63 63) u127 127),(R (R Z488 u76 76) u78 78)⟩,⟨(R u7 Z1145 7),(R u126 Z2816 126),(R Z6248 u77 77),(R u7 Z1145 7)⟩,⟨(R u100 Z1741 100),(R u62 (R u57 Z3129 57) 62),(R Z6855 u95 95),(R u100 Z1741 100)⟩,⟨(R u7 Z1995 7),Z3754,(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2162 u46 46),Z3874,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z2643,(R (R Z5815 u63 63) u127 127),(R u65 Z840 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R u57 Z2942 57),(R Z6460 u95 95),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z1853 100),Z3325,(R Z7219 u75 75),(R u100 Z1853 100)⟩⟩,⟨⟨(R u65 Z69 65),(R u48 (R u12 Z2249 12) 48),(R (R Z5145 u20 20) u84 84),(R u65 Z69 65)⟩,⟨(R (R Z940 u3 3) u20 20),Z2693,Z6012,(R (R Z940 u3 3) u20 20)⟩,⟨(R u28 Z1398 28),(R u62 (R u57 Z2966 57) 62),(R Z6588 u95 95),(R u28 Z1398 28)⟩,⟨Z1888,Z3454,(R (R Z7602 u95 95) u111 111),Z1888⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z2380 126),(R (R Z5381 u63 63) u127 127),(R u7 Z340 7)⟩,⟨Z1079,(R u62 Z2783 62),(R Z6184 u75 75),Z1079⟩,⟨(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R u121 Z3059 121),(R Z6708 u111 111),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96)⟩,⟨Z1957,Z3647,Z1957,Z1957⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R u121 Z2544 121),(R (R Z5541 u63 63) u127 127),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1206 u32 32),(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z6268 u77 77),(R Z1206 u32 32)⟩,⟨(R u100 Z1752 100),(R u126 (R u121 Z3156 121) 126),(R Z6892 u95 95),(R u100 Z1752 100)⟩,⟨(R u48 Z2044 48),Z3763,(R u48 Z2044 48),(R u48 Z2044 48)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2189,Z3881,(R u1 Z36 1)⟩,⟨(R Z888 u20 20),Z2660,(R (R Z5868 u63 63) u127 127),(R Z888 u20 20)⟩,⟨Z1341,(R u121 Z2950 121),Z6480,Z1341⟩,⟨(R u100 Z1858 100),Z3352,(R (R Z7229 u75 75) u95 95),(R u100 Z1858 100)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u12 Z2258 12),(R (R Z5168 u20 20) u84 84),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u100 Z2704 100),Z6028,(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1459,(R u126 (R u121 Z2992 121) 126),Z6632,Z1459⟩,⟨Z1914,Z3505,Z1914,Z1914⟩⟩,⟨⟨(R u65 Z422 65),(R u48 Z2402 48),Z5427,(R u65 Z422 65)⟩,⟨Z1114,(R u62 Z2792 62),(R Z6208 u75 75),Z1114⟩,⟨(R u65 Z1692 65),(R u28 Z3091 28),Z6743,(R u65 Z1692 65)⟩,⟨Z1976,Z3691,Z1976,Z1976⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z2560,(R (R Z5565 u63 63) u127 127),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 Z1265 121),Z2884,(R (R Z6284 u77 77) u111 111),(R u121 Z1265 121)⟩,⟨(R (R Z1788 u3 3) u36 36),(R u126 Z3197 126),Z6897,(R (R Z1788 u3 3) u36 36)⟩,⟨(R u57 Z2086 57),Z3782,(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2119 121),Z3854,(R u1 Z16 1)⟩,⟨(R (R Z625 u5 5) u15 15),Z2608,(R (R Z5752 u63 63) u127 127),(R (R Z625 u5 5) u15 15)⟩,⟨(R u121 Z1276 121),Z2914,(R Z6416 u95 95),(R u121 Z1276 121)⟩,⟨(R (R Z1817 u67 67) u103 103),(R u126 (R Z3210 u94 94) 126),(R Z6913 u75 75),(R (R Z1817 u67 67) u103 103)⟩⟩,⟨⟨(R u65 Z62 65),Z2212,(R (R Z5093 u20 20) u84 84),(R u65 Z62 65)⟩,⟨Z908,Z2665,Z5976,Z908⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),(R u121 Z2958 121),Z6512,(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,⟨(R u100 Z1864 100),Z3385,(R (R Z7260 u75 75) u95 95),(R u100 Z1864 100)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z2291 u76 76) u112 112),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R Z1049 u5 5),Z2731,(R Z6068 u95 95),(R Z1049 u5 5)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R u57 Z3020 57),Z6660,(R u62 (R u14 Z1510 14) 62)⟩,⟨(R (R Z1923 u69 69) u103 103),Z3585,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩⟩,⟨⟨(R u12 Z456 12),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R Z5487 u63 63) u127 127),(R u12 Z456 12)⟩,⟨(R u7 Z1137 7),(R u126 Z2809 126),(R Z6232 u75 75),(R u7 Z1137 7)⟩,⟨Z1712,(R Z3121 u92 92),(R Z6809 u95 95),Z1712⟩,⟨(R u7 Z1990 7),Z3715,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z2128 121),Z3866,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z2620,Z5792,(R u1 Z814 1)⟩,⟨Z1288,(R u57 Z2938 57),Z6444,Z1288⟩,⟨(R u100 Z1849 100),Z3318,(R Z7202 u75 75),(R u100 Z1849 100)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z2241 u75 75) u111 111),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),Z2671,(R Z5996 u95 95),(R Z913 u84 84)⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),(R u121 Z2962 121),(R Z6576 u95 95),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨(R u100 Z1870 100),Z3425,(R (R Z7264 u75 75) u95 95),(R u100 Z1870 100)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R Z2344 u77 77) u111 111),(R (R Z5234 u63 63) u127 127),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨(R Z1074 u69 69),Z2767,Z6100,(R Z1074 u69 69)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R u121 Z3046 121),(R Z6680 u111 111),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨Z1937,Z3620,Z1937,Z1937⟩⟩,⟨⟨(R Z491 u78 78),(R u121 Z2535 121),(R (R Z5505 u63 63) u127 127),(R Z491 u78 78)⟩,⟨(R u7 Z1146 7),(R u126 Z2818 126),(R Z6252 u77 77),(R u7 Z1146 7)⟩,⟨Z1743,(R u62 (R u57 Z3130 57) 62),(R Z6884 u75 75),Z1743⟩,⟨(R u7 Z1996 7),Z3756,(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2177,Z3875,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z2646,(R (R Z5831 u63 63) u127 127),(R u65 Z843 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u57 Z2945 57),Z6468,(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z1854 100),Z3326,(R Z7222 u75 75),(R u100 Z1854 100)⟩⟩,⟨⟨(R u65 Z70 65),(R u12 Z2252 12),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u65 Z70 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R u100 Z2695 100),Z6016,(R (R Z941 u3 3) u20 20)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R u62 (R u57 Z2970 57) 62),(R (R Z6592 u95 95) u111 111),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R Z1897 u5 5),Z3489,(R Z7849 u111 111),(R Z1897 u5 5)⟩⟩,⟨⟨(R u7 Z341 7),(R u126 Z2382 126),(R (R Z5417 u63 63) u127 127),(R u7 Z341 7)⟩,⟨Z1103,(R u62 Z2786 62),(R Z6188 u75 75),Z1103⟩,⟨Z1659,(R u121 Z3060 121),Z6713,Z1659⟩,⟨Z1971,Z3649,Z1971,Z1971⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R u121 Z2547 121),Z5551,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u96 Z1223 96),(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6272 u77 77),(R u96 Z1223 96)⟩,⟨(R u100 Z1754 100),(R u126 (R u121 Z3157 121) 126),Z6893,(R u100 Z1754 100)⟩,⟨(R Z2053 u36 36),Z3775,(R Z2053 u36 36),(R Z2053 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2196,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u1 Z38 1)⟩,⟨Z895,Z2661,Z5906,Z895⟩,⟨(R u28 Z1346 28),(R u121 Z2954 121),(R Z6484 u111 111),(R u28 Z1346 28)⟩,⟨(R u100 Z1859 100),Z3372,(R Z7234 u75 75),(R u100 Z1859 100)⟩⟩,⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R u48 (R u12 Z2261 12) 48),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u100 Z2706 100),(R Z6036 u75 75),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1461,(R u126 (R u121 Z2996 121) 126),Z6636,Z1461⟩,⟨(R (R Z1919 u69 69) u103 103),Z3519,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z2427 u15 15) u63 63),Z5456,(R (R Z436 u75 75) u77 77)⟩,⟨Z1115,(R u126 Z2800 126),(R Z6212 u75 75),Z1115⟩,⟨(R u65 Z1698 65),(R Z3092 u64 64),Z6744,(R u65 Z1698 65)⟩,⟨(R u7 Z1981 7),Z3696,(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z2576,(R (R Z5583 u63 63) u127 127),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u121 Z1268 121),Z2888,(R Z6292 u77 77),(R u121 Z1268 121)⟩,⟨(R (R Z1790 u3 3) u36 36),(R u126 Z3198 126),(R Z6898 u111 111),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u57 Z2095 57),Z3799,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2121 121),Z3859,(R u1 Z17 1)⟩,⟨(R u14 Z657 14),Z2610,Z5759,(R u14 Z657 14)⟩,⟨(R u121 Z1277 121),Z2925,Z6428,(R u121 Z1277 121)⟩,⟨(R u100 Z1845 100),(R u126 Z3301 126),(R (R Z7044 u75 75) u95 95),(R u100 Z1845 100)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z2237 u75 75) u111 111),(R (R Z5097 u20 20) u84 84),(R u65 Z63 65)⟩,⟨Z910,Z2666,Z5980,Z910⟩,⟨(R (R Z1389 u92 92) u95 95),(R u121 Z2959 121),(R Z6524 u111 111),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u100 Z1865 100),Z3386,(R (R Z7261 u75 75) u95 95),(R u100 Z1865 100)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z2310,(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R (R Z296 u69 69) u72 72)⟩,⟨Z1058,Z2735,Z6076,Z1058⟩,⟨(R u62 (R u14 Z1520 14) 62),(R u57 Z3021 57),(R Z6664 u111 111),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z1924,Z3609,Z1924,Z1924⟩⟩,⟨⟨Z476,Z2507,Z5499,Z476⟩,⟨(R u7 Z1141 7),(R u126 Z2813 126),(R Z6240 u77 77),(R u7 Z1141 7)⟩,⟨Z1729,(R Z3123 u92 92),(R Z6852 u95 95),Z1729⟩,⟨(R u7 Z1992 7),Z3716,(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z2157 u46 46),Z3868,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z2623,(R (R Z5795 u63 63) u127 127),(R u1 Z817 1)⟩,⟨(R u28 Z1300 28),(R u57 Z2939 57),Z6448,(R u28 Z1300 28)⟩,⟨(R u100 Z1851 100),Z3319,(R (R Z7206 u75 75) u95 95),(R u100 Z1851 100)⟩⟩,⟨⟨(R u65 Z67 65),Z2242,(R (R Z5142 u20 20) u84 84),(R u65 Z67 65)⟩,⟨(R Z916 u84 84),Z2677,Z6004,(R Z916 u84 84)⟩,⟨(R (R Z1393 u75 75) u95 95),(R u121 Z2963 121),(R Z6580 u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z1871,Z3427,(R Z7492 u95 95),Z1871⟩⟩,⟨⟨(R u7 Z335 7),(R Z2346 u77 77),(R (R Z5276 u63 63) u127 127),(R u7 Z335 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z2770,Z6124,(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R u121 Z3047 121),Z6688,(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨Z1951,Z3644,Z1951,Z1951⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R u121 Z2538 121),(R (R Z5507 u63 63) u127 127),(R (R Z492 u76 76) u78 78)⟩,⟨(R u7 Z1148 7),Z2826,(R (R Z6260 u77 77) u95 95),(R u7 Z1148 7)⟩,⟨(R u100 Z1749 100),(R u62 (R u57 Z3131 57) 62),Z6887,(R u100 Z1749 100)⟩,⟨(R u7 Z1997 7),Z3759,(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2183,Z3876,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z849 65),Z2649,(R (R Z5834 u63 63) u127 127),(R u65 Z849 65)⟩,⟨(R Z1339 u94 94),(R u57 Z2948 57),Z6472,(R Z1339 u94 94)⟩,⟨(R u100 Z1855 100),Z3328,(R (R Z7224 u75 75) u111 111),(R u100 Z1855 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u48 Z2254 48),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u65 Z71 65)⟩,⟨(R Z943 u3 3),(R u100 Z2700 100),(R Z6020 u111 111),(R Z943 u3 3)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R u62 (R u57 Z2971 57) 62),(R Z6596 u95 95),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z1903,Z3501,Z1903,Z1903⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z2391 126),Z5420,(R u1 Z398 1)⟩,⟨Z1105,(R u62 Z2789 62),(R Z6192 u75 75),Z1105⟩,⟨(R u1 Z1663 1),(R Z3069 u127 127),(R Z6731 u75 75),(R u1 Z1663 1)⟩,⟨Z1974,Z3651,Z1974,Z1974⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R u121 Z2550 121),(R (R Z5558 u63 63) u127 127),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z6276 u77 77),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z1763,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6894,Z1763⟩,⟨(R u100 Z2068 100),Z3776,(R u100 Z2068 100),(R u100 Z2068 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2202,(R (R Z5082 u20 20) u84 84),(R u1 Z41 1)⟩,⟨Z897,Z2662,Z5956,Z897⟩,⟨(R u28 Z1347 28),(R u121 Z2955 121),Z6492,(R u28 Z1347 28)⟩,⟨(R u100 Z1861 100),Z3373,(R Z7244 u75 75),(R u100 Z1861 100)⟩⟩,⟨⟨(R u14 Z267 14),(R u100 Z2270 100),(R (R Z5180 u20 20) u84 84),(R u14 Z267 14)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u100 Z2709 100),(R Z6040 u77 77),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R u126 (R u121 Z2997 121) 126),(R Z6644 u111 111),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R (R Z1920 u69 69) u103 103),Z3524,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩⟩,⟨⟨Z440,(R u48 Z2459 48),Z5459,Z440⟩,⟨Z1118,(R u126 Z2803 126),(R Z6216 u75 75),Z1118⟩,⟨(R u65 Z1703 65),Z3118,(R (R Z6755 u75 75) u95 95),(R u65 Z1703 65)⟩,⟨(R u7 Z1984 7),Z3708,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z2581,(R (R Z5586 u63 63) u127 127),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u121 Z1270 121),Z2908,(R Z6368 u95 95),(R u121 Z1270 121)⟩,⟨(R Z1791 u3 3),(R u126 Z3201 126),Z6899,(R Z1791 u3 3)⟩,⟨(R u121 Z2112 121),Z3805,(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u121 Z2125 121),Z3861,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R u14 Z678 14) u16 16) u46 46),Z2611,(R (R Z5760 u63 63) u127 127),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨(R u121 Z1279 121),Z2926,Z6432,(R u121 Z1279 121)⟩,⟨(R u100 Z1846 100),(R u126 (R u96 Z3303 96) 126),(R Z7048 u75 75),(R u100 Z1846 100)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z2238 u75 75) u111 111),(R (R Z5100 u20 20) u84 84),(R u65 Z64 65)⟩,⟨(R Z911 u84 84),Z2667,Z5984,(R Z911 u84 84)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R u121 Z2960 121),Z6532,(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨(R u100 Z1867 100),Z3388,(R (R (R Z7262 u75 75) u95 95) u111 111),(R u100 Z1867 100)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z2316 u46 46),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1070 u69 69) u87 87),Z2740,Z6084,(R (R Z1070 u69 69) u87 87)⟩,⟨Z1564,(R u57 Z3032 57),Z6668,Z1564⟩,⟨Z1928,Z3610,Z1928,Z1928⟩⟩,⟨⟨Z486,(R u57 Z2509 57),Z5500,Z486⟩,⟨(R u7 Z1143 7),(R u126 Z2815 126),(R Z6244 u77 77),(R u7 Z1143 7)⟩,⟨(R u100 Z1740 100),Z3124,(R Z6854 u95 95),(R u100 Z1740 100)⟩,⟨(R u7 Z1993 7),Z3735,(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2159 u46 46),Z3873,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z2632,(R (R Z5810 u63 63) u127 127),(R u1 Z823 1)⟩,⟨Z1313,(R u57 Z2940 57),Z6452,Z1313⟩,⟨(R u100 Z1852 100),Z3322,(R (R Z7218 u75 75) u95 95),(R u100 Z1852 100)⟩⟩,⟨⟨(R u65 Z68 65),(R u48 Z2243 48),(R (R Z5144 u20 20) u84 84),(R u65 Z68 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2690 u20 20) u36 36),Z6008,(R (R Z938 u3 3) u20 20)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R u121 Z2964 121),(R Z6584 u95 95),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z1879,Z3443,(R Z7598 u95 95),Z1879⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2347 u77 77) u111 111),(R (R Z5372 u63 63) u127 127),(R u7 Z338 7)⟩,⟨Z1076,(R u62 Z2777 62),(R (R Z6172 u75 75) u77 77),Z1076⟩,⟨(R u96 (R u80 Z1652 80) 96),(R u121 Z3048 121),(R Z6692 u111 111),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z1954,Z3645,Z1954,Z1954⟩⟩,⟨⟨(R u12 Z503 12),(R u121 Z2542 121),Z5534,(R u12 Z503 12)⟩,⟨(R u7 Z1149 7),Z2852,(R Z6264 u77 77),(R u7 Z1149 7)⟩,⟨(R u100 Z1750 100),(R u126 (R u121 Z3155 121) 126),Z6888,(R u100 Z1750 100)⟩,⟨Z2030,Z3762,Z2030,Z2030⟩⟩⟩,⟨⟨⟨Z35,Z2185,Z3878,Z35⟩,⟨Z864,Z2658,(R (R Z5836 u63 63) u127 127),Z864⟩,⟨(R (R Z1340 u92 92) u94 94),(R u121 Z2949 121),Z6476,(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z1857 100),Z3351,(R Z7226 u75 75),(R u100 Z1857 100)⟩⟩,⟨⟨Z141,(R u48 (R u12 Z2255 12) 48),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z141⟩,⟨Z958,Z2703,Z6024,Z958⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R u62 (R u57 Z2972 57) 62),(R Z6600 u95 95),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z1905,Z3503,Z1905,Z1905⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z2396 u78 78) u112 112),Z5423,(R u65 Z421 65)⟩,⟨Z1108,(R u62 Z2790 62),(R (R Z6200 u75 75) u95 95),Z1108⟩,⟨(R u1 Z1672 1),Z3071,(R Z6739 u95 95),(R u1 Z1672 1)⟩,⟨Z1975,Z3663,Z1975,Z1975⟩⟩,⟨⟨(R u12 Z555 12),(R u121 Z2551 121),Z5562,(R u12 Z555 12)⟩,⟨(R u57 Z1242 57),Z2878,(R Z6280 u77 77),(R u57 Z1242 57)⟩,⟨Z1765,(R u126 Z3195 126),Z6896,Z1765⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z3778,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2207,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),(R u1 Z42 1)⟩,⟨Z899,Z2663,(R Z5964 u75 75),Z899⟩,⟨(R u28 Z1349 28),(R u121 Z2956 121),(R Z6500 u95 95),(R u28 Z1349 28)⟩,⟨(R u100 Z1862 100),Z3382,(R (R Z7257 u75 75) u95 95),(R u100 Z1862 100)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z2276 100),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R Z270 u5 5)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z2714 u84 84),Z6056,(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1498 u77 77) u94 94),(R u126 (R u121 Z2998 121) 126),Z6652,(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R Z1921 u69 69) u103 103),Z3550,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z452 12) 14),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R Z5480 u63 63) u127 127),(R u14 (R u12 Z452 12) 14)⟩,⟨(R Z1126 u94 94),(R u126 Z2806 126),(R (R Z6224 u75 75) u111 111),(R Z1126 u94 94)⟩,⟨(R u65 Z1704 65),(R Z3119 u92 92),(R Z6759 u75 75),(R u65 Z1704 65)⟩,⟨(R u7 Z1986 7),Z3710,(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z2582,(R (R Z5716 u63 63) u127 127),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u121 Z1271 121),Z2911,(R Z6392 u111 111),(R u121 Z1271 121)⟩,⟨(R u100 Z1794 100),(R u126 Z3202 126),(R Z6904 u75 75),(R u100 Z1794 100)⟩,⟨(R u121 Z2115 121),Z3823,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10894 ok10894)
