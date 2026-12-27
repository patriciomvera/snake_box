import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109959619477576) (lf 90117) (lf 90117)) (node (lf 3691421747) (lf 6051198665889813790732) (lf 3691421747) (lf 3691421747)) (lf 1603338648727093284) (lf 3408249)) (node (node (lf 139275) (lf 1080990362460094566) (lf 139275) (lf 139275)) (node (lf 125907571875973) (lf 8781532965983954173972) (lf 125907571875973) (lf 125907571875973)) (lf 132507192107185) (lf 128653330300956)) (node (node (lf 120409073868947) (lf 1130493676758532122) (lf 120409073868947) (lf 120409073868947)) (lf 1495239061920104460) (lf 3187075) (lf 8265096193911231774748)) (node (node (lf 96768164659336) (lf 1130514569895690302) (lf 96768164659336) (lf 96768164659336)) (lf 12691792317210438565960) (lf 3473717) (lf 125352379449396))) (node (node (node (lf 1597587) (lf 125352782102604) (lf 1597587) (lf 1597587)) (node (lf 1414164371814629418) (lf 7010456379322219577356) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1108016365720617126) (lf 5100699659)) (node (node (lf 3288604689) (lf 1130514566271811592) (lf 3288604689) (lf 3288604689)) (node (lf 127008023044291) (lf 909820588183601184) (lf 127008023044291) (lf 127008023044291)) (lf 2007251) (lf 116561655005256)) (node (node (lf 8117414155484147122316) (lf 138000520839200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101553310987325458780586000) (lf 3260685) (lf 85770363666460)) (node (node (lf 1053944578930204834) (lf 138002266128458) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14832853149) (lf 3260743) (lf 116556286296118))) (node (node (node (lf 13221568645) (lf 1053958869091172436) (lf 13221568645) (lf 13221568645)) (node (lf 1564735) (lf 765688908372852748) (lf 1564735) (lf 1564735)) (lf 1630361895557480490) (lf 8053686283)) (node (node (lf 10182981046450943836164) (lf 1130514566540247052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729259970569) (lf 91266445148198) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 14630764634)) (node (node (lf 2886000675) (lf 1130525563267301412) (lf 2886000675) (lf 2886000675)) (lf 14698569923) (lf 3162395) (lf 981879284820557868)) (node (node (lf 95119232770189) (lf 666607513789169672) (lf 95119232770189) (lf 95119232770189)) (lf 1843297) (lf 3473749) (lf 128651317035062))) (node (node (node (lf 13422895236) (lf 1026943868396666976) (lf 13422895236) (lf 13422895236)) (node (lf 14161584323) (lf 7010456383720266088468) (lf 14161584323) (lf 14161584323)) (lf 69826572574827) (lf 1053967664244621323)) (node (node (lf 14429642899) (lf 1130534358286712852) (lf 14429642899) (lf 14429642899)) (lf 58829979623499) (lf 2007229) (lf 774704906270769180)) (node (node (lf 56628540203047) (lf 1130512369530224682) (lf 56628540203047) (lf 56628540203047)) (lf 48934106488855) (lf 3162411) (lf 954873077803057204)) (node (node (lf 4228243499) (lf 7305676339897124077576) (lf 4228243499) (lf 4228243499)) (lf 7181475939) (lf 3457381) (lf 8634112156672061128762)))) (node (node (node (node (lf 286727) (lf 117656200593484) (lf 286727) (lf 286727)) (node (lf 12550824099) (lf 7010429357724455305228) (lf 12550824099) (lf 12550824099)) (lf 9003074083391570215076) (lf 3219847)) (node (node (lf 385035) (lf 128651317149802) (lf 385035) (lf 385035)) (node (lf 1026930679425286276) (lf 7305703369191469744150) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507124990128) (lf 11543707692)) (node (node (lf 18143888236557) (lf 1130507970409906202) (lf 18143888236557) (lf 18143888236557)) (lf 5436465223) (lf 3252619) (lf 981870488727535644)) (node (node (lf 58827026571307) (lf 138001460822078) (lf 58827026571307) (lf 58827026571307)) (lf 1558297154224275530) (lf 3359035) (lf 128651317035060))) (node (node (node (lf 872488965) (lf 128650914381900) (lf 872488965) (lf 872488965)) (node (lf 105015911276715) (lf 855760899175350284) (lf 105015911276715) (lf 105015911276715)) (lf 57731273498697) (lf 128649974415371)) (node (node (lf 1543675923) (lf 1130534357481406472) (lf 1543675923) (lf 1543675923)) (node (lf 126458200121538) (lf 108857557303328) (lf 126458200121538) (lf 126458200121538)) (lf 2023635) (lf 13422805064)) (node (node (lf 1564823) (lf 138002668584992) (lf 1564823) (lf 1564823)) (lf 16107839688) (lf 3244303) (lf 1053936877918666796)) (node (node (lf 26941055131661) (lf 1130534362313244752) (lf 26941055131661) (lf 26941055131661)) (lf 1826911) (lf 3375437) (lf 1008926169741606966))) (node (node (node (lf 11074183301) (lf 116556689244244) (lf 11074183301) (lf 11074183301)) (node (lf 1432179320012849198) (lf 792710506137124876) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 131407411765419) (lf 1080980466318344203)) (node (node (lf 954848892909928580) (lf 1130485979774369812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333745161) (lf 909820589123387434) (lf 57730333745161) (lf 57730333745161)) (lf 8523800631) (lf 131956697071716)) (node (node (lf 15235063971) (lf 1130500274633703462) (lf 15235063971) (lf 15235063971)) (lf 1531272257522515988) (lf 3473693) (lf 8634103141776224976940)) (node (node (lf 130303739076749) (lf 5682272789415183171592) (lf 130303739076749) (lf 130303739076749)) (lf 6510338129) (lf 3342681) (lf 1053944574500241466))) (node (node (node (lf 614411) (lf 1053965466563592288) (lf 614411) (lf 614411)) (node (lf 15235375299) (lf 891794094777696276) (lf 15235375299) (lf 15235375299)) (lf 62129856897103) (lf 1080992560946429963)) (node (node (lf 50031738724379) (lf 1130494776001740822) (lf 50031738724379) (lf 50031738724379)) (lf 99740291233317385788735498) (lf 1126034063100707004) (lf 85767007682588)) (node (node (lf 88859811120685952352403462) (lf 1130525563669954602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1108007568553951382) (lf 3375405) (lf 8456339508)) (node (node (lf 7449600047) (lf 7305703361494888349704) (lf 7449600047) (lf 7449600047)) (lf 15369789635) (lf 3359083) (lf 1080966173204283450)))) (node (node (node (node (lf 286739) (lf 1053965465221333068) (lf 286739) (lf 286739)) (node (lf 169328347856916) (lf 7674512144379207122956) (lf 169328347856916) (lf 169328347856916)) (lf 61029942616103) (lf 1080949679992307723)) (node (node (lf 9961593105863934033926) (lf 1130488177992351752) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 47834058006599) (lf 891797393312579610) (lf 47834058006599) (lf 47834058006599)) (lf 974931) (lf 15704342580)) (node (node (lf 1279039888305635340) (lf 1130517866014703642) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 6375989323) (lf 3178761) (lf 1008892086491807772)) (node (node (lf 90068884478223274941366282) (lf 1130514570432561222) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122610245066955) (lf 3522875) (lf 102259682132022))) (node (node (node (lf 1409392645) (lf 8456699980) (lf 1409392645) (lf 1409392645)) (node (lf 9224227824150619963546) (lf 6272631652368769122316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66527500738633) (lf 8053506059)) (node (node (lf 10403094675) (lf 137998104789004) (lf 10403094675) (lf 10403094675)) (node (lf 57729796874311) (lf 765702102512386084) (lf 57729796874311) (lf 57729796874311)) (lf 1859795) (lf 123159530176596)) (node (node (lf 158331889221648) (lf 1130494776941264932) (lf 158331889221648) (lf 158331889221648)) (lf 5704933395) (lf 3178773) (lf 900814491930394668)) (node (node (lf 1351106279510458404) (lf 138004682096744) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 69825364451415) (lf 3539277) (lf 123153356161078))) (node (node (node (lf 188423) (lf 1008923972731666518) (lf 188423) (lf 188423)) (node (lf 1564849) (lf 855760900920426508) (lf 1564849) (lf 1564849)) (lf 15906726117) (lf 1053962166686400523)) (node (node (lf 116558702747780) (lf 1130494775867523092) (lf 116558702747780) (lf 116558702747780)) (node (lf 114912455598217) (lf 936857580050448454) (lf 114912455598217) (lf 114912455598217)) (lf 1693419988264484952) (lf 15436021862)) (node (node (lf 11611185315) (lf 1130517866820010022) (lf 11611185315) (lf 11611185315)) (lf 1098999269653364932) (lf 3211553) (lf 8855491092258906521644)) (node (node (lf 8707709976289488486540) (lf 6493947543058389352456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123710025212113) (lf 3490139) (lf 963872582892437562))) (node (node (node (lf 80999653353768227677749252) (lf 1035953266674679908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55531042054213) (lf 7305676346494193844244) (lf 55531042054213) (lf 55531042054213)) (lf 132507192090855) (lf 8456699915)) (node (node (lf 10404369013426366930954) (lf 1130511268676403222) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 15705260235) (lf 69826438225983) (lf 85770363125788)) (node (node (lf 11208532105) (lf 1130512369932877872) (lf 11208532105) (lf 11208532105)) (lf 48934106603593) (lf 3178801) (lf 116556286296116)) (node (node (lf 11216124826914795126800) (lf 891787499989942280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504007331) (lf 3506539) (lf 954873080219074632)))) (node (node (node (node (lf 1204357) (lf 1035953265466703948) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578662) (lf 8781316788803793485836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1108016365720846534) (lf 1008900880973791243)) (node (node (lf 5435957261) (lf 1130496974085505032) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821732469624815622) (lf 7453250302382673575962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1666396739890462770) (lf 1032246)) (node (node (lf 846763051944411276) (lf 1130534358689366042) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449862223) (lf 3293449) (lf 1035913684658733084)) (node (node (lf 129205167022243) (lf 1130534361642156102) (lf 129205167022243) (lf 129205167022243)) (lf 9224371956933029675162) (lf 3547567) (lf 102263037575222))) (node (node (node (lf 4630814725) (lf 1008922873220038740) (lf 4630814725) (lf 4630814725)) (node (lf 12685107357) (lf 7453232280287582666764) (lf 12685107357) (lf 12685107357)) (lf 61030076604459) (lf 1026930672914726923)) (node (node (lf 7748434236364146507923) (lf 1130496974353940492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259986953) (lf 792723701350400036) (lf 57729259986953) (lf 57729259986953)) (lf 2007269) (lf 123159664394326)) (node (node (lf 1297089471455658000) (lf 1130511269615927332) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 14295916739) (lf 3227927) (lf 954857687056285740)) (node (node (lf 97318390292645) (lf 7231754255613330292744) (lf 97318390292645) (lf 97318390292645)) (lf 15101321435) (lf 3342673) (lf 1080990361923141686))) (node (node (node (lf 1188959098322862084) (lf 8855473103149164445786) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 5033730115) (lf 909804097522712588) (lf 5033730115) (lf 5033730115)) (lf 15906676909) (lf 1053965465221333003)) (node (node (lf 1252047976952643590) (lf 1103489670777962516) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1663051) (lf 114356189331536) (lf 1663051) (lf 1663051)) (lf 2056429) (lf 16107159664)) (node (node (lf 15369347237) (lf 1130534359494672422) (lf 15369347237) (lf 15369347237)) (lf 1098999269653250196) (lf 3227943) (lf 116553870131252)) (node (node (lf 3288719399) (lf 6272631650169745866760) (lf 3288719399) (lf 3288719399)) (lf 15101313232) (lf 3514795) (lf 981886981401952314))) (node (node (node (lf 10470137988) (lf 125352782266468) (lf 10470137988) (lf 10470137988)) (node (lf 125907571876035) (lf 7231979442191768993812) (lf 125907571876035) (lf 125907571876035)) (lf 1974385) (lf 109961632350236)) (node (node (lf 120407060603027) (lf 1130525562327777302) (lf 120407060603027) (lf 120407060603027)) (lf 44535388921869) (lf 991345) (lf 837755301054070812)) (node (node (lf 1450149) (lf 138000521297968) (lf 1450149) (lf 1450149)) (lf 66526426882121) (lf 3326257) (lf 119855223881780)) (node (node (lf 16174686381) (lf 74773770731528) (lf 16174686381) (lf 16174686381)) (lf 57731139018789) (lf 3359091) (lf 1026930674659786824))))) (node (node (node (node (node (lf 155653) (lf 1008922871206674508) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 6124985642184786214924) (lf 3959857203) (lf 3959857203)) (lf 1099008066820260036) (lf 3449251)) (node (node (lf 139271) (lf 126452293894246) (lf 139271) (lf 139271)) (node (lf 125908377182341) (lf 7453376399873705295892) (lf 125908377182341) (lf 125908377182341)) (lf 132507191877809) (lf 131951865233436)) (node (node (lf 981886983818403986) (lf 1130494776270176282) (lf 981886983818403986) (lf 981886983818403986)) (lf 1495237412451287052) (lf 3195139) (lf 954848890963263516)) (node (node (lf 1400875) (lf 1130517868430622782) (lf 1400875) (lf 1400875)) (lf 12691900407449987498056) (lf 3506485) (lf 125352782102580))) (node (node (node (lf 1597603) (lf 1080990361923141708) (lf 1597603) (lf 1597603)) (node (lf 1414164371814629402) (lf 7305604284502109274124) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9076870067985174806694) (lf 116553870114827)) (node (node (lf 5436088337) (lf 1130517864806744072) (lf 5436088337) (lf 5436088337)) (node (lf 117661167575234) (lf 96762929217568) (lf 117661167575234) (lf 117661167575234)) (lf 2007219) (lf 117661166649416)) (node (node (lf 1269911) (lf 138001460477984) (lf 1269911) (lf 1269911)) (lf 101553901350691461298454544) (lf 3293453) (lf 954857684640104492)) (node (node (lf 128655344099490) (lf 1130534361910591562) (lf 128655344099490) (lf 128655344099490)) (lf 15101305045) (lf 3293511) (lf 116556688949302))) (node (node (node (lf 10000375941) (lf 1053958869493825620) (lf 10000375941) (lf 10000375941)) (node (lf 34638576148527) (lf 8191120057635816423436) (lf 34638576148527) (lf 34638576148527)) (lf 131407546245291) (lf 8456339467)) (node (node (lf 117108525670547) (lf 1103503963892465676) (lf 117108525670547) (lf 117108525670547)) (node (lf 57730333810761) (lf 7453277332776530870314) (lf 57730333810761) (lf 57730333810761)) (lf 8121147447) (lf 15033368672)) (node (node (lf 11208532131) (lf 137999715991588) (lf 11208532131) (lf 11208532131)) (lf 14698569875) (lf 3195163) (lf 8634085127377715462188)) (node (node (lf 130303739125901) (lf 7305577260705321746440) (lf 130303739125901) (lf 130303739125901)) (lf 53332690018385) (lf 3490133) (lf 131949851967542))) (node (node (node (lf 106507) (lf 1026943868799320160) (lf 106507) (lf 106507)) (node (lf 15235326147) (lf 7305604288900155785236) (lf 15235326147) (lf 15235326147)) (lf 62129856929871) (lf 1080989262411497483)) (node (node (lf 1269787) (lf 1130488178931875862) (lf 1269787) (lf 1269787)) (lf 58829979639883) (lf 1941725) (lf 954848888547082268)) (node (node (lf 10846928735012479320070) (lf 1130514568553513002) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 52232641372183) (lf 3195179) (lf 109959619084340)) (node (node (lf 7449468971) (lf 7453250292487068925960) (lf 7449468971) (lf 7449468971)) (lf 7181492323) (lf 3506533) (lf 1035930177333149754)))) (node (node (node (node (lf 155659) (lf 119854821228620) (lf 155659) (lf 155659)) (node (lf 12550824083) (lf 7231790286609372577804) (lf 12550824083) (lf 12550824083)) (lf 1099008066820014244) (lf 3416479)) (node (node (lf 647179) (lf 131949852033136) (lf 647179) (lf 647179)) (node (lf 1026937276495052932) (lf 792716003695263766) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1085498367919390896) (lf 11543756844)) (node (node (lf 15944730714125) (lf 1130511268944838682) (lf 15944730714125) (lf 15944730714125)) (lf 6376005711) (lf 3285391) (lf 981870489130188828)) (node (node (lf 58827831877675) (lf 1130534361105285182) (lf 58827831877675) (lf 58827831877675)) (lf 1558297154224209946) (lf 3440955) (lf 131949449314356))) (node (node (node (lf 1409359877) (lf 128651317035084) (lf 1409359877) (lf 1409359877)) (node (lf 105015911211163) (lf 882782497342226444) (lf 105015911211163) (lf 105015911211163)) (lf 66528037642343) (lf 131948911951883)) (node (node (lf 1812111379) (lf 1130484879725854732) (lf 1812111379) (lf 1812111379)) (node (lf 1646665) (lf 111056580591648) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 983116)) (node (node (lf 1826967) (lf 138003608223776) (lf 1826967) (lf 1826967)) (lf 1728595) (lf 3260687) (lf 94566053494828)) (node (node (lf 24741897609229) (lf 16442523736) (lf 24741897609229) (lf 24741897609229)) (lf 53332690034775) (lf 3440973) (lf 1035947767908483126))) (node (node (node (lf 13221666949) (lf 8634058128869695373398) (lf 13221666949) (lf 13221666949)) (node (lf 1432213954964701230) (lf 8191147079233580695564) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 9224444023324234498218) (lf 116556286296075)) (node (node (lf 116558702747794) (lf 1130488178797658132) (lf 116558702747794) (lf 116558702747794)) (node (lf 114912455614661) (lf 8191264189316566958122) (lf 114912455614661) (lf 114912455614661)) (lf 16577781975) (lf 15301804132)) (node (node (lf 11476983971) (lf 1130507971215212582) (lf 11476983971) (lf 11476983971)) (lf 1531270608053633044) (lf 3490077) (lf 1026915281094344748)) (node (node (lf 6936768500368374268044) (lf 6493929528659879837704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53332689952801) (lf 3359067) (lf 102262635069498))) (node (node (node (lf 1155085) (lf 1080987063925211232) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 81369766297620) (lf 1613893) (lf 1613893)) (lf 69826438324327) (lf 128650914381835)) (node (node (lf 50031738707987) (lf 1130496975025029142) (lf 50031738707987) (lf 50031738707987)) (lf 129207314768067) (lf 8523735135) (lf 981870486713974812)) (node (node (lf 15436406946) (lf 138000118644778) (lf 15436406946) (lf 15436406946)) (lf 1108003719927611542) (lf 3457325) (lf 1008922871206674484)) (node (node (lf 1450033) (lf 7453277314084833198088) (lf 1450033) (lf 1450033)) (lf 15369789603) (lf 3391851) (lf 102263038083130)))) (node (node (node (node (lf 548883) (lf 1080987063388209228) (lf 548883) (lf 548883)) (node (lf 1387137825643986964) (lf 666609716570521612) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 57731273252903) (lf 85769960259595)) (node (node (lf 1140957193) (lf 137997836353544) (lf 1140957193) (lf 1140957193)) (node (lf 56630151028807) (lf 84668301180954) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 983092)) (node (node (lf 1279038238836817932) (lf 137999044771866) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7449731147) (lf 3211529) (lf 1008892086894460956)) (node (node (lf 90068884532267570048622602) (lf 1130517868967493702) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 122610245001371) (lf 3244351) (lf 981886979388424246))) (node (node (node (lf 2483134469) (lf 8412724220483030745172) (lf 2483134469) (lf 2483134469)) (node (lf 9224218816401005428890) (lf 7453223273088327909388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 66528037642313) (lf 8456159243)) (node (node (lf 12013707411) (lf 1130493675819008012) (lf 12013707411) (lf 12013707411)) (node (lf 44535120453641) (lf 8191120070829955956772) (lf 44535120453641) (lf 44535120453641)) (lf 1859763) (lf 125358553464916)) (node (node (lf 1297089471455658000) (lf 1130496975964553252) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 6107619411) (lf 3195157) (lf 94566053675052)) (node (node (lf 1351106279510458380) (lf 5460866824533992112136) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12913153249393756520526) (lf 3178833) (lf 123153758814262))) (node (node (node (lf 319495) (lf 1026938371241181270) (lf 319495) (lf 319495)) (node (lf 12752224432) (lf 8191237151226128269324) (lf 12752224432) (lf 12752224432)) (lf 15906726061) (lf 1080983764853276683)) (node (node (lf 1237015) (lf 1103475377126588436) (lf 1237015) (lf 1237015)) (node (lf 114362699792580) (lf 936857581124190278) (lf 114362699792580) (lf 114362699792580)) (lf 2056427) (lf 15436071014)) (node (node (lf 15369281699) (lf 137999850078246) (lf 15369281699) (lf 15369281699)) (lf 1098999269653364884) (lf 3244321) (lf 1053936878858616876)) (node (node (lf 8707709974640019669132) (lf 7305604282303086018568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123709958095056) (lf 3539291) (lf 8265123232001670463546))) (node (node (node (lf 81000833945388945089052676) (lf 1035953267077333092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55531042086981) (lf 765693306419363860) (lf 55531042086981) (lf 55531042086981)) (lf 16108085482) (lf 94568469331996)) (node (node (lf 10404369013426299748362) (lf 1130512368188047382) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 128657491845314) (lf 1040505) (lf 837755297698627612)) (node (node (lf 1450151) (lf 1130514568956166192) (lf 1450151) (lf 1450151)) (lf 66526426882133) (lf 3244337) (lf 116556688949300)) (node (node (lf 1369155862660497424) (lf 936823495189987336) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 15772442787) (lf 3539307) (lf 954873080621727816)))) (node (node (node (node (lf 1335429) (lf 1053967664244621388) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578646) (lf 7453160222693544607756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1108016365720846502) (lf 1053936877918584843)) (node (node (lf 2214731785) (lf 1130500272620437512) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768226848774) (lf 792718203792261146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023669) (lf 128655343566906)) (node (node (lf 990878240020267148) (lf 137999715434528) (lf 990878240020267148) (lf 990878240020267148)) (lf 1712209) (lf 3178765) (lf 1053928082765594652)) (node (node (lf 102266125508770) (lf 1130517869235929162) (lf 102266125508770) (lf 102266125508770)) (lf 9224362949183415074970) (lf 3227973) (lf 1008916274136809526))) (node (node (node (lf 9463472261) (lf 1026937271326900308) (lf 9463472261) (lf 9463472261)) (node (lf 1548461) (lf 747674509863337996) (lf 1548461) (lf 1548461)) (lf 1630363545429098570) (lf 125351037075467)) (node (node (lf 1220629) (lf 1130500272888872972) (lf 1220629) (lf 1220629)) (node (lf 57729796874309) (lf 7453340379872779288612) (lf 57729796874309) (lf 57729796874309)) (lf 2007253) (lf 14362280022)) (node (node (lf 1335331) (lf 1130512369127571492) (lf 1335331) (lf 1335331)) (lf 14295916691) (lf 3277079) (lf 954857687458938924)) (node (node (lf 97318390292621) (lf 630578720528236552) (lf 97318390292621) (lf 97318390292621)) (lf 15101321431) (lf 3375445) (lf 126452293746742))) (node (node (node (lf 9740205138888510980100) (lf 1035947769519194202) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 5033746499) (lf 8781559983183671934988) (lf 5033746499) (lf 5033746499)) (lf 1080994218402152620) (lf 1080987063388209163)) (node (node (lf 10256777044238822162438) (lf 1130512368053829652) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 50033081294923) (lf 122052770775128) (lf 50033081294923) (lf 50033081294923)) (lf 2056413) (lf 1032312)) (node (node (lf 15369281669) (lf 1130500274902138922) (lf 15369281669) (lf 15369281669)) (lf 1761367) (lf 3260711) (lf 8456159284)) (node (node (lf 4228259887) (lf 738665112659066888) (lf 4228259887) (lf 4228259887)) (lf 15101296848) (lf 3375461) (lf 981886981804605498))) (node (node (node (lf 11543879812) (lf 8855491124144743727206) (lf 11543879812) (lf 11543879812)) (node (lf 125908377182403) (lf 855765298966937620) (lf 125908377182403) (lf 125908377182403)) (lf 62129856913489) (lf 117658213859356)) (node (node (lf 120409073885339) (lf 137998776467478) (lf 120409073885339) (lf 120409073885339)) (lf 42336231399437) (lf 991329) (lf 900805695837372444)) (node (node (lf 11879620745) (lf 1130534360165761072) (lf 11879620745) (lf 11879620745)) (lf 66526963769429) (lf 3375413) (lf 1053965465221333044)) (node (node (lf 16174686381) (lf 5534689831825006821388) (lf 16174686381) (lf 16174686381)) (lf 1603338648727339076) (lf 3424627) (lf 1035937873914544200))))) (node (node (node (node (node (lf 286725) (lf 116556286296140) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 6272559594774731063308) (lf 3959873587) (lf 3959873587)) (lf 1099008066820260004) (lf 3473785)) (node (node (lf 385041) (lf 1080992561483350122) (lf 385041) (lf 385041)) (node (lf 1026937276696404162) (lf 7674755343157132083220) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132507057660081) (lf 10469965852)) (node (node (lf 1286173) (lf 1130496975293464602) (lf 1286173) (lf 1286173)) (lf 1495239061920055308) (lf 3219847) (lf 954848891365916700)) (node (node (lf 25841543503907) (lf 138001460691006) (lf 25841543503907) (lf 25841543503907)) (lf 1794139) (lf 3522869) (lf 126452293746740))) (node (node (node (lf 106663500726404) (lf 126451891093580) (lf 106663500726404) (lf 106663500726404)) (node (lf 1414164371814563866) (lf 7453178237092054122508) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 62129454243941) (lf 119852807651339)) (node (node (lf 5436219409) (lf 1130525561388253192) (lf 5436219409) (lf 5436219409)) (node (lf 126457260597442) (lf 96764002959392) (lf 126457260597442) (lf 126457260597442)) (lf 2056439) (lf 123158724870216)) (node (node (lf 1564827) (lf 138001997414432) (lf 1564827) (lf 1564827)) (lf 132506252353737) (lf 3162383) (lf 94566053478444)) (node (node (lf 1417261) (lf 1130525566220091472) (lf 1417261) (lf 1417261)) (lf 15101304989) (lf 3342663) (lf 1008923970718318646))) (node (node (node (lf 11074117765) (lf 1080980466855444564) (lf 11074117765) (lf 11074117765)) (node (lf 69823216705591) (lf 765688909446594572) (lf 69823216705591) (lf 69823216705591)) (lf 130307900137643) (lf 1008922871206674443)) (node (node (lf 117108525670533) (lf 1130525561656688652) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933703852041) (lf 792726998811541546) (lf 48933703852041) (lf 48933703852041)) (lf 8523800679) (lf 15033417824)) (node (node (lf 11476967587) (lf 1130534359360454692) (lf 11476967587) (lf 11476967587)) (lf 1744981) (lf 3244315) (lf 1008900882584829996)) (node (node (lf 97318390243469) (lf 7453151213295266594824) (lf 97318390243469) (lf 97318390243469)) (lf 6510338137) (lf 3539285) (lf 981886979388571706))) (node (node (node (lf 221195) (lf 1035951068054077536) (lf 221195) (lf 221195)) (node (lf 13624729795) (lf 693635712381304852) (lf 13624729795) (lf 13624729795)) (lf 62129856929839) (lf 125352379449355)) (node (node (lf 32437539397651) (lf 137998775877654) (lf 32437539397651) (lf 32437539397651)) (lf 58829979607107) (lf 1941693) (lf 85769960456220)) (node (node (lf 10847144907794593103878) (lf 1130517867088445482) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1108007568553951430) (lf 3244331) (lf 116553870311476)) (node (node (lf 4228243495) (lf 765686709349597192) (lf 4228243495) (lf 4228243495)) (lf 15504023779) (lf 3539301) (lf 1053944575440011322)))) (node (node (node (node (lf 286731) (lf 119855223881804) (lf 286731) (lf 286731)) (node (lf 102266595197074) (lf 7305577262904345001996) (lf 102266595197074) (lf 102266595197074)) (lf 1892455) (lf 3383707)) (node (node (lf 647175) (lf 1130480481410842632) (lf 647175) (lf 647175)) (node (lf 1026937276696404100) (lf 82470352125974) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132507124760752) (lf 13422362676)) (node (node (lf 18143888187405) (lf 1130512368456482842) (lf 18143888187405) (lf 18143888187405)) (lf 7449747535) (lf 3293443) (lf 8412724189696705167388)) (node (node (lf 58827831894059) (lf 1130525565414785092) (lf 58827831894059) (lf 58827831894059)) (lf 1558295504352788506) (lf 3473723) (lf 131949851967540))) (node (node (node (lf 2483101701) (lf 131949449314380) (lf 2483101701) (lf 2483101701)) (node (lf 9224227824150620029098) (lf 891789696731185164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 66527500755017) (lf 8053489675)) (node (node (lf 1812127763) (lf 1130485979237498892) (lf 1812127763) (lf 1812127763)) (node (lf 40136939708425) (lf 6980042784) (lf 40136939708425) (lf 40136939708425)) (lf 2056419) (lf 1032268)) (node (node (lf 1827007) (lf 16845176864) (lf 1827007) (lf 1827007)) (lf 5839167571) (lf 3293455) (lf 94566456148012)) (node (node (lf 26941055082509) (lf 138003608305758) (lf 26941055082509) (lf 26941055082509)) (lf 69825498701915) (lf 3457357) (lf 119855223881782))) (node (node (node (lf 13221798021) (lf 981902374967394390) (lf 13221798021) (lf 13221798021)) (node (lf 11732696719070832541742) (lf 792710507210866700) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 9224435015574619766954) (lf 1053959967663112203)) (node (node (lf 116558232961156) (lf 137998641659924) (lf 116558232961156) (lf 116558232961156)) (node (lf 110514274869385) (lf 96764003287088) (lf 110514274869385) (lf 110514274869385)) (lf 16577773782) (lf 15301853284)) (node (node (lf 1351717) (lf 1130512369261789222) (lf 1351717) (lf 1351717)) (lf 1531272257522401300) (lf 3522845) (lf 1026915281496997932)) (node (node (lf 8707709976289488486564) (lf 675614717875765256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510338081) (lf 3440987) (lf 102263037722682))) (node (node (node (lf 42333143965709) (lf 1080987064327864416) (lf 42333143965709) (lf 42333143965709)) (node (lf 46734412161093) (lf 738671709728833556) (lf 46734412161093) (lf 46734412161093)) (lf 69826438324303) (lf 131949449314315)) (node (node (lf 10404224881745549475850) (lf 1130500273559961622) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 14631395522) (lf 8523735103) (lf 1035913683047727132)) (node (node (lf 11879637157) (lf 1130534359763107882) (lf 11879637157) (lf 11879637157)) (lf 9076798001593970114710) (lf 3506477) (lf 1026937269984591924)) (node (node (lf 1369121227842879504) (lf 7674737322161552801800) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15772475619) (lf 3441003) (lf 109959216463944)))) (node (node (node (node (lf 548899) (lf 123153356161100) (lf 548899) (lf 548899)) (node (lf 169328347742228) (lf 8191020978444014092300) (lf 169328347742228) (lf 169328347742228)) (lf 61029808136231) (lf 94561490010123)) (node (node (lf 2214731789) (lf 1130493675550572552) (lf 2214731789) (lf 2214731789)) (node (lf 98530627489893313900199942) (lf 6272631660065350516762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059) (lf 1032244)) (node (node (lf 86322065875085) (lf 1130525562596212762) (lf 86322065875085) (lf 86322065875085)) (lf 6375989319) (lf 3227913) (lf 1026906485001322524)) (node (node (lf 90068884532267569981440010) (lf 1130525565549002822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 120410684874907) (lf 3277119) (lf 1035930175722176566))) (node (node (node (lf 2483200005) (lf 8634085149367948017748) (lf 2483200005) (lf 2483200005)) (node (lf 1548475) (lf 738667310608580620) (lf 1548475) (lf 1548475)) (lf 13282196226605860044900) (lf 1080966172666970123)) (node (node (lf 14161191059) (lf 1130494775330652172) (lf 14161191059) (lf 14161191059)) (node (lf 57730333745223) (lf 765702103586127908) (lf 57730333745223) (lf 57730333745223)) (lf 1728691) (lf 14228062292)) (node (node (lf 1297089471455658000) (lf 1130500274499485732) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 14430150867) (lf 3227925) (lf 94566456328236)) (node (node (lf 1351104630041640972) (lf 5682227753418909384712) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12913288357932669026382) (lf 3211601) (lf 125352782102582))) (node (node (node (lf 581639) (lf 1008926171754922074) (lf 581639) (lf 581639)) (node (lf 1597507) (lf 909804096448970764) (lf 1597507) (lf 1597507)) (lf 16175177957) (lf 119854821228555)) (node (node (lf 47832446984211) (lf 1130496974890811412) (lf 47832446984211) (lf 47832446984211)) (node (lf 936859236700815496) (lf 999907975236354118) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056411) (lf 15704457322)) (node (node (lf 125905692565667) (lf 1130525563401519142) (lf 125905692565667) (lf 125905692565667)) (lf 1098995421161226388) (lf 3277089) (lf 1053936879261270060)) (node (node (lf 8707709976289488437388) (lf 693629115311538184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101313244) (lf 3277151) (lf 8486484160886587736122))) (node (node (node (lf 81000834017446539126980612) (lf 1053967665184194660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97926681079912863791333380) (lf 792714904183635988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16108085478) (lf 10469408796)) (node (node (lf 12550643867) (lf 1130514567211335702) (lf 12550643867) (lf 12550643867)) (lf 128657491845314) (lf 1040497) (lf 8043618171436002656284)) (node (node (lf 11879637129) (lf 1130517867491098672) (lf 11879637129) (lf 11879637129)) (lf 53332287348809) (lf 3260721) (lf 117656200593460)) (node (node (lf 1369155862660481040) (lf 936823496263729160) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 8634112179769926238370) (lf 3285391) (lf 8634103157169387765832)))) (node (node (node (node (lf 1597573) (lf 1080989262411497548) (lf 1597573) (lf 1597573)) (node (lf 1531963) (lf 675616915825278988) (lf 1531963) (lf 1531963)) (lf 1071983720075411622) (lf 1080958476085461003)) (node (node (lf 3288473609) (lf 1130507969201946632) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768159698950) (lf 84669375381530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056437) (lf 12483231802)) (node (node (lf 990895282651873428) (lf 137999849668640) (lf 990895282651873428) (lf 990895282651873428)) (lf 53331750412361) (lf 3195149) (lf 1053928083168247836)) (node (node (lf 128654404575394) (lf 138002265997386) (lf 128654404575394) (lf 128654404575394)) (lf 15101305051) (lf 3162439) (lf 126450682921014))) (node (node (node (lf 10000343173) (lf 1026937271729553492) (lf 10000343173) (lf 10000343173)) (node (lf 1548445) (lf 7231889365801174908940) (lf 1548445) (lf 1548445)) (lf 1630363545429098538) (lf 128649974611979)) (node (node (lf 46732801187861) (lf 1130507969470382092) (lf 46732801187861) (lf 46732801187861)) (node (lf 57730333745221) (lf 891802893152731172) (lf 57730333745221) (lf 57730333745221)) (lf 8523817079) (lf 14362329174)) (node (node (lf 2617548835) (lf 1130514568150859812) (lf 2617548835) (lf 2617548835)) (lf 14698602707) (lf 3293463) (lf 8043744281021662281772)) (node (node (lf 130304007577771) (lf 5534689829625983565832) (lf 130304007577771) (lf 130304007577771)) (lf 14967070935) (lf 3391829) (lf 1080992560946430006))) (node (node (node (lf 9740205138888510980100) (lf 1053962168028708954) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 13356277955) (lf 7305586274501646270484) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 123153356161035)) (node (node (lf 1252047979033059334) (lf 1130514567077117972) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 58829174317131) (lf 2056381) (lf 8043555121041219354652)) (node (node (lf 1026915284114751620) (lf 1130507971483648042) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 52232775721031) (lf 3309863) (lf 102262634922036)) (node (node (lf 7449485359) (lf 6494001586253917896712) (lf 7449485359) (lf 7449485359)) (lf 1859683) (lf 3391845) (lf 1008908579166224442))) (node (node (node (lf 11544002701) (lf 1053968764695822438) (lf 11544002701) (lf 11544002701)) (node (lf 125908377215173) (lf 8191237155624174780436) (lf 125908377215173) (lf 125908377215173)) (lf 62129856913457) (lf 119857237147676)) (node (node (lf 14698111123) (lf 1130534358420930582) (lf 14698111123) (lf 14698111123)) (lf 44535388872717) (lf 925793) (lf 85769960652828)) (node (node (lf 1351817) (lf 1130511271360757822) (lf 1351817) (lf 1351817)) (lf 66526426865737) (lf 3391797) (lf 123153356161076)) (node (node (lf 1974449) (lf 5682263784414951669772) (lf 1974449) (lf 1974449)) (lf 1603338648727339044) (lf 3506547) (lf 1053952272424058952))))) (node (node (node (node (node (lf 548869) (lf 116556688949324) (lf 548869) (lf 548869)) (node (lf 3959840787) (lf 6493920523659648335884) (lf 3959840787) (lf 3959840787)) (lf 1099004218327990436) (lf 3187075)) (node (node (lf 647185) (lf 1080992561886003306) (lf 647185) (lf 647185)) (node (lf 954873085387358340) (lf 81370840498196) (lf 954873085387358340) (lf 954873085387358340)) (lf 132507124990160) (lf 10470015004)) (node (node (lf 18143888236565) (lf 1130500273828397082) (lf 18143888236565) (lf 18143888236565)) (lf 5436465227) (lf 3227907) (lf 963856090218020892)) (node (node (lf 32438747504683) (lf 1130525565012131902) (lf 32438747504683) (lf 32438747504683)) (lf 52232909840411) (lf 3359031) (lf 128650914381876))) (node (node (node (lf 1089541) (lf 126452293746764) (lf 1089541) (lf 1089541)) (node (lf 1414162721943142426) (lf 693631314334793740) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66527500755045) (lf 125351036878859)) (node (node (lf 1204243) (lf 137997836943368) (lf 1204243) (lf 1204243)) (node (lf 126458200129735) (lf 104459510726688) (lf 126458200129735) (lf 126458200129735)) (lf 2023651) (lf 13422755912)) (node (node (lf 1826971) (lf 138002265882656) (lf 1826971) (lf 1826971)) (lf 15034097864) (lf 3211535) (lf 94566456131628)) (node (node (lf 26941055131685) (lf 138002668781648) (lf 26941055131685) (lf 26941055131685)) (lf 14832803997) (lf 3195211) (lf 117656200593462))) (node (node (node (lf 13221601413) (lf 1080980467258097748) (lf 13221601413) (lf 13221601413)) (node (lf 69823216705583) (lf 7453277316283856453644) (lf 69823216705583) (lf 69823216705583)) (lf 131407411962059) (lf 1053958868151468043)) (node (node (lf 85771907383428) (lf 1130534357749841932) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729796874249) (lf 792726999885283370) (lf 57729796874249) (lf 57729796874249)) (lf 8523800663) (lf 126459138850916)) (node (node (lf 12013838499) (lf 1130496976098770982) (lf 12013838499) (lf 12013838499)) (lf 1531272257522516036) (lf 3375389) (lf 1008900882987483180)) (node (node (lf 130304007577741) (lf 666607517547266056) (lf 130304007577741) (lf 130304007577741)) (lf 53332690018337) (lf 3227993) (lf 1035930175722324026))) (node (node (node (lf 352267) (lf 1053965466160939104) (lf 352267) (lf 352267)) (node (lf 14161633475) (lf 855765297221861396) (lf 14161633475) (lf 14161633475)) (lf 69826572574823) (lf 125352782102539)) (node (node (lf 50029725442067) (lf 1130493676490096662) (lf 50029725442067) (lf 50029725442067)) (lf 99740291179273090748661770) (lf 1810621) (lf 85770363109404)) (node (node (lf 10847144912193109417990) (lf 138000118513706) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 999917328870719638) (lf 3309867) (lf 8053686324)) (node (node (lf 7449468967) (lf 765686710423339016) (lf 7449468967) (lf 7449468967)) (lf 15772459235) (lf 3228009) (lf 1053944575842664506)))) (node (node (node (node (lf 548875) (lf 1035951066443415628) (lf 548875) (lf 548875)) (node (lf 169328347856932) (lf 7453151215494289850380) (lf 169328347856932) (lf 169328347856932)) (lf 61029942616135) (lf 983047)) (node (node (lf 647215) (lf 1130485978969063432) (lf 647215) (lf 647215)) (node (lf 1630279) (lf 855768595756744730) (lf 1630279) (lf 1630279)) (lf 132506990543024) (lf 15301640244)) (node (node (lf 1279039888305635348) (lf 1130514567479771162) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 5302214727) (lf 3318163) (lf 8634085118581622439964)) (node (node (lf 90067113590792198824411146) (lf 1130534361507938372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610379350219) (lf 3506491) (lf 8456699956))) (node (node (node (lf 4630585349) (lf 131949851967564) (lf 4630585349) (lf 4630585349)) (node (lf 9224227824150620029082) (lf 76971719786508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66528037642341) (lf 8456142859)) (node (node (lf 10134659219) (lf 1130488178260787212) (lf 10134659219) (lf 10134659219)) (node (lf 48933703852103) (lf 7453250307880231714852) (lf 48933703852103) (lf 48933703852103)) (lf 2056403) (lf 117661971955796)) (node (node (lf 122058542629014) (lf 138004682096672) (lf 122058542629014) (lf 122058542629014)) (lf 6107603027) (lf 3326223) (lf 8633913990591875072044)) (node (node (lf 11068262641749675245580) (lf 1130534363252768862) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 69825498701911) (lf 3490125) (lf 1053965465221333046))) (node (node (node (lf 73735) (lf 1008923972329013334) (lf 73735) (lf 73735)) (node (lf 1564859) (lf 7453340366678639755276) (lf 1564859) (lf 1564859)) (lf 16175177963) (lf 1008926169741606923)) (node (node (lf 954848892909928580) (lf 1130493676355878932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 114912455614601) (lf 104460584681534) (lf 114912455614601) (lf 114912455614601)) (lf 8121032793) (lf 131956831289446)) (node (node (lf 55528894341157) (lf 1130514568285077542) (lf 55528894341157) (lf 55528894341157)) (lf 121510330671253) (lf 3178785) (lf 1035922480751755308)) (node (node (lf 8707655931444491223180) (lf 693629111553441800) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332287299617) (lf 3473755) (lf 8265105217603160948794))) (node (node (node (lf 42334217805837) (lf 123153759010912) (lf 42334217805837) (lf 42334217805837)) (node (lf 55530505183301) (lf 747678907909849108) (lf 55530505183301) (lf 55530505183301)) (lf 69826438324271) (lf 131949851967499)) (node (node (lf 10404368996933625331722) (lf 1130507970141470742) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 15705137346) (lf 8523604031) (lf 1053928081825644572)) (node (node (lf 1368229) (lf 1130507971886301232) (lf 1368229) (lf 1368229)) (lf 53332287348821) (lf 3522861) (lf 1053958868151468084)) (node (node (lf 11216124826914795126800) (lf 891787498916200456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504007363) (lf 3457387) (lf 109959619117128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123153758814284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638307581975) (lf 666609717644263436) (lf 34638307581975) (lf 34638307581975)) (lf 131407143297191) (lf 94563100622859)) (node (node (lf 3288473613) (lf 1130494775062216712) (lf 3288473613) (lf 3288473613)) (node (lf 98531217785703672605851654) (lf 7453223280784909303834) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 983094)) (node (node (lf 121506572181645) (lf 137999044902938) (lf 121506572181645) (lf 121506572181645)) (lf 7449731143) (lf 3260681) (lf 1026906485403975708)) (node (node (lf 129205167038635) (lf 138001997692998) (lf 129205167038635) (lf 129205167038635)) (lf 9224371956933029675210) (lf 3350935) (lf 1053944574500094006))) (node (node (node (lf 4630683653) (lf 1008922872817385556) (lf 4630683653) (lf 4630683653)) (node (lf 12685107373) (lf 738667311682322444) (lf 12685107373) (lf 12685107373)) (lf 1925227) (lf 102262634921995)) (node (node (lf 12013723795) (lf 1103475376589717516) (lf 12013723795) (lf 12013723795)) (node (lf 48933166964745) (lf 792723700276658212) (lf 48933166964745) (lf 48933166964745)) (lf 9224480056518695862450) (lf 14228111444)) (node (node (lf 158336117121040) (lf 1130507971080994852) (lf 158336117121040) (lf 158336117121040)) (lf 14698586323) (lf 3162391) (lf 8265096202707324796972)) (node (node (lf 1351106279510409228) (lf 630578716770140168) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 123710025195735) (lf 3244369) (lf 1053968763756265526))) (node (node (node (lf 1122313) (lf 1026940570264436826) (lf 1122313) (lf 1122313)) (node (lf 4765294659) (lf 8191264172823892541452) (lf 4765294659) (lf 4765294659)) (lf 16175177901) (lf 1026943867054456843)) (node (node (lf 1252030384766599174) (lf 1130507970007253012) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 114362699776136) (lf 108858631192646) (lf 114362699776136) (lf 114362699776136)) (lf 2056379) (lf 16107110512)) (node (node (lf 11611185285) (lf 137999850209318) (lf 11611185285) (lf 11611185285)) (lf 9003002017000365523092) (lf 3162407) (lf 94566456688684)) (node (node (lf 3288719403) (lf 693629116385280008) (lf 3288719403) (lf 3288719403)) (lf 123709958095056) (lf 3318163) (lf 8634058113476532584506))) (node (node (node (lf 94568470126724) (lf 1053967665586847844) (lf 94568470126724) (lf 94568470126724)) (node (lf 117111478853827) (lf 792714905257377812) (lf 117111478853827) (lf 117111478853827)) (lf 16040935654) (lf 102265050841116)) (node (node (lf 14698127515) (lf 1130517865746268182) (lf 14698127515) (lf 14698127515)) (lf 44535388921925) (lf 1040481) (lf 8633913981795782049820)) (node (node (lf 1368201) (lf 1130525564072607792) (lf 1368201) (lf 1368201)) (lf 66526963769431) (lf 3309873) (lf 119854821228596)) (node (node (lf 1450157) (lf 999873890375893000) (lf 1450157) (lf 1450157)) (lf 1876069) (lf 3482023) (lf 1026930674257133640)))) (node (node (node (node (lf 1335443) (lf 125352379449420) (lf 1335443) (lf 1335443)) (node (lf 34638576050203) (lf 6272586616372495335436) (lf 34638576050203) (lf 34638576050203)) (lf 1108012517094375590) (lf 94566053412875)) (node (node (lf 5435957257) (lf 1130512367248523272) (lf 5435957257) (lf 5435957257)) (node (lf 127008023060679) (lf 765703198936973344) (lf 127008023060679) (lf 127008023060679)) (lf 2007267) (lf 12483280954)) (node (node (lf 990895282651873420) (lf 138000118136864) (lf 990895282651873420) (lf 990895282651873420)) (lf 62127843434569) (lf 3244301) (lf 1080949680932519964)) (node (node (lf 128655344107691) (lf 1130525565817438282) (lf 128655344107691) (lf 128655344107691)) (lf 14832853205) (lf 3227975) (lf 8456339510))) (node (node (node (lf 11074084997) (lf 1035944470984310868) (lf 11074084997) (lf 11074084997)) (node (lf 12684992669) (lf 7453250294686092181516) (lf 12684992669) (lf 12684992669)) (lf 1630363545428901930) (lf 131948912148491)) (node (node (lf 10182836931262867980292) (lf 1130512367516958732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 48933166948361) (lf 8781559996377811468324) (lf 48933166948361) (lf 48933166948361)) (lf 8121147495) (lf 14630715482)) (node (node (lf 2885984291) (lf 1103503965503078436) (lf 2885984291) (lf 2885984291)) (lf 14430134467) (lf 3326231) (lf 8634058105779951190060)) (node (node (lf 103915460059301) (lf 5682263782215928414216) (lf 103915460059301) (lf 103915460059301)) (lf 123160269373654) (lf 3424597) (lf 128650914381878))) (node (node (node (lf 1188989885118226438) (lf 8634103170363527299168) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 13624713411) (lf 675621313871790100) (lf 13624713411) (lf 13624713411)) (lf 62129856929895) (lf 123153758814219)) (node (node (lf 10256777044238822162438) (lf 1130525562193559572) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 50032947060803) (lf 2007261) (lf 774704905868115996)) (node (node (lf 1368103) (lf 1130511270018580522) (lf 1368103) (lf 1368103)) (lf 52232775720983) (lf 3326247) (lf 102263037575220)) (node (node (lf 3154468903) (lf 6494019600652427411464) (lf 3154468903) (lf 3154468903)) (lf 6913040483) (lf 3424613) (lf 1008908579568877626))) (node (node (node (lf 94568470126724) (lf 1053968765098475622) (lf 94568470126724) (lf 94568470126724)) (node (lf 117111478853765) (lf 882786897804951572) (lf 117111478853765) (lf 117111478853765)) (lf 7584210993) (lf 125354795368476)) (node (node (lf 14698373275) (lf 137999044313114) (lf 14698373275) (lf 14698373275)) (lf 1495239061920104516) (lf 3162371) (lf 85770363306012)) (node (node (lf 1450121) (lf 1130512370872401982) (lf 1450121) (lf 1450121)) (lf 66526963769417) (lf 3424565) (lf 123153758814260)) (node (node (lf 1466419) (lf 666609712812425228) (lf 1466419) (lf 1466419)) (lf 1603336999258325028) (lf 3252619) (lf 1080973870188331080))))))
set_option maxRecDepth 524288 in
private def p19631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e0e4a6840f12ad2e0629280909663126459885da90bb13ac42e4b7f808a01da5bec03b059e01825abcb570ab12dee029897496f304245bbc09100e62dd629286070a352dce01d807696e3018426e84db007600f40904b6f86260c5c4c84b6d8a5202425b5c0910a4a14a428085090a22167c5aacb5500b92da604882970a522d9e2ff859e9697014c02a894c968f04ec0d1497582820592287c1290a1d1cfe26a84d305e1143e4768b470e7e0c7c04680091292079c25684a5025a25dc49080a3013625d444d817d083625e4208803b00a6137426c84d709a624d409e81650aba143c2d18b670046068c5a54b6789aa134c17a8aed12e625c414ec25b06c60a725a3c31f011a00244a481e700a6135c2698125120e019404885290a1215644bc841102ca04ec0a081a312b51cfe18f808d001225240f38053167e22ec597895b0e7e05040f380530a5214242ac8165082225e239fc06301220254490408d89aa134c189831712e620744b840838872096c1c382e880130c7c39f808303c6019c59f8b2f02de05dc0968129011a2d1c00488b1115a22cc58f888c968f248449a889b163e23b2004c0670352025c004408d89aa134c046831306320c5c5a38b65903a265239fc083167e2cbc39f831e96c714e406b4b61815a04944824b5f80b2000c06b41f183e20242041c16f01052d765ac809095ef2bdc0484b5b8bfe14e25acc53916af17fc2944af78a562bdc06b41f18a5a07c42bbc50f0aed2d5600382968013077426a84d303da2c8c2b8800900a2015428088eb11e6158440e819116a710e447a4b4d80ca019c4824b3b8c0e14da041c4dd09b21b740e6831f025a04a4092873f00ce078c041893511ce240448d894101420c6428588cf820a041c03b8043119d020e18f86dd0e7e078c0338129025a137426c81cd01062484476897706322c7c59d889a8a1701442854b1f80a200b404d850580b2024458f851081070c7c36e8b4d0e7e04fc0f18067024a04a409684dd09b2073426a84d3095a12940d3808302d607b420c8571103a14042b08191087223d40288b46810713542698083014214145a8c2f1124d1cfe0928129025a256c48288eb12d2247c0ee806500a20c6405080910a4a14042b881dd03e611f44b5450583c6019c26a84d3062610e439f81910ac614142938091014223fc1c3892a969b006c26e84d90dba2d2e0e6807a927324e444a82ad12752d1e0f1806712e624f4493899f034e028418c8b228dbb135c2698b4c863f137426c84d709a61b7418f8b4716962d3e0e68b4d8296068a5a5c1f70db92d26206829c968f1b745a381f712f52d1e4ac86dd034a049448c8065168e2d14050892e968f2c6409689ae968b07640298b22863f0c7c36e81c112da019c0e2897b03ae04b44d78b19025223f4028892f0142024429285010ae206940f64b2b9656155a5a0c6070aad0c7e46386dd167e24bc04a806309ba13645a0896d03a604b40948125135e23f448c810900a22c6418f809103be05b44ac4b438c12150a5a0c8c70dba2cfc497809500c6069426b84d509a606e40d18945004600cc0928919021201c428d85010a8204b409482f5135e23f44d180ad070e03ba59fc4dd09b2135c26981d103aa2cf60a281a29673181c2ce46dd8dba2cbc4b6892f025a04a409289af11fa246458c88e11672025404d88c711522cee01d807a967302b4028806709ae1354269831f0122061c0c487e701da1f5c2a083ad0a02153c099431f815a014418f498f8a02144402c450b815a024418fc5250a4e14a428085050a12153c2a18539026603bc1d580d88527028402981310a9e154c2aa85010a12142c29285570a2a15d4048816500be01640f9840d05260c7c017899913522bbc4c74b378a7617d42ad4b3581ae0164599c5371657181c288473d8aa2182429946dd9656135426984af094a04b40948125135e23f436e89a3103a26641b683630e792cc630685f8965f135c269819e965b143c2ae4b2b89aa134c0968125135e2464594c38705e2268a2f5c60b0bd52c9e2ae80910a1e14b2592c14102c52c8e0f68091164315c458fc6070a491b7648c892f11c2137426d84d5070e1b7458ec11f023a010c03d48e1820a041c08488e1118e2c6e021807696331354269831506222c5e4cc881d13452c5623b848896232c442c4457d8c1615f2589c1490049161e3068586962318342bd45fb865e0d222e5c5fb093116fe30185be8a8f172c3068546961f17442ec858e8b7716ec586c60d0b952c2e27282528463135c1178231041206722bfc6030afd2c2600f802107e92c1e11e84e8960b0064010828693e7051c0a2823293df05140ce41bf828a06fc0cd482d8166031a412c26505d9207613282f49033206440e8425085e209240ec82d084e208a40cc81f103a10ac40c49ed93da27cc15889ee93db2bf44fa82b513d92c0e0f78b018aae181c2b8423389ae08ca57fc23b09d12bf616182af13e12bee15284cb05452be62d08af78bea14ea0a4c147029212da57ac6070b652bce450838711490d9e1b4836709962bba578c25f05d92bbe165825d05492bb616782a495d70b440304ae98886067a573c14b03352b96170843e8bbb182c2ee4ae385c20e32232c41715c10cee19c833b0049118e231846501212b860a5816a95bf0eac56ec3330711) (ReplayFast.packedGroup 6 0xec41d6892f08ee11cc241892d083e24a41eb82c70f4a0a7c3cd4bb38aaa14ec5d6851309aa134c3d684f1167a07f4239892e975b144c0928127009e135426b8b9f1246261c04d80590a22145428b86070bfe17d429b8553175e035c06e87ad014e0ebc5d64bb1924e20744924baf8aaa14ec02784d509ae035c06e80a707562eb6081810502652eae2fa85949723247c443891a967b013c26a84d701ae04c40538b3c8a27144c09284dd04a6048c5c888ad0052049c47c8691024a23bc0f288e50136013c5d48504931f263c2924b918246049c47c8691024a23bc0f288e50136013c5d480910a4a181c2888b9d172223225d4c06700c623ac5d3c1bb11591a4626a84d306220c5447a881d11e5144e092804f09aa134c26b8217173e248c04d80590a22144c30386090a4a14dc28e8691011207640ef896f12ba2cbc0dd81a3034a22f400f8071167b04140814691824a248c04d8127130e013c26a84d30d22235c05480d906c625fc40e898100d20c440484691824a248c04d8127130e013c5ce88bd00c61a44048493589a6135c49a8b3d12b52e96048840d063211dc58c4ba397462462443c145110d2e8e10f896c97430bd44b9459b8bfe166a5cdc52f053616962cb85a48377134c26b81bb033d2dd65ba809095eb02441918af50a492df604d891c96b702ac0548903024623a2443c4d309ae06e40d0487b971e04c23dfc21f01d91d46027809300e2016c5a2851e8e9302b406b472f809e026c09880d70acf2d6c2a941c5838a2dfa286c567002e175c286417b82f62222394c48308e5182e29680908b7b182c2de469b840608422c4c2f5130108960d1895c806b00d41038186806b081c01a8125120e0894280890303b2014c26a84d3025a23fc0fa891501422074487806906222c8a112c0a509ba136436e816f0399081e01a8251040e134c11281f70eaa091439442259312134c256849d02f2136420281f703fa1d443a4842f0ea5081e26984d703ee1cba0c3c4dd04a500d601a84d309ae1a6a0b8c4f9110d00d601a8170817f080c1074035840e00d42c4860d0af606941028225024a2cbc4ae8187017e252c0b78173126e069c4b740bf824a0694597895d00ce048c47780bf034e25bc0bf889d024e261c4918b1f0d230c4439f89808a672604189898a817f069426984d7126e083c0be8179113a25bc05f88bd03522574298c145034102fe04e8b9f024623bc5ce88d7015221ec5be80be844b081410380350b1218342bd81a509a62424597890504a2241c0d3820f0d2100d610380348447067c48242078482137424e84ad09b2134c0b88245040e1e24444825303fa221c2028877029e10bc4a1420789ba05e4129417b89f621a20b8c17109a613cc3df417189a61f0201ac223044a081c1028203030e14cc01a8125112205fc0be8907034e240201ac1a5121222740bd88bd024623bc5ce88d700a2035c29b853b0c0e17d4298855b017e2c9401a894b02e224da0bdc1ab035224dc0bd896e8a672e6c484892301362e7c02781a500b2144428986070c12155c2998b25129602fc45e81ab035224dc0b6896e817f135426b8b9d11ae02fc0828103003201da5cec4d509ae2e725cfc4d509ae00a401588bd11ae2e76058811502052e6e0278067024a04a409688e3122a23fc04d80d70a7617d42958091172f0c4439f890e96fb14cc304851295e7241421c890e91972bcc44841f5895a1294269841f08ed029659781eb09a602942808129024a04b423b8473169a11e44658177082e14240fa85730bfe14545cb88eb111e23e40eb804f16fa07c25cbc50900a22e640eb81f116fa26544528b9713592e66028889912d625845cbc2b900bd2df618a831116071cfc4c848cb89aa12b425284d311d2251c48e8955083e01440eb80a1103a07c4188894e90470c54188882291572c0c46588ab020e22ba465c10d0212232a581c8cd11fe042c45840a597322e5c0af8b2f095a12942698b03012e02940508477116224a45be841e97332e5c5978509160707640af8053095a1294269812d08ee11cc23c8125083e2d341478b0303e22e5418889689607076402984d308ee11cc2068479160625d25cbc1eb0a0115863038560972b13542698963103a25825c9c5ff0ab12e3e2a98b458bfe145243dc0531721208e4a7881d1299037e028809116b2037a287c0ad1045140600485010a1e1cfc4a7450f8a020c7c287800909b212b4252848908361cfc4d0847d08221b3a42cc60d0b11208e09289028a13028404e88928a03143c004831f171e142421c85010142208a280c31f171e0c4c03485010a1d208e26c84d3095a1294244841b172624b2280c05303ba024429285010ae211fc0f94509971e014c18f831300d2143c0ee8823165e216404885290a12156443d889902fa25ac4998411027a059243dc053012214a428485590a4a14042888059000a25ac208816490b32cbc050891e904706945c7831f062601a4287800909b2135426984ad094a2d140508489083624b423e841110b221ec1708822972711f4208887a8f7b134c3e087bd08ce1eda5c8c02b00b12e3e004891d063e0024287812911d20144189806903ba028404885250a0215c44ab8b8d88fa07ca5c5c94f082a26425c4c6090a392e1e20a8411132d2e1626a84d31206243c20a881d1219)) (q (ReplayFast.packedGroup 6 0x251c290819f034a00a40384291815a019428e80ec844b029c04d804f09ba136c10b8909044a01940568851020a047c09882530aa615540dd85ff0bea257428385150a7214ac0ef80d901220d6c59a805b002e0aac1488255054625fa59ac02d02f224da428c21710a126160538909015a034c097809b009e136c26a805b0a22181c29b80d906b60f6c1df4851857e029c48480ad01a604bc04d804f09aa261402d85110c0e14dc06c835b077e0f044284985804e00a403c88bc90a3029c484809b009e016c28a85ff0aa6263c099422589a6135c09d814104490afe1558b35130621444be82bf13092cd6162898490a3029c48480ad0136013c42880d90a6e181c2a7898f02660f04193498f820e042446b88bd119b010c03c485186b626141b0897f0ea309741514545809e017a28ec4d50a8a150c2ff86090a72154406c8513826614261ad83c1077d091e0168058828700a40a141898136076429e4163881a11da0a1c10900e1035623b897a814f135426984d7024e058c28980d5014e255448e8ba5128e2cbc0d181a5003e008c08182f5020a253c0348b4916fa04c4397855516b617d44688521173a01c445a40a7824a137426986dd02860624053831906160c5458c847708e6105c4c9848304a5062603380690e7e258a053c1430dba03542898127024a048c02780a712ba247c04d8247012214a40c485ff00062d8a123c6dd123e136c25284d309ae12bc0f481db12da256c23b84730906105c1eb896506da25841e5836310a2091c3e741898dba247c04d804f131d029e28480d50a26049402780a700062e7c06b81e116b9029e28480d50a26013c26a84d70312040c0538b348a13015c04d85090ea224820c4c05703122eb40928189167a04140a180d50a26038c01a804f01221494294852b119a181c2ff85f50a3a153c29c85950352062c06e892112de04cc1d7824c967b07840eb896e8313050c28980e3006a049c0928123009e136c25284d309ae12bc0c48751119a02440f081e3031a248c4c5847708e6120c20b83d713060db44bf83cb06c61f3a466c0d50a26013c29285290c0e17fc2a7853901ae02a459e88b1173a23323a8c0e3006a134c04d809f12521cfc5a38926831304140718035009e024c28e81890a091476049814301aa144c092804f00e21d4428f851d055617fc30485390a4e0374048835b06c607840f1897f1316105c15341438dba03542898127024a013c4c3892b12d2026c03381e10286024429285290c0e17fc2a785391679050e0938bb30e7e267a06ac51302c6049c092804f09aa134c0a18955130e24ac36e809b12d2019c0f0816f128200b409f8b1f00b21444303859d09fe2ecc4cf881d05ea2654011825504be05ac00b898d081a035415682989767134c1878313132a26bc5d7c41708ed2c8e21c899e8287058c092804f09aa134c26b814316fa252c48e882316922e944a38b2f0346069400f802302060bd4082894f00d22ea4304851d00e222d40dd894903b62c8a5d4c55102612e960b18b49104604944a58b7d009e019c0f08504969300a401588b5173a2342411c4d509a6208a0a1c4d509a6050c499c31106320c5458c8477082e0bc44c84143824a013c0a1859d0c0e1444499802d16922e944914b49926600b40a1859d0c0e144436e804f1692247c5d2c09b00b12d560f4896c9693050c2cf85ff0a52013c02b806703c2024404d850902e624825a3c4390e5224ba499c1430b3e17fc2948125009e05bc49989371236019c0f0809b0121050e2898143168e05bc49cc04f00ae1354269893d103a0bd449d825504be0d8c49c829492671b740b78932968f144c027812502862d2436e84d509a62d544b18b9505ea0d8c4b58255168d2d2626a84d31302207417a897f004609541b18b4902d52d5603381430a26013c26a84d303c22c7c493881d05ea24b4492825506c62d1e15c829482871b7428980e3006a049403481430872257448f81e902de0a7658f89328287144c0278b470286103414e8b55082e05bc49d4b5582de25120a1c4d302d611dc0a18944968f01a436e8513024a134c5aa847700d21b74027840d053a105c4bf8925168e25825aac98b125e25b45a3c1e1163d144e0b180e3006a049c0928123009e23a447288ef11f21b7404d869111d6019c0f080910a4a14a430385ff0a22167c5a388f50872144c47e4b47809e1354269881d05ea23cc011825504be05ac478840d164b0ab414b4513809e134c23b8417081a23cc47d82b916a90eb61e5832282c7049c0928123009e144c1d688e511de23e404d81e50d222e945d480910a5217fc2ac84d309ae2c940b18b4711d52e960928186875b015c1d68ba5175b026c2848920974b144c5d68b5f83ca14f25abc4d309ae2c940b18633968e247a29ec04f0a7a175c2ae81630022001459a43ad8a26049c02784d309ae2eb40f28633075a14f42eb855d164a058c3cdcb4712d114f602785190a7a2d7a319cbad03ca144c027809b012622c45ce81bb119a247c0548b25166e035a1d6cbad03ca144c02784d3075a17d4295855b02c6059c0068ba488c70c6458c43ad975a079428980e3006a013c2698bb3175e0eb4319879b03f211cc3e1892f08be118c3d2cb5702cd1e6e26b8799165e1cb40c5891e875b144c252815f024e136c25684d309e2) (ReplayFast.packedGroup 6 0x24c23981c10252135c2eb81e503b2077c4ae850f12dd175e269809308e6070409484d7129607840ed89471292143e0fc819e8127070409480930287050c0f381e91295050e4ac81e51315024e04981c102520ebc053804f09a6135c0a18959123224bc4c589af1632019404885250c0e1444287896d0346051411289448a1f029c48c8065009e2c6404885270c12158c2a184d509a6087c0a0818f034a238459480f08287024c0e08129075e029c26a84d3028625544c389150a1e25a410f85d706260c5c319cb65133d175e28789690282029c48a8065009e135426980910a4e14a430485ff0ac6167c0ca8439133e207417a899504aa097c20a851b964a2632287c0a7122a019402784d509a6135c0d180230276051417a8941133e00b4189852d0122103420a8525132a181c2874143838204a426e82530632024c053804f09aa134c0a180351206146c5a6890515e6024421c881d05ea14a45c2890d04aa097c2ff890b0b3e2c9228dc0a7009e134c26b81a30376008c09d88af00c600a4048852d0a4a103420a8607121a143e288850e82870c64049804f00ca024429286070a22175c0a182251721050e18c8093009e019404885290bfe167c2eb86330a5617d42ea85250c0e144428d81c10252134c26b872f09e21a441c38963033e06ec0d2814311811cbe03284d309ae25740cf81bb034a050c45e469181260ed41e38967014e137426d84d50376221c08f870b021208944594633809e135426984d705b20bd4011825504be068c4af89470c662e522ebc3190126013c03280910a5617d42ca81c10252135426982f10bad18ce20a8b248baf135426985d70e5e26022ebc4f1043e092a291c4d509a6135c29189228abb10e43eb4093838204a41d780a709aa134c26b809b013a024c47f8923125624bc49088b103761cfc48f8523924e087c21c83870fad07061d781c1014e013c26984d711c623a447c80650c661a4429188eb0346008c2ae88fd03ce175c296809d01262e9c47645d7894a12bc206841511e60da4154455d8382029c47183af11f2134c26b852311d623a40cf86910c660194027847708e610343a4852d03b207e4476452d964e0592291c1c1075e23e434888e90c66029c4718065009e134c0ef852311fa11dc239840d02ca15742eb852d01221d2604e809f11da120c47b4523838223a40ef83af11f21a4405388e309aa134c29188f50e5f0e1c21c885c8a4718cc02784d509a6207417a88f304aa097c20a88f1055a0a5c2d185d70aba05921d7c1c1025623a431980a711c6019409688ef03ca239404d804f09aa134c2918165081a1cbc23b88ed11fa1054479881d11ea0c4c04885250a4e181c304851b0ac60ebc475821f08720652397c4dd03d6094a319c4d309ae04ec0a081a311d5148e09684dd04a604ac0e088e50136029c471806511d204b447781e5009e15742eb852d012215642ff85930aca148c26a84ad094a134c1d788eb0282087c125819508da23f423b84730906107c47b881d060e23d21d7c0a70256238c03288e50136134c26b819f037606940a188ac8527085c5af422389aa134c1898317176107060e08223075e079410b8293014e23fa1d7c3af0382248a29bc1d909a611dc239840d08f2059458081f2875f070411184d30a6e07640ef81e71242247c49783af165d14de02784d309ae0944490809d0a6e24bc23b8473081a11e40f985730bfe15640b289750c6515d60d1891e8a6f11742804521825a248a287c2a508d30aac02e43af83f211ca149c04f05261d221bac1a5031d0a4e29d85f50ab62d5a111c91d03830704096822312aa143c04d804f12ae092402f82c912a5092628885150c0e17fc29b855301b2092409b4223825a026c027825104460dd42a985550bfe17d428a85390ab214ac2ba8059009e000c06c835b0136013c02f82ab052624d44bb81df12ea0d8c20682a712e10a4e01480050002009c04d804f09a6076429081f301220594082847908d211cc149437584a2026c0278131020a0dd429b853b0c0e17d428885710a56156c02c80270002001401483af0a43134c0ec81ed03e602440b281a508f211a403b8473118d0ebe03c88ba86eb026c0988105026e088c09680a7009e0dd4056810901b2092446289410757011403c4375922a0f1c489422389ae094404d80a7009e134c11285110a2a181c2ff85370aa615cc09b813106ea241c0ec81ed034a069c1114375820a04b40568107021203641248977118a237c0ec81ed034a2c6a124c4d507560ebc3604225809e091a0e0c09b014e013c11281c103120924484896f015a1d243978537020a042430382bf117a144402d81c5005a24da124c2250382026c5af41c1844a034c053812f0136013c481894b015a1d24290872f0a7222d408281070bfe23442c98b1b0382251c0f08243843e0922112c0d3014e04bc04d804f044a240c4a58065015a148445a8243020a041c4688b1b034a07044a381e1043e061c0e28931005a04fc4a9818f0aca158c2ff86090a2a14e42a8805b01b20dd409b41c1834a013c0dd81c1129224c40ed802d03da0164428cb450ae5090e29088b5014e240c04d804f09a6135c09882910aaa090c10f85f5128e15d40cf81bb034a07b44a44521814e240c032809b009e134c26b810902620a442aa821f0bea))) (q (q (ReplayFast.packedGroup 6 0x4fc1ba47cf809e03623cdc25f05e91d2605380930dba2d341d7804f00ae14dc04885250c0e153c39f872f0e92247c2ce813101261b740828107119a23523a4c0570e7e1cbc05380930dba2d341d7804f0a6e024429386090ac6087c3cd818f034a1d223cdc057014e024c36e8b4d075e013c29b80910a4a181c2888009000a1e6c15c805c8e93015c39f872f043e029c04986dd169a0ebc027853701221494303851100121d2415c879b809e05b412389428e93029c04986dd169a0ebc02780570a6e024429386090a8614943038511001205b402e8003005200b4076891b119e22ca397c0930dba029c2ebc03515e62462174c43905d1167604986dd123e029c48288b9021204c22c4c4d509e20e1c385453783c22d52297c5250c0e1444027802f055a016a1d7c057051e063639f81f080af002426a84d308e6120c02b830f06120bc44cd40578012134c239848308ee103404980a70dba2d3402784d500ae06344b589a703c20acc04885290bfe167c178829704b626820c6c05709a611dc20680a701261b7402784d5057206341d7829704aa096c17a8926875f2d342cf85ff0a5202440f0891e831b013c04986dd014e2d342698477081a015c15c818d08e611e426a85370a5e0c8c1e083af0b3e16842ff85f50a5214ec04881e1120a25a409583bf11d60d6c05680d8875f013c26a829b052e0d6c12d83bf075d14be15c80570012134c239848308ee103405380930dba2d342974537809e024c36e80a7169a134c23b840d00ae0ae40c6800908e6120c23c83ad0a5f25940f08536831b135426985b70b7217fc2cb859f0a5e0a5c048825504b6078417a8962811b0f2c57a40578012134c239848308ee1034049828f014e1b745a684db094a135c2578057006a24244828917122204a409682b911fe0f5c1b688e3122a0f2c1b18537031a1f3a02bc00909a611cc2418477081a02344c489a7025204b415988fb00ae26b2046c08d01aa248c15c804f02522394056836300be2ccc06c40d58a4224aa046c2b90012134c239848308f211dc206804f09aa02341d4812d0382260c05680d5052e16742d086070bea16cc29d83230a12036206ac0071309023615c84d308ee1034027808d00be1444303859d052e096c1d7408d857200242698473090611e423b840d009e0354094808d00af02b402b40d589aa134c4c183cb064616dc2ff859f052e095412d8588811b00242698473090611e402788f707960c8c02f8b450b6d015e02780d48013024c053804f09a6015c483808d12de04a4096800911da25dc23b82e5015a10344bc897105720c5406ac36301b22be414d408d8126015c26a84d301aa02344bd82e512e20c3c178897281ab024c36e805712b6029c483821f09aa134c26b80d512e220744b982e512f6146e21c84ed0fcd0b962698bae83af078410f8013002a03cc172819481ab029c04986dd169a015c4ad81e1009e024429485ff0b3e135426989790572035414b825504b62e8206ac4d3081a103c06a405783ae076c269851b012611dc20b840d00ae029c36e8b4d09aa24b449282b90a6e0c3c5a84537809e2daa0ebc51b0126134c23b8417081a015c05386dd169a013c290891f124624b4492892b03ae04a415c831511ca02441b18b9a8a37024c0048186875f013c26a84d3133e207417a899504aa097c28d4249903a267a0c8c0930dba25740538b4d009e1354269802d027e005c0c882550872162202bc4dd0126134c02b84730012094a02bc4d900ae12220f8cb6f13320c3c4d141c1930e04ac477405783e2015c0d481a50126134c23b841708f2029c36e8b4d009e09240e089970a6e0c3c39f89a08493015c0eb84790a2a17fc2b981f28383013c02f80590572009c03d88be80af024c2698477082e070423c86dd00ae25a4096812b075e23ac0f98851173107c604984d308ee105c0e08479014e1b745a6804f0e7e09244b4896112c604b418783af03e1092639f81c108f2075c124812d030d092604984d308ee105c05386dd169a013c4ca899f061e07c20e0c09309aa134c499847909b2122405380930dba2d34027824903820ebe59e81db12b9092604984d308ee105c05386dd169a013c1d7809302521b74027805711d62d841248b988a6f1b744b583af83ae07062eb80908127029c02784d3075e024c2398479038214dc481891d12aa208c032809b0122149430385710e5e07cc4a4472f8a6e247404d80a7120601940e0804f075e255441180910a4a181c2d984d3012611cc23c848312ae25442abc3cb058e0c8a29bc1c109a6024c23b840d075e029c02784d70aae2454495806501361d243cd89770a6e04ec0a0872e8f37134c239847709aa12b42528483083e269440e8307133d1d2604885290bfe156426984d70a5a25d43cd472f834625a22abc1c109a6024c23b840d014e013c26a84d70aae23fc04d8b970aea068c011813b05ea14b4034890e8aeb2d3448281410a59155e0e084d3012611dc2068473009e135403285570aea1a442968311062a2ec2348c09d013e248424189288aeb134c26b813b028215d22abc0650382134c0498477081a11cc02784d5095a129426b809b083e0a3c40e8557027600140a081a3172a0c44282455788f214b40b2830b0622155c4cd8607090615c40f989728baf2c840f941c189a6) (ReplayFast.packedGroup 6 0x3cc008818e844713544ae896912da13c436040eb843e134c26b851a81cf26bc1c380d48107000c04984d509a6020c096812b01ce070407582e3026220741728533043e0db4148822286db23f418988f48523013c1484131825604b400180a701261b745a6804f124a23cc09880ad0a390b8e36e896105ca064a0e0c1c103c2078c4bf82e51315070636e895d12c20b9429b40eb81ce020c095812d0006029c04986dd169a013c26a84d30122149c30485430ac604c440e82e5055a03ac0768011015a06545a988fc81d7020c07382ad0a5217fc29c85250c0e153c09683a909aa03ac10f81c112450ab629286070a9e024c36e88b2826323cc4b0897f015a1efa073c083025603a4098808f00be039c111c223125d039e04986dd0006064c04780e701d2041400480a7169a013c0838109055a0c4c39f88f511ba23044c881c5163624f40d2802d027e063c2b285ff0a0e145429c801700b61f3c12a82ab06b60a8a156c0e909a6135c06a82e305b61f2214ec5ff0a0d064e5ca831312d9017e0018009014e024c36e8b4d009e134c23982e50906265c4b08993058e0a542b285ff00bd04c6041812b025a024c36e8131032614dc1564193810604b4095813101d204140018009014e024c36e8b4d009e135426980910a4a149c29486070c1217fc2a785430ac6169c29c824b052a207414e892f0a42249c0eb843905ce064c03781a500fa22c214ec0e701d204140958009014e024c36e8b4d09aa041c084829d0f9e0d6c1df83c1026d0a7646488ad038a1f9a14ac105124a041c08488db117e071458d83751275092e05380930dba2d3402780910a4a181c2a78009123e23ac2ce8191838a0a72098c1050006002405380930dba2d34172892511e625844bf810903c2039645f81c5163e24ea041c0030012029c04986dd169a013c02b8249010604bc069831f03c6024429286070a9e03940c881311255064607280930dba000c02b80a7010604bc069831f03c600241248b4d09aa134c1c38191103a249c28588f48323000c05380930dba2d34492850b11e5039605380930dba2d3400480030492013c02b8083025e034c18f81e30122149c304856309aa134c08280e901ca092c4ca40e581d2041405380930dba2d3400480030492013c02b8083025e034c18f81e3012214a42ff859f0a4e18242b184d509a60e1c072881d124e23d4083810911ba23040e28b1b034a233a072c3871605034e00480930006092402784d308e60b940698483132e16dc4c985ff058e017e28a805e8107024c004800304921b7402b80a7169a013c26a84d30252020c10f81e10122064429285270c0e18242d985430ac6034c0768011032a03944ca89af103a2c8a072c0a701261b745a6804f012214ac2fa859500060392124c4d509a60a5423189951766092214ac4d308e60b9424189950616264a0c8c10501261b7400180570252020c0f0821f014e2d3402784d509a6024429285270a56181c30485f50b66158c2ca80d3032226544d7824b925620740838109133e237c4628439163606940c941918106078410f80e5870e0354278824a81ab13542698b1681a7000c004809309a611cc17284790906265449289970aae264a041c4d509a625fc4c3881d070e260202bcb95070e25a2001c0a701261b745a6804f00ae0ebc0018919120a22ec0f1809080071d2402b80930dba135426984d70006034c3eb8083025a25744c5884d08722602041c4d50006134c26b80d30fae1f6c0418057051e029c25684a5025e0c7c23584190fa9034e00180830e92013c07280d3025a148414888ee81a7020c1d78057014e024c36e8b4d009e04bc18f80d30122078c14a80ad11d5034e07280d5015a034a072c083075e015c0738191025a0a54281400381ca020c3a483af00ae029c04986dd169a013c29780030122144c14784d5094a134c257836d025e212c18f40038106029c04986dd169a013c29285270c0e1824288854301de000c056805b057223ea297c0e501061d241d78057014e024c36e8b4d009e03ac06a8091052a144e09682ad92ba078c4c5429581261b74053804f09aa134c097831f03c623ac4b48363070e1f3c4b1853b05ea17d412a825f0b420a54156895e8383070428987ce81ab14a42ff85390a4a181c2a780830e9204c406a40d38106135426988f9070e23d417a852f04be23c2041c749075e015c05380930dba2d3402780d3025207044ae898b03c6024429386090b4e21340418980909b029c04986dd169a0ebc027874900ae262c4ae81e30122135426982f50a5e097c4be40e581d203940c8812d00ae064418f8129051e024c36e84d5094a134c257836d0a06212e0f188eb12d20d8c425846f1099140e0c881290012024c0828749075e029c36e8b4d009e024429285290c0e17fc288853901aa042412387cf06c623140e28b1f1281091e02788ad038a091c47340d5809e0354472836301b106460828749075e015c00480a701261b745a6804f12ba262c49181e3020e042404888d7117a149c0e28b1b0c1224dc0d285030ac60642126c4f10499233e05380930dba2d340c78193027e25144a08439127122ee02b80a709aa134c39782f50a5e097c48548b38262247a03bc04700ed217648f810711a9208e04885250c0e153c09b47e791d622b44738b1b06eb)) (q (ReplayFast.packedGroup 6 0x2294451889309e20f2c42a4057800e0194269813108ee11cc206847900ae253c4d0805303ca017447a8217013e05040b485590bfe164c121409f89a6135c287896280bb266c147812b124e09244cf805d0122149430385b3075a0b0c4ce405789a611cc26b850f00ae134c23b840d08e604c403281c503ae07d410f809f11d2254448e8051015a0c1c05180910a4e18242a180ed020a07c204fc003013e085c0bf888e83eb01944b2891f128e23ac18380a3027f014c10b813e83af137426d84d7023e07d410f809f04a2085c4a8891d03ae22d2128c4d711ca23dc0eb88ac83eb259448f8947117223ac17c8109042e1ba20f8c1fb00f9015e269847309ae143c0958131000e0a3c02b821f02fe064a02bc4db07ae135426b8965123e015c4b483cb0f52215412287d283af042417c86f28327136c1eb800309aa135c46588a51146224c1e587d2813f135426984d70f2e1e4c1708790800f001c02fc003002705fc44e4007894a07d4256842309a6135c009894f13462e2c0eb81f513462e2c25284ad0846137426d84d50256267c278800710b6087c07489630e3206ec08f401383ea050c25284ad084607c45a5806509ba136c26984d703260a440098183110e06ec0cf81a3023e069409d805f013e2534474891d01ca24c412d80ad021200cc04a801704a201c204fc21711e623944568415012a14b202fc05f17062e1c02fc4d509ae1e543d580e90dd9004e25284ad0846134c26b809f002625344a38957043e10e402f4291894a12b421184dd09b6135426b895911fa266410b89b108261e543d58ba301d206ec08f86ec832707d4095817f0325075e47a82170f2a1edc3dd821f08c2258c28787b88027085c009821f11d5027e26984d703ae087c04f40a78006226410f80a684ab09543de846b08be1f0a0f1c00311520c4c44b805303c5095626a84d30f561edc170879c8327129425684230006135444b88a9113e232c0c988a484a30a7428f41e38006225c4518895111a079401982f9013201d65ba80748027134c26b821711e623f40f18012814f000c26984d7112e223c05388a883af25b425684a512c2108c0eb84ed0f75092e08488c68493266c0518926848f000c44980a3114507160e281e103be252a0e2c1c512b9078e0f188fc84470c9424741e3887223aa0ebc96d082a251a0e2c1e5128d070659c8510832713c420a885a8323135426b821f09e21f6a0c7c4d509a6135c4ca8969135e207410f855d133d06362b38136827f1e94048413189a61ca2078c1090b1103be30485a680bb1354269830b060e18ca002c04f01221494303851100ba001429640e5928e06ec45a40d581222d6406c40d385f2134c26b87c90f9a11ac3e340a7842e027e21c879681272e3c09b4083842e14f202fc40f0fc1004e20a87e08013134c38f871d08be1c62003c9a3095a129426b842317161f8a001c4d3014e000c04e809f000e241c488873f0e521cba003c003013a026c49082510006026c39f892701261b7448f8007125e10e426a84d309ae248c004821f0fae0b7c3e440098006026c39f892701261b7448f8007125e10e404e8921010a029c5a689230a46087c495812b11ca02b4004816d12350026027802d027e14340ca40078006026c269869108e5000e04980a709aa134c0018007121a2074172872e800f020c00180a701261b745a6804f09aa134c26b8013025a04ac0e0805f000e04c440e800901a6150c304852701220db4299821f0fb61f5c148846d125d034e07780f1015a087c47740098126000c09681c1014e1b745a6804f03260ab4048400780be004c09680830006135426984d7020a034c003818d103a14cc10f87db0fae11b406a82dd0f89001e08280d300be024c0018013025a070409580830012029c36e8b4d009e135426980910a4a149c30386090a22150c2b185a7031e039440e8191015a03cc10f892313020afc174800700b5064647788f503ae0ba2072c97f043e0a52069c05f0126000c009812d038204ac36e81930495017e0498003002604b40e086dd05ca2584098897f043e017a009c0830006029c04986dd169a034c00981c102520c7c0f1891f11d62d8407280ef0a8618245d440e581261b7400980d30006070418f81e3123e041442e8109119a22e2009c0d30126002400182490106029c36e8b4d009e135426980910a4e18242a185a7044604a418f80e501de004c05688f311d6207412340e5814e024c36e8b4d009e024429386090b4e020c00484d509a60644072881d038a004c056824785d223d20e2c4d309aa039440e80090322029c04986dd169a013c04885290bfe14e429386090b4e1494303851101060714472892705d203641ad8254838b134c26a881d020a029c04986dd169a013c04885290bfe14e429386090b4e149430385110106002408482470f9e0d6c12a82e91182071458f893c84ab013c12a800708d20a8a072c1050006002405380930dba2d3449288f3021203920c8c105014e024c36e8b4d123e23ac08481911171088e29386090b4e158c2a18b4d09aa134c11180f101de004c171821f12fe262c40e82e913010b8e29585f50baa257448f896912da13c41da83c712cd088e0828223031e0b8c4c7892285c7135426984d7043e0a543ed87d7103a13c4591418f925e262c470821f034a) (q (ReplayFast.packedGroup 6 0x15ae2b58a8e875b04dc1d685528ad729840868a208acf041c0848a088acb042c5174563808e01ea2aec07b047e01e2125c053027a092a20ac4150535156605680d48aaf01a418883528aab07945b6454d812e02844db454b837205140cd403f807e01822a1c4f909e61ffa2a0c4f30d6d14f619e84fe8a770f841ff416b882e05aa076c0ad01d914e605480ad13f9035602880d48a6f2d7406e453587be0ff2299c3a507a914be1d184e88a5b0e8c0b140d1867a07c2065c0d10032032a295c33702c514a622784e88a4f0994152428d88aa123a0aac3eb02aa08ba142c285003a0a32292c25f050d148e18f820e8a430edc1ea451f8b9e147615f83028a370e7c19b81f48a2b16f42ee83fb09260d1a289c3370285143e0fe848882cb0cd40b244b1864a0f6a130c4b1045e06ec0268261050d143619a81f48a170ab42b4450996221a6a283c31b07a5140e230843e89ff03ec0f844f1866e071226ec23709d112be16e849d817a044a24cc307036912161f3822e88e70afc2e7446d8406089a234c06900ce118e1f08440889b0cbc1c6444b80a6168c5b38b2d16da003402b41c184b60ae414b81c100b5106619e839d076e0712201c4510805103e1d384e888172cac02b426384c60a1a204c33502c502be05780c6880f0f9c0dd4405890a13a2079c38501e5100e1f381e287e72e3c09940598052042402c43bf8406088208bc11700f10ed60118288875f078c1f383f302b9073e128857a8397073c27281ca875b2d1403a426384c6098425b439b80a614b21ccc30b07590e5e0ed81f2870f0b1457e405b809e016a076c06501d903ce03280f28533015414c429780aa0a5a038c06300e10b9e03482e68537015414d416980a605a20b3c05302cd036602880d881b7014406d40dd80a20372039c06300e50656033819486eb180c2e5436d8c06177a00bc5ff002d0d662ff85e686af17fc2e343558bfe14d21a9c6071701092e303824a86a316642c8431f8b321612183c5990add0be62cc854c85d317642e842e58bb2170a171c5d90b5d0b762ec854a858717dc2f742bf8bee16b2158c5f70bc109463068250855b18342f4429d8b2e172214ac5970b710a462fa85d4851f17d42aa42558bfa1262128c5f90931005e2838016849713fc00b40598136013c02c4249815a035e02880d6848f011c03c4243809220b2117c4b9080908b6269844a840f135c11741f589760d4a0f8c4d50731078e269844c83af13541cd41c589aa0e5a0ddc4b90805064e25c840a832312e4203418f897210220c3c4bb06b1059625d835482c712ec1a8414389760d5a098c4d70459046e13282a28007000c44d411980062262078c003112103ae00188a680b321ec02c40e78b0203962fb856a81a7113c24740c98236139c08c40a7807601e204fc1db014207b2048c23b039901d60278058806b181c2a0401380c6025c0d6803300e1001e0c3800701c6000c009820702ea227400986dd0006228444c8035087222a201ac0690dba134c172813102c6029a009c003006a004a02fc0b1004900d6003817f01c600d4091800309aa225c4508893111e014c0f28069042e017c45483130872226459788870376069444a888d012a00cc03a82e1024e1eb427888a480bf01a4029800309a6135c09888a3048e0c1c04885290bfe156402f8169027605040d1889880bf134c0b140078006001c02f817711210266011828a80bf137412980070006027c00380030132017c00381750dba000c45480eb1131017e0038003013e001c269805f08ee1034239847905ca04c436e8b4d09aa03244b1899b049226444d081e100aa0c2415880910a4a14a430385ff0b66167c19185090535032600384d308ee103417281310dba2d340ba80a78006226412388a3113e229c0f0830700aa096c1588b6880bf001c001805f013f05d444e405f800e000c02f809982ea228202fc00700be05d404f405f800e1b7409881750006226410f819280bb0104575405780a60592003c007030d00262958090800f134c26b80071212243c481806900a6079400485d71232221c0dd819f0626240445781a50066015c03a809511fd015e001889105f60be4485891105a207e4194400992060794029890f00d2134c26b813108ee2444206830700ae06ec0d188af0276002202bc90f0262244418384d308ee10344818057014623fa02bc1e500a615d2003c00700bd002604c852c800f001c001817f1141001e02b8143000e137426d84ad094a134c26b805d014e221c0dd81a3023e008c00480e700ca000c26a84d3112e223c4548893112a22340298217062600cc08480950dde2de417086ea8013135c26980a70346008c00f801b033e069426e84db0376047c4438183094a017402b800700ca127425684d9095e078c243841b080a0a94166835101e209540048251042e254406980e48013137426d811f048a002406488aa81e3136424389a9118e26c417c8818814f017402b817f014d039e20d8aec80bb015c003828f09a6135c095805d013e0b3c5b88061003600ec0d184d509ae03c410f80e7031e064437a824b125d039e26984d7070e039c49588c50872042437b40f192da22e448f80f112d1027e00184dd09b622a446588a51126064444c81bb023e03c4446405d8256015c0bf84db07ae000c26a88a91196) (ReplayFast.packedGroup 6 0x142c2288663060e018c034806708a618740a781b50ad22164314863500ca110c0cc808b157e2a5c1158abb026713b433741118076113c28584510cc60c1c23f806300d2019c229861d029e06d42b682e3060215a4586843700ca11140888a1f02660ea41c9838b0ca504ce18d806300ce189c52183c90c29044601d8445089e142c2288663060e018c034806708a618740a781b50ad221643148635161a10dc272806501020ea41c5865307262a544f9808b808a0572040c06900c611fc033861d036a15b41718301063615a442c86290c6a0b7458680650c4e1854040862b0ca60f241c5408180ca018c033861100fe044402283cb156500ee285830708fe0194034806300ce188c30c803b0266295c51f8a25049a020430e845b0322163431486350456293c277866e8103018c0338069147e11fc040808b0112069422c81bd0cc6291c23481ef0be215e4171829506060c04137832307862952126c03b0266188c034806314ae018c034845700ce28fc240806300ce01a451f84570b861acc0328a25079a296c52c84110bae067c09181250ab6087450d8a4f1756085c126448193de28ca1e6c45700ca018c0348a2500ce28fc272848115d208ac1294133860e142c311861908fe138c03280690c3604cc30e845b032215242c685cf0c5218d41e68611034218ac32982f3089a097c13381630c910f360328063022602f405d8649038f0bc417783370387097c0a141338076019c031806509c60c1c311850b0c3604cc0d08a1f01ee0bc20d0c2f105de008c13384ff034104ce099862f00760c1c28586230c36018c0338065143e115427182f105de0e54011802104be057451e8a31148a031c1fc8a05028616e2099c3070a16188c30d807b833a008c177403b860e142c311863b0c32070c03d803b00fa0414040800100d2019c3128acb13c62a8403a8517051e0f3409941c388fe0204045808900d2018c03381a508b2115c0e381c30cc62b2c56184690be207bc171857906060c0414a826f06460f0c564463b860e142c311861b00f618be00e82ee8c571394271862181f612d60f884b50465186e30c847f00d2018c22c84570cc611a42f882e306020c6c313865b00d2018c22b84590cc611a42f882e306020f24310461988fe138c034806300ce19a430d84550cc2053c0da85690ada2c341718303060209ac139831b0c8e189c30a8163066a0cdc30c462980ca019c236462789c60f4a311c50b060e11fc271806500d2018c03383a90c4619a430d84550cc2053c0da85690ada2c34171838b0606194413582730a56191a311c6230c4e01940348067024e2a62313c30708fe142c1d486210c461894031806900ca049c512462580f6006c0ce4623860e142c23f83a90c420194031806705de0bc4011801d0726067403d8a1e832301a4031806701ca0afc16181b5060611040a6826b07ba0642310c4e300ca01a4031845908ae198c23485f105c60ba4181838b04d609cc329852b0c91186e33484570c351866034864d15be194230bc14f0369185623f84e300d2018c033865908a6114430c8657029e06d42b4856d161a0b8c181826b04e619140b1806500d20cac19b838d0c9d142e27c84f50ce111fe285845508fe18fa285c63b08fe142a24cc469029e12642f9450b8c2a018c033863f0c2e113c0a7863d036a142c234461588ae18fa23fc4f50c850c1e183862f0c5510fe034806708fe10fa183c44f0c52115431384690be20b8c03480630c420c0c22b861500ce17cc183862307f206d2311c4550c4e113c31484690bda0db41f0862107f617c417484e300ca01a413582730c4618940b1462f89ea18ba312c32b066e0e3431246ef8966107a376c3e708a208ba375c1a7013d1ba602480ce8dbb09cc29d4565817a09cc46c4107820e15945494387874607d2159c2b313d90b1e15989f5070e27e2159c2b3058d1b063fd826f104d0fc619b81f085770fc4012427588920bba01cc03905760fe413a4603874a08fc30141cd832e0732359c06300d228e2083c10d020e289a34dc36301b105e60bc822e8d23026c03a468f81360fca319c03102160302306c21703110fce1f980748c171714304c31f04290ace15b82b905662b62303c1df16f5180e22b84e88bff06a40d689d88bfb06ac4ef42c78bfa0b141638ad68bfb2b441648ad288430f94117441d8842129c20e45f98bf22a440858a2c8bf304340838a228bef17dc4e089b3021226fa2fbc5f7136e042c4e745f7821a041c4da45f5829e10022f7c44f05dd178611c85e08bd311540dd45e787be0fea0e7c1cf041d14d6291853481b705a459b80da8bc30e8407d811c8bbf15ac34d45d987ca107a2ebc13d03ce015a2eac0cd018e17461d381628b9700ec030424d83d209322e4c0510c15171e19f8269096d170e0a5819c888f111c13482ee8b7b0b0c2e745b98d1e19fc05e86b28b5f135c11a84e88b5b09c42d3c3e107f5100e137843107f506fe0df84028b470f940dd45a185c6178a292c22f03760134292459f855a10ea2cec3e107fa148e29185e48817102c02d459985862b922cbc48f089e11da12ac25505ca0d1a2cac2e504a9164e22a84e88b230ac42c04589840208422c2c3a30a1915d6120825287130b841c4456f842215ae18f85c483830c3c0e045678ad6159c533810b1451))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb21e2c4f3103d086605e845508ae138c410821910610c3605e84970a75086627d8817061a086410887ee861b179418f85d681ab01b422b81a101aa1b8427986de8603141c2f140d58602108c139806d04560b6418684f3017a115c27180d50e5616242c082bf07890c36036830d0455108e036845706eb1cd4279873286030c04036430d88aa115c1ba87568603115422b874d09e61d2a115c06d08ae068418682d900da011422a830108de08ac13983e100de0c0c2d585a906da0ab436e84630876069c211869488df1e0c2798780884713ac0fe8a4a860301b422b872709e61c920d0c4e3034218aa115c76909e61d9a114c4e30421086e18b822a843310c42d6415f860616841ff407b84e601bc2d8406d80f6086c036815f0e0a13cc381415f80da057c42184f31081057e30e806d00f614f411482d902be1dc410c883b07c21ce40a784d7046a1ce4402806f04361e841918201073a13a4120843b09d6230c5bf893e848317b42bf820e843301b416c82290a7a01ec0af8848836f0c0423781b682bf135c19184f3046a0e743b9873b107a1e8c27483e1029e080426184a30936127c10781310b0215ec12082b10586161c10c83fd0876057c208845d084620fa237c31b03d61232036c07b043601b4237871d09e61c6a237c61d045201ec10d806d061a0b6423786df0dfa1c541f0814f04e61b742ed85e3055a0b8c21d82ff08ba0c6c0fe848a88df086c27986e10dfe1c5c378814f0402100e29186dc86630804107430d8dce13cc372421b874208e4310406d8c3a08a403680ff017a0b6418688290ea601bc10d84f710ea053c13985b106060e742d587af0afe16e210dc0bd04350c3605e84f31056086e43b82730a3903fe3c484f30f0d01b630e840300f608a416c84af00da086c27b80ff073a0c3403784df10c10c3627b881481ff01ec11a80ff0969086e03682d9045201ec20184af106201bc26f887884230c941e9406d85b208a403d8403095e01b41ce80d58eae13dc3a2406d845201ec20182d9095e1ccc05e861b0e960f8413985b100c601b411a85af0e56128c10084c90262090410885810af60afc161858704a20bfc21d821b065a0cc4186846f01a9186e11487568b6302f418185ab0b6216fc17c834b093a0cac07181f0895f02f427d84f306ea186c03784df10c60e7425744df829e09cc26f44af817a08d43da84b50b12038c25785828c3720841f085d70b020b0c30d437589e602f43a6873507c209cc39685890b02160c15882e506e9100e201861d84d20bba201c40304520b643c087670e4a0f84139806f060616a4156861b88761174287461980de0c0a183c4fb060d100e11482d90c2a0f8427d84f30e4e1da43bf806f04e60c0c2d585a906da0ab4201843b0ec6117419284868c2b13cc3c146118e7613dc39b45c78e2e13dc386431789f60c5a28ec7550b8e01bc28e85808c17204427b882a8b8f1d542e387c08baf1cd43cf85c7829e16e610082128a6f205427b8830879b21e427b886080f701ec114c237079a08a4177801d00f214da2b2c31b0601156e2c88212892f178c2f2831f05ca125c109454d8756074224bc4970695141e172834c89bf1b742d08302845308a4177826706460e7426f4323864613dc27d884889df13dc43342298452156c0fd8b1484530f3411482ef0042007412f80cf09de21d4444878710521c6c13984f7017a23642a6886689df13ec279886910ee1e24415871d0aca1532114c229073a153425084df81fe07c21e2c50705fd0dd61fd84cf069908a61e682ef0042007406785b90b8608a405e822b8e4213dc388422985de097c0c182d9078a218440a886f07c2118c13985ed14fa13bc2758a79150208a423b822b04ce135c0f884df0f6208042648375065a213c26585c6878b13dc43c883108c609cc2f68a7d0b7e0f141a645c38f1e13dc3be45b983060b6427d84f30efe1c4c43180bd08c617b42bf85890f6515e605381d48ab70f940dd855584be0bba2a6c39d09b9151e0fc848e8a7b099417743cd874203ec1e6453783f20742222c4450899137626b84dc8387009406381c280bf058c0fa825f00bd142e12f816289ff2c3c11344fd89fa13d4279884489fb211c27c884889db13b427e84f509e621aa27ec4ed10da13e443744ed89ee13f427d888a890b008400e80cc890316f41c6426984d2097c0dd447f829a063a22dc15903250b1e05e868685670acc16344458a8e1272221c49b09d110562368b11017d0f360f884a109aa13720b8c17109ea13cc442417182e222221ccc39909ea13e43c743c980a214da1e1c60b06990e663c684f30f150e5e1bb86ae864720dc2798838862f13cc389430789e61dfa126c4f30d2907be25e84c30eb507360298554837b114c0e640ab815618ca0ccc317082906460518398826702841cb4117813a1532088c3a10a79022e22a84848103135426b81030042134c17a8125000d01fe0218116808b115c227862505e20bbc315801d00fd00ee183806500d2018c033850b0076113c22984510c3a198c0a781b50ad2216431486350222011451f8a25088608ac52d8133149d0116088803b089e142c2288663060e018c034806708a618740a781b50ad221643148635161a10dc032808b15322abc0408045075201fc1c580fb0ca5022e088803b089e) (ReplayFast.packedGroup 6 0xf0404a80170062024c1f9401787460f6c04a8297012601ac2c9801700e600a41e08559026901ce2c285bd0256175c4e182cb0cf1005e2f6858505561d4404a829700d6164c049806307460f041d681350aa615442a78b431712182c4e1802900e601c41ea81a5009e0e8c09581f50a36297413380ed015a2a0c33e821d05be0b6c00b8353027606140cd8a708c17024c14b858500d6164c30585bd0256175a305c093078200a434745d7938e26f41b0867a8b7b0e8c1ea43ad85561d442eb41ed90a207b2049c093052e0e8c1ea83bb024e0aac08483c10ea216f404a89d300520eb22f6c3a3024e0f522ebca63137e0adc53245bd8b7a0adc15a89d68b7b275415c8a9c880b1014194410d874602be09683d481270f0404a8297021a012c2de8109020a024c1d183d5024e02bc4e445bd847204340258105052e0f041a285bd0162031a1c0c361070116f608480950b7a04dc2a98b4506ae17041c0835b06c2274c2e3c2cb0ea11706014805a8b7b025404989d4821b025414b810d02120e8c1e083d5024e26fc049c0290126016a2d1c6db089713d436b427b80de1a2200cc01908950306026802504f6168a054c0a90181112e01082888183043401880c1026d035e0c680d6852f0e8c14b439b83fa0ca214bc05d07b500f601e80cc802b0994154400f88960a5c0078015073516e622a850e8123115c048415d817a162204cc04d013205722d1c04d02b90bae17581c487d707f4245848907d608ba176c04d05d900e617b80388aff0e7c1f84207895612a40f884e7040d15665c7805a89670e9c58344ad84fa17a2128c20304a1129e22b81fb0911123e22a827d0b45116e22c845a837b08dc0de40f9874203e20aac45902a90cee0288af6850701942ac426388e20bba11cc3a307b5078e23b848683272b6c56a82b913ed011e22a82290972078c11f815903f2064c11781d5095a12cc25383e9008e0cec13141e388aa08a40f182830472086413d833a847307f422a8489047206ec1f5c3e708ed0a0e22a828307d5078e0f18455011608e410c81fd16290dc62bf84f306e108e624784550ac60e9425c823d047116c6197834a8b270e942c9458782560f52045c45507ce1494045448f88aa123a0f1c4b908aa078c247c1fd091d08e62c3811f09a6135409282388b5b068c0e9459387aa049c06441b1831606c2060c73d018108e6178800683c7135c11c85868117078c045449189222b1452481ab156d124624881a7035a2902248ca3503522ac207cc0f90b2508b62a5822c823301340dd40a5965e02940d4811885db097c012426784ce0bb20c4caad13f22b3454681891581078e1f3845503c6051424843c587420d0c07c855a81ef03dc0f8437786ee0f122d0c75d03161e1a248c19b03c50d1e24883468b3f049408e4595902e0b8442a433b874e0cec01280c303e902d605980b5096d164e1a181f08b230ee41ec4587874a13a21b8c6b70d520dc435e457f8d6a1a9c1b886ba8adf13cc34c436586d604ac1b240f58a0e0e9407a83d48ab70bbc0eb453787c210ea295c60109a10b4e14f832505a508c6139852a82230edc08840f5847203d4118452b84e21fb2275c4eb041d148e0a7855b0a75145621d85bd0715141e283851507df141c36142bb899612dc1f782ba8a3b141c28ac4f30d89141e27d85068a17093c103450789ee1b6a180c27306021b720e7c201039d13be1b986b889d7164429d42ff88e60bfa26fc595069513761d38408897f0f8421e44b585c20bfa257c14f0661123e193848e893f010c0664121808e0482245c455084111be22a819288470afc2e0441f865e2b8a1f5c15b032504c6104813087c71aa427986a686ff12f426184bf0f750dde1bb837f0d450f1635283790d710826104820b00490d8e25c859285470a8c20f4231825a08c2186c45709b901161788045066e0e7c28582ee860f0e7c29542e387c621c2120c4f30dcd08a61f58153045d086622a85a28423093c09841b783f207520d0c273061905ee27d886281ab0c1c2e1407b84e61452036c17b09e613ba022c2f100f601b4022884309ee108c41a404580da115c0d0807b008a1c1427b84230e010116022806d00f6138c16c80d5036e0f8410c814f045201bc0af826f0fe20844191422b86c62852114c80709ee108c401421988ae108c30841b788aa20f427b842310650356022807b00da115422b82d909e6201c41e873b00de0f840a787a304020904107843b0b02117407282bf036d01160368457034201ec22a804505b21c8c3b2876f0dc61dcc3b6806f07c213dc3b58229050a1d84137830314a616a4275859e80f701b422b82d90342035403d871d09ee108c387407b89c6086411582e300f6108c30542e388aa138c40d887700de13dc2d8885f04da08a43fa422b88ae1d5427b84230e8508663c484f708461dea06ac06d08ae068416c822b01aa08641e2814f04e61b7418685e305c60bfc18d84e307a6086a1e2c06d08ae068422a83c50846171a231c56f0699108e27183d4878b086411580d500da138c16c806f0b6209b41e284f308aa138c1e682110fed0f16036845510f2086416c806d09c608ac06a806f0b6209b422a87f909f60844431421980da115c0d082190dfe13cc37e421984560354036845504320f140a7830d04e213cc27185370422)) (q (ReplayFast.packedGroup 6 0x42002c00f140e00140bf89b28023003450180cf038200b2007ca17000a26cc4ff800d14060764050801105560b3c1688a13141a282c2098257001e00cc18a855f142a1694095829906c227ea008c329000a26cc4ff80a1001a280c0ec8a1700a611e40be8a01002204f402e8061070211bc00e863900b615cc2b88b9306a6015c019840d15da283202dc9ff0142003450181d903e5004650b80051366004402d848b14262bbc15a8a0c80b7010450982b5141a09741444011942e282c15e8a12800b285c002809b13fd0016008800d1406001450684130572003c0f28a090382013e5998544800b001450780690022284c017c00d1406020c50a82c90a8a14445a28b3b039a2824094812513f60d7c29c80d8800b00345018011009e0aac1658a0b005e001450c803503be2814224853c806b003450180530a0a01944fe8123024a00d2002c1e70009013e132800d1406149c57d840d009e282c01782c100b614445a08607140a0bbc1f684490835013e08d852704ca0c9c194853d0b0a17bc1f683d48023021c0278a190106285418a8311141a283c13280110556149c13183288023013c50c80870106285418a8a0d002214442a24083801a280c095812d13f60a4c504404f810e023c0068a0306322854095812d006b020c5044033811e00345018413062a059c50a812b025a27ec016c217141100465a080351676023c0068a03005a1034303805702ce281409d8011006627ec10b8a09025a037c50a4033824604ac4fe8a150622283c132844903460bd410e80f2805b2cec2b08087001a280c0198a09005a2854095829313f500ce0948125025a27ec29c8a150f9e0c441ad8015141d00b6043808f001a280c1888a0f04ca020c09189fd05de09d421b8a0502820372006c00d140e05d450b89b301da00b450a8517051e27fc04d81dd026d003600680a113fd00360b9817702de26cc50b8a01009e00b40768519142a15dc0068a0903b6155c50789ff0dd6027c0b48a05034a28640a58032801b05cc59d8129024a07044fd8539141a021406c8a19001a05aa0eec3c7142507060948125025a27ec29c869b142905ce288802d02ee26ca0b4c1dd171900b650b8169140e05b4500802d0d2227fa0b4c09d02e61512099c129024a04cc4fd40ed825a03b44ff408582d202144ff416982ee05a44ff41738592284a0b4c0ed142d0216092812d13fa28540328085063205d450b8a0703ba11f405085c90aee07ca042c12d142a0c6409289fd1366026c04280da81db05cc0764133849227f2076c1331432281c4d98a0903b6026c0b78a01005a03b40d281a7140a052c2328ae1033a283420684490382283a099c9b3013628240b98a0708fa04cc2b9816f168a08945004085936602140f481dd1412281c0948125025a27ec29c8a1502da280401680750a222cec06fc0510f9d036e141805186be284a006c00d082e08ac506400d86b6008c15482f71419002e028821700162db406f8b93002205a2005c00b001a036a046c30b011908ae096822a85fb112423b42f786c2284a002c411000a0004006840a8107020c4fd421f858e1ada07bc3a101ed06560ca8a8505f628420cac2fd05ee283a06ec21f0329033e1b080dc8087010c06743eb8096033a002c1e700090b1e163869487ab1494142438f871e2bc21dac1530dd9073e26181ce86e715942464107865a0dcc1a44017820e005a1d7c06f06090eb622a83ea802717e4009439b88aa12221c4c4ab0ddd0e0650083f914150d161ce81d683a7008c010820c80f301e40e942df89e61e3216dc4f30db10ade24a820e852f13cc343425b89e61fca125cb3107f5091609380b8844f10ac36442058d26053c36541ed853e0d920e8c1d105c22b94249848083a30b8428a419b8406062c1134185897608fc2074143824e071209cc01b076904d60ac8459045d03b60f68224815b12ec26a839f09d102ae27184e703a102a62c283a3014b012c0b14095848a0814110409386660e22039c3a70285016627a86da806711240ce401f84de0fea009c0131419005e5098a65021229aa009ca690212298a001c29700d603b409a80330026001c0018b3f0149004e04a82970126005c05483c10272154c2a88b8901da04d40c282df05b60e0425d83a307b60f542a78b450b5e049c0098033009602ec57f801f0cee19cc33a8203068a084c1d7857b0d0221640c5846d00b227944f082b513cd007e1c083a309762bfc00b82db0b5e012c063801f033501c600f80c680670e8c1cd83da802716bc1cd803300e206940098063056e02ac03989d113d627a457380ad04b6092c4ee4381826a0e0215bca8b13960adc544438187460f5427284bb07b61364202812d04a50d160358491068a276c15b8abc85b70e8c1ea806b05b50d5e27986cc86ab13cc27c86d8868b0ad416485ff13d10b7e09a83a307aa0eec3a84185812604d41d183d500d60b6c33c41358782024c04a81390aa62d1405483a307b60a5c03582ab04fa0b2c2e08345078204e42a98357055604d41d184b107aa061416dc1270061061633f8683085e1a1209ac9cd13f20e044f840ed87460f541dc8af0815700cc03a40a98746161a039c033002617f40384031847a047a00bc095052e024c00b8345078202a401881390aa60d5405583a307aa17b409589c88063) (ReplayFast.packedGroup 6 0x6de0db84cf017a13cc3da87c106021e7a0dbc4f30e5a053c3da416d88460c0a006c1b7085a003427986d2813f115c04f4143846a093c129413d88ee16e2089c1d70176038c089410d83be146a054c14303c2146a042c585006a02a2006c1b7010a0034086832904710436276800d827a003404283a308ae12ec02d8aff05e20434003400d82da003409e41a78b9606020a1c101046104f628e81d90916021425d8455074616bc2988219008e01dc0a68247027a11742aa814303fa0a3418d81a709e6092438e86ff0dce1b8437c870b0662062c2cc85808493092407f87790ebe1da439382e1031601bc51f424984d60cc42c0857b057e2164124830500de1a2a124c375105620343e680e90335069e27987a70eb61eb43cc879f0de21cb40d387c082870e8c19b81430461091e1dd85bc847f13ec362423781520a841b2423187460cdc0a281d682db10c40bd4085810a150c042843305b5052e2b18592827b12240b6814a810b04f412d84cf027a07642458219029a09ac02384f30df602143b1414b890e171c20e413d8a820764006837d03b2122c10c804703fa091c4f7813d09e60b1c0a5868a810f0e74043402d89e613ec06a8317005a1f7a115c4f309f61eca0ecc4f303b108962bc8180843b0f942ec825d0545085e1d28b068427056c0a98024841f0bbc20c41e7873a13a20f2c1e509e6079a106c17b084e07e627984fb10c9079e3fc842d10e50796213843109e61fea0f0c0a5018d077e19b839f010e02c40eb405f80be029605281f4815302a4144813a82d707e40b541dd874a12c20ecc6cd08621aa20e6c4f30e2d04ce19680bd02660d220e5c33f057504c61278130838311c4287410f821e000c08941b9876e055a0dbc4f30d5105160a282ee834f080c0c581a6835f0f842c5858d06da039416183ff0c2e0bec22041ab840202320d4c4bb0965069e170833301d213fc1c641a58cf202f4346407b80f614aa0d1c7f104621fda0ccc16105d600920cac325032307f4146418f873e144a064c11d0aba03220c6c3a3096104860258120830f0e9c0c3417b89e605ea0bfcb0b091105de27986e082eb01bc00041738722099a084caa5149a042454d411b8982046a0b5c457044505a627984f9105d059e26a84b702c30d0c1a0802481ef04041a180b8808b011407b4157867a0da20a8c44f0911052e0008a73035229d205bc4f30d79028e05b80a2828b00d40e34141803e0f7c598401f88520f7c00f409f82b207e423781550dda091c04f413f82a2055c012413d960a0faa09dc3350a5904de35a8685017a1a4a099c56b0425021e04381d68237130c25e87a6812307ec04840e788ae039a07bc39f09e103ce228840681530cd405440ef8746061a076c23b0b59039e11d81b681bf012458940dd87460f4a06dc4570309036622b8afe81af12ec29740cf817a0d3205bc0b7110211ac44240b788c2119c43e40a39106222c22f8888814302dc106409f83aa072c11b81a28137080c109400588a20012049c14f0bba15f415b83fc811f00d41fa8b090036031a046c4270a69022653d8a7514be271c535860d14dd021e0a18102810b02f41e1408383c2079454f405b8476115c0564057825a0da2029c3b901ed01462698528809f115c2a34039847e047201ac021003a031a004c009149a28dc0d38a44806700cc36186b506de1aea019c03309de1ac2019c37b072d00be17082ff012500b605e85df069900560d780e7041d004656082171519003e2188400801b11640ac8420801708f4129400980122b1c0d58ab8801306b40d48ab4800b0f9c0c74001801a280c0028a11002200044ff8009142a04ac096812713f628244fe853903ca085c032833b063a035a004c005142227fc1e5830b002200345018053001227ec0948123141227f40f28065104500260028a11061600041558011001e28340068a030012049450481e5042e005420682a70a4e0d6c50780690791002600489b3001a280c00581d902fe281a005c9fd000a2844185801101b50026000800514220b145094001942600345018005142200041858a15025a282409589fb042e27fc093853900220f3c06b4001800a28444ff8001141204a4092812d13f614e450a83cb14260d7c06c853f052a0a740c884f9070500060028a110022000400589ff001a280c02981e500120a3c00a89fb025628541e58136802b003450180051422004400581e5027d002e0028a11002200345018065011227f40918125024e27ec5048a1500a2002a008c0a313fd0006206800f141a0014508800d140600044d989ff005a0b3450b8a0b142610441e78a190022003c506800d1406014c017801506b600cc0048291104a0e141de83b3142900ce0078a0d04ca003450181df04ea2812017c005142200345018053141e065412c83210b6e16d42d9859b01de0d4c01c82e703be07645008437140a281c0a281b9033900b60078a0d054a007403040018002003450181e502c2282402781328003284c50b802f000200d2008c06700d2281417e8a0e801f00440028a11001e27ec4ff812b142a0f2c50983d9055e1a92008c00514220c2400789fb024627f4032800d1406014c4ff80a3025228240f28b6d16ce04ac50a82ab011a11e4509835d0536066420684751431003e50989ff000a284405183cf031a))) (q (q (ReplayFast.packedGroup 6 0x11540bc405580aa01a41878b6c81af081434440d38eee1b9439287670eba03fc2d081d0815f02bc34440c589a6114410b40af8d56032c09b807d02ea1a12054c497080102663f584f50fd1023627b87ea80e70e9c062812100e5021e02884ec80f7062c0bf819a80db0e8407c8198805b1294221400f84d603ba000c3550002003c28e81fb00160e94057400f8a0e00040fe800b024a099a000c3f70001002601081ca8003003c0048001084e00b40068085038d00b627d81f2801f00040048169086200b2000c001001205a2000c07b001e0024000814d00da0804279859d105501ee042800f001200040a6806d04020234279882680db13cc3cf400f850600260078427001213b4006808503f100260078431001200b6006808501a213cc105400f89e60004007802d09da053427d822b040202342ce8865010a01b2016c355005a000403d823b02d6115c01f80eb01ad01ee000814d00f6021c042869904020cc42ce85810eaa0ac42fa826f031a1ff2043c7bb04020cc42ce858110fe0ac406886c1080101ee04682010d3100b6000814d031e021c3d18201011a167441f80851085003e279802d09f201ec0078763031a0b7a007c001029a09bc00782b10c0a07bc26883790b7a0eec3ba407b800205343c6807b02d60c9404c817d05ad01ee3b182790152003c2f182b105ca181403d84d109861d62068c44f03fa088a054c76306fa1dca052c8cd0b59024e139834a810b113c0e0400189e6000411f402d89f61dfa004c42f05b500061aa825903fa00b40fe80930002115c11d80e702d6129c2e5847104a6093c08340018126054423881fd0002002411184e30961002612c845d010a02940e7807d023613440048600814b13cc0d5409383fa024c04880e702d62b840d3401983ea02940b18019018d000612c81fd000200b6006844f0446122423881e480030e7426a800108ae05ac02d8aff0196128424d89ab073a04c40dc83b702460342000c09304b2000423880d309e606b4118811b09a218042be86cd048206bc054802c835f087c3b985890f4506b612c8093000211c4279825b03570964065821f0d9a0a145368a7f0d16053c145400183fa0964287844f00fa096c06584f3043e29b453b8001035a1a2a0cfc39f03a901de0fd807682ff053c0d7409384b2067c049815103fa096404283250b2d034e12c82490109024e049825902f6024c1bf84d10c0213cc144868a81270dfc268860102a211740fe8259035605fc192807d01a600261ab84f30d1617ac04980090ed21de407f818315c906ae124825902ff0d5c1bf84d10c02177427981ab012605fa0d5c7690f0a007c3b1419f82f613cc27d80d504561d1c0d5886482ff1d3c132873082a307f40bf824f00fa05440cf4265803e1cd2042c13d010a09c20cfc265033e0022145c2790ed105fe0fe817e8513024c06a428389e61da212dc03501530cdc1cf80a88357053c0d5418f89fa021e13984010bca0c7c198825b042900d61d18337005a00d4043818e850312ec2698453032501ee139834700f509e6139826f0fe509c627986bd06f21aa2136c4e704a5099e1d2823d1639063e01a818e84cb13cc345426383ee14020bbc39d0a4100d601a817684b702f43784259875a0d5209ec4f3027a1aa212bc39d03e1090603d86ac8473115411142378d7e0b8435541f389f2204a0e8c0e903a1071e27d880e810f071c00c8086834707cc0d1421b87fe14ec1ef887c8027004c15c85f6841b28bc52489bb147628743068a5084171fec40084270ff107ce0f9883b04da09c440f41f384de09c440241ed884a1b5a0f3c4d503cd078e29b82e30875076e13986b4831320741b2402b83b600aa008cacf002206220efc6bb0d7e0ec436d419387462bfa00bc017032619ec33e83b10d0d075e2b78696813b005c10d4075852e1a12015c09d03e6214403a4029805600a400041d5866e075412f81d683bb0f7423f41d9829a06d20eac3370ab502560c18094839f132c19a823682f705ec1e641cd80420f120dbc45701ad060646681d482ef0bbc0ef404b80960a2a09ec37d0d6d04c61bb838706e1044e1ed8032801b13e4006410d899607b2016c307021a09dc177400d85b600b4006816b0a39041e5a7818080ef08ec22b854d012100b60168077001a0c940f184e307b503de10580f680ef00b409e802d041901be265829f066a0d92016c02d0a3a0774006402d80de122c006821904f20a04135848f08aa07f411189ef00ee133c016832280ef08d4098406f80de01dc006818d01a901be0378077001a063418b406f82ee080403b800d03fa063427984fb02f601b440b874707c201bc0a784af039e13ac2c08583065609ac07282bf05860b7430b810708760b642ca839f0226063a0bbc00d00ee0634115410788ba10e41b940778a82041c12081070c2a133c03b810701fe13cc3b482c7060101de0068107029a07f427987270ed203540378325091a032c163800100ee2dcc16a84170301041e0838177036e073410084f30dfe100c38e4177820e07340a78176836f13cc3784107836e076405e815d0b060b9427d800d099e041c27983c30bf608e4139817b10ae0926192859084732024406881704630edc0f0c32507b1076605e815d0b060b94083800d099e0804279846304d60fe40bd82d310a5) (ReplayFast.packedGroup 6 0x80404286d101a21aac36583e302820cac19786b503520e8c00c4005802a002c001800509e60042005c0050002002c0024015800a13cc27c866e802313ec32f400b89e6199a002c01b0016184c002866b002a1994001866d004a187c008864b0c5a01940318067093a152407282c3087e06ca008c00b0c26009430f80050cd6006c00a8665097200ec032806900c6019c1d185af0c5a18dc0cd858d01ca0afc1618011036a07742204025802a199425c803b00360194034823b03ce195401282e9005a0e2c325802b875216f2012c01b002a1994001866d000a19ac03480670be200aa00ac03b000a19ac00d84690be617c41a880150c3e00bc01686370c96135c00b4015802a18b2002c62d0016184c012861f00c6019c01d8037046a18dc314858d01ca0afc30b8665002207640024037804a187c01b84d30016184c00d806500d2018c27481e707461954222864a806f018c03384bb097218b43258665005a15b430b40258016184c00d806300ce08ec14084530c9600b42c7802f0c6e065c01281e700ea22dc3168101008602f446940258c26019403480630caa11342e982f9004900be314862c805b002c309806500c60b74012c49d0c59002e00d862d00160e9411e824f0c6e009405d859e8057140c338401580c6019c24c400b8c5a002c0fb861f0ce2006c00581eb00d2018c03381fd0c6219b410080150366053c2b48665055a0134281866a804b1424314401b8ce213dc32e401184d601a430c8640800f006c1d3823b023a0cd42e8823b0022006c0398061000e12ec012825d07c600ac1594025866a08ec00d8073018600942e8801102aa04e2003c33509aa12942698189000e04a402b401b83ee0494005401180de08ec25d803f00220a040434011807e1434008827f008e031c05880b30082000413e826b006e08ec25d808f033e02d400d8211061a060c051802d055a12fc0b8402d80021b442ed802e8037006c05d86d1005a05340528457009200be01785e68093028c0b885db055a00340f1402d8436179418f802d08ae026404d8398807f004413b8049007e04fa024c4e3008e004413f823b00f22b840fb8224807f00441a783a3066a012425584ed009e00fc0708366809313b402782cb01c20daa023c03701b6091c2764041802209f4123817a807f04ac122401188b608ec20481f702ca00fc02484dd0486053405d833502761754058807f0156142c0c180410b8608542bd88590022080c2ba8220808300040bd403f83ee08ec20484e309ba06040b2403789a6135426d84090f36001c19a810d08ee098a017c06d0d9e1b1c21786d080531a74279869e802f12ec0c94013829e0f84101818b017e105427585810af600dc07282c310b2185c0d8843d08820efc04b810b05f607a41898b76802302343ee4009849a1a4a001c003073a12c40018455002200241ce83b90389002622a82690011004619b8260801300a417740038012000c1ec4009800614cc0148009001a1154014861d0012004c00180110b7a032c09b89c4802300a4001801100120c6c00b86a70daa1aac35f86850d260b0416484b50b5616fc06785bd0d69005e22a80290c3a00bc00b8009013e01f403b8a58805f00a4004800c802f0044023400d846e1b52004c25902b200241bf801104b205340148017027a003426881d70c0215f4198824c802f000c2de4009800616f422a83e5005e086412c8011008e2dfc0098029001a03ac00184b901962c14143825d03fa050c0e9810300120dc4543801700bd00be08c822e802700440018455007e08bc23783e90082017406e828680230784001c19507761154114802905e20ea425c83f708f206440fe83ad0a1e0c6c1e88047029a0eac0ad815908ba16bc093812d025611dc030819d02de103410c85c7043a0e242548013160a02e405d800304e209ac069802f00a208542c08583057e0b7408780e90e820ebc4054003841a0044001800d086a2a8c5538aab1552020c1ac811700a9004e06086e906e20224009805e805f1bf438d8707005e1c22028c7e50f961f4401787d8805307f40a1808b0dda12e40288029037d022e0fe814304720f9c1d18135011501de355827b0d0900a60fe845507ce06ec11c802907aa2bc4096812507e101d627084a3046501c6263832d09bd01b603682270d9501b621381ec80bf0694350404d89720312019c0bd015100ae19386030651006e00d8070805300a422a8487088e17a41178af1009a00ac1ce839307ad00ae1dc825702a60582014c4550c3a0f9c07986ed013a2bc412f8029064a0f542bf80fd042500a622a861d01e62bc412f802b005203cc376804d07ce017c104803280bf12e40a981668067051c05040298052115430e80f300561bb404e8af107ce013412f84b902ae017c1da82ed00da059c07b807507ce12b4019407584ea152c244403383fe1bb40a68077006602bc18b80b7064604cc06a405f84be0f9c26984b9016a037c1ca812e8057115430e83e701e61bb404e815309522bc417680fd03e2081c1368483045900a622a861d01e60f9c3768af107aa0cdc04e857f073e054c02f401380ea004c2b385f7021200a4015409d81e62bc41c986ed009a0e3c1f384d302e612e41dc83bd064e12b4077839b08e20d8c2ae804d099a052417680b5019200cc04e40ef87ce)) (q (ReplayFast.packedGroup 5 0x2c6c00740098016004c00686bf000e1a140028009002a115c2d1401785e6008c010801d0672070a00ac3a30976005c2d78081005203a4078890f014e0bcc01180ec8013002400886ca8013004c35f86b5065e001c09b86ab0d0a002404985c5063e057434b4013800e13541ce80590dae000c00980d700b603640b5813701960a140d188d88027016436b80030d960e7400480070d0a1aac00586d503421ad419b8035008a05140938344800f004435586cb002a001c13786a7031a168a003c015000e0cdc0294007802a002c36a86cb07c20e9411e86ab0d7e0034009811f00d6057c18180d70b52001c58686bb03be2b72009c00b001a1afc00a80130d961aac00286d501c6045400c85cd0b9e0db415f82c30a76169c25a853701ae11ec07386d68033002c00686bf00560e2a00ac01301761b2c1d286ab00161b5435a8273002a01ac01880e300321afc2d885bb083d00661d2801500d600c436586ab0d6a09cc00984850176002c36a83e1001203ec36d8029040601c410786ba802b004c242804b0d961aac35a8273017604141e0800b002a073424f803d019a28ac4dc80270d1d0056355800b0d7e00340b685b08027002c36a86cb07c20e9411e86ab0b26047403580e30026006400d86b504e6007c35f800d0029007e01486db02ee1aac35a800904060e9435d832d098e095412881130b520c6c182401b847a0e9408e80e30b2601ac003800f0d76006c02d85a28037002c36a86ab0d7e0034199830308e62b8a00cc23d074a0474071859300d61aac00586d509ae178435f800d002a1ad406d85a2802b09cc28f841e802708f41d2811d01c6164c035800b0daa1b2c1f086ab00121a2406b807b00521784006815f0296061c0ed4005829a002400985e5063e005400c80050476135c00d8137036e168a00dc4d70026176c58686ab003202ec002800b0daa0e942c980390bc2072407186bf030a107c35a4019829a002400986090bc9004e00886cb00161b540a6853b000a1aac13786a702d6168a002c0090d12004400586d50d960f840a6860f002602ec00281370d5601dc007815f0a360032009c00900b21b5c00886970402002c34486cb029a1b5410a85230b020ac435586dd04de1ad40c686a6800b001407a80130051004600185a280171b6c22583ef00061b2c35586db010a1b440fe80d107c61a5c00f85db10b2002c0a680d7037a024404a80288017000c36586ab00161afc04286d101a20f8c00f85e5063e1b6c26283df00121a5c100842904de092c2278011002b02fc0144011801208d405686b5065a00cc35d81110d09002e36d8003089e134c00486970992) (q (ReplayFast.packedGroup 1 0x13cc11f84f309f2000400186d8800300041ab400587de001c00480af0022002c00380130746005c0048077001a1aac00286d50d96035c1f0815f1466) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19631 : (runProg 6 (evenMask 217) (s19631,get4 s19631 0) p19631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h79 h80 h84 h92 h96 h102 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5707 u124 124) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1239 57),Z6887,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2586 u54 54) u58 58),Z3859⟩,⟨⟨(R u7 Z302 7),(R Z5866 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1754,Z7151,Z1754,Z1754⟩,Z2908,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z644,Z6240,Z644,Z644⟩,(R (R Z1948 u46 46) u54 54),Z3318,Z5014⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6580,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2264 u12 12),Z3568,(R (R Z5406 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5742 u102 102) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6923,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2664 u116 116),(R (R Z4271 u90 90) u102 102)⟩,⟨⟨(R u7 Z342 7),Z6008,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1805,(R Z7428 u80 80),Z1805,Z1805⟩,(R u121 Z2952 121),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z703,(R Z6308 u80 80),Z703,Z703⟩,Z2052,Z3376,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R Z1074 u69 69),(R Z6668 u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u126 Z2384 126),Z3647,(R (R Z5471 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5784 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1553,(R Z6978 u108 108),Z1553,Z1553⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R Z462 u12 12),Z6080,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1834,(R (R Z7628 u108 108) u116 116),Z1834,Z1834⟩,(R u57 Z3021 57),(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6392,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2126 121),Z3441,(R Z5290 u124 124)⟩,⟨⟨Z1108,(R Z6733 u80 80),Z1108,Z1108⟩,Z2454,Z3712,(R (R Z5505 u91 91) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5841 u124 124),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u65 Z1694 65),Z7059,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2827,Z4679⟩,⟨⟨(R u79 Z532 79),Z6168,(R u79 Z532 79),(R u79 Z532 79)⟩,Z1879,(R u126 Z3206 126),(R Z4936 u127 127)⟩,⟨⟨Z935,Z6468,Z935,Z935⟩,Z2198,Z3517,(R Z5353 u90 90)⟩,⟨⟨(R u7 Z1143 7),Z6822,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2512 57),Z3780,Z5577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5724 u102 102) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 Z1279 121),Z6892,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2611,Z3868⟩,⟨⟨(R u7 Z309 7),(R (R Z5871 u124 124) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1761 u102 102),Z7241,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2926 u116 116) u128 128),(R (R (R Z4782 u12 12) u76 76) u124 124)⟩,⟨⟨Z654,Z6260,Z654,Z654⟩,(R u7 Z1984 7),Z3322,(R Z5034 u124 124)⟩,⟨⟨Z1027,(R Z6596 u116 116),Z1027,Z1027⟩,(R (R Z2316 u46 46) u61 61),Z3589,(R (R Z5414 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5748 u102 102) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1484,(R Z6937 u80 80),Z1484,Z1484⟩,Z2669,(R Z4299 u90 90)⟩,⟨⟨(R u1 Z389 1),Z6028,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z7470 u80 80) u108 108),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2956 121),(R (R (R Z4848 u12 12) u76 76) u127 127)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z6332 u80 80),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R (R (R Z2079 u72 72) u102 102) u103 103),Z3385,(R Z5218 u91 91)⟩,⟨⟨Z1079,Z6688,Z1079,Z1079⟩,Z2401,Z3671,(R Z5481 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5788 u124 124) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6988 u108 108),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2761,Z4579⟩,⟨⟨(R Z488 u76 76),Z6104,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1838,(R Z7674 u108 108),Z1838,Z1838⟩,(R u57 Z3031 57),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z6408,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2159 u46 46) u58 58),Z3455,Z5299⟩,⟨⟨Z1121,Z6748,Z1121,Z1121⟩,(R u64 Z2462 64),Z3732,(R Z5538 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5849 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1704 65),(R Z7075 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2831,Z4711⟩,⟨⟨Z609,Z6184,Z609,Z609⟩,Z1897,(R (R u126 Z3210 126) u128 128),(R (R Z4955 u91 91) u102 102)⟩,⟨⟨Z943,Z6484,Z943,Z943⟩,(R Z2238 u108 108),Z3527,(R (R (R Z5372 u90 90) u102 102) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6832,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2541 121),Z3801,(R Z5584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5734 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6896,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2620,Z4111⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5968,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1770,(R Z7300 u80 80),Z1770,Z1770⟩,(R u57 Z2940 57),(R (R (R Z4795 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6276,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u7 Z1992 7),Z3351,(R Z5040 u124 124)⟩,⟨⟨Z1046,Z6632,Z1046,Z1046⟩,Z2332,Z3596,(R (R Z5420 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1497,Z6947,Z1497,Z1497⟩,Z2680,(R (R Z4363 u91 91) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z6044 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1824,(R Z7508 u108 108),Z1824,Z1824⟩,(R u121 Z2961 121),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z6352,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,(R u57 Z2093 57),Z3412,(R Z5257 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6712 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2413,Z3679,(R (R Z5492 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5801 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z7005 u108 108),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,(R u126 Z2803 126),Z4635⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6120,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1857,(R Z7823 u108 108),Z1857,Z1857⟩,(R (R Z3095 u28 28) u58 58),(R (R (R Z4896 u12 12) u76 76) u124 124)⟩,⟨⟨(R u84 Z891 84),Z6432,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z2183 u108 108),Z3470,Z5307⟩,⟨⟨Z1126,Z6768,Z1126,Z1126⟩,Z2482,Z3739,(R Z5557 u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5855 u124 124),Z268,Z268⟩,⟨Z1726,Z7111,Z1726,Z1726⟩,Z2852,(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R Z623 u15 15),Z6204,(R Z623 u15 15),(R Z623 u15 15)⟩,(R (R (R Z1921 u69 69) u102 102) u103 103),Z3231,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨(R u84 Z999 84),Z6508,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2244,Z3545,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R Z1206 u32 32),(R Z6867 u116 116),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u121 Z2548 121),Z3808,(R Z5670 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5738 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1363 u28 28),Z6900,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2660 u116 116),Z4227⟩,⟨⟨(R u7 Z338 7),Z5984,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1789,Z7337,Z1789,Z1789⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R (R Z4812 u12 12) u76 76) u91 91) u127 127)⟩,⟨⟨(R Z699 u80 80),Z6292,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1997 7),Z3357,(R Z5050 u127 127)⟩,⟨⟨Z1067,Z6652,Z1067,Z1067⟩,Z2344,Z3620,(R (R Z5430 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5773 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u126 Z1536 126),Z6965,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2735,Z4491⟩,⟨⟨Z436,Z6056,Z436,Z436⟩,⟨Z1828,(R Z7520 u116 116),Z1828,Z1828⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z6372,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,(R u121 Z2117 121),Z3425,(R Z5275 u124 124)⟩,⟨⟨Z1103,Z6723,Z1103,Z1103⟩,(R u79 Z2431 79),Z3696,(R Z5500 u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5829,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u1 Z1666 1),(R Z7025 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2816 126),Z4659⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z6138,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1871,(R (R Z7844 u108 108) u116 116),Z1871,Z1871⟩,(R u126 Z3197 126),(R (R (R Z4902 u12 12) u76 76) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6448,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2188 u108 108),Z3501,(R (R Z5317 u90 90) u91 91)⟩,⟨⟨(R u7 Z1135 7),Z6794,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),Z3763,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5862 u124 124) u127 127),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1741,Z7137,Z1741,Z1741⟩,Z2878,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z632,Z6224,Z632,Z632⟩,Z1928,(R u64 (R u62 Z3275 62) 64),(R Z4978 u127 127)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z6528 u116 116),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2250,Z3551,(R (R Z5396 u90 90) u127 127)⟩,⟨⟨(R u84 Z1221 84),(R (R Z6879 u108 108) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2576,Z3833,(R Z5697 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5710 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),Z6888,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2607 u116 116),Z3861⟩,⟨⟨(R u7 Z303 7),(R (R Z5868 u124 124) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1758,Z7152,Z1758,Z1758⟩,Z2914,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R Z650 u69 69),Z6244,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1949 u46 46) u54 54),Z3319,(R Z5019 u124 124)⟩,⟨⟨Z1023,Z6584,Z1023,Z1023⟩,(R Z2267 u12 12),Z3569,(R (R Z5407 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5744 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6925,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2665,(R Z4275 u90 90)⟩,⟨⟨(R u7 Z343 7),Z6012,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z7440 u80 80) u108 108),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u121 Z2953 121),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z6316 u80 80),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,Z2055,Z3378,(R Z5198 u90 90)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6672,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u126 Z2386 126),Z3649,(R (R Z5472 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5785 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1564,Z6979,Z1564,Z1564⟩,Z2749,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨Z473,Z6090,Z473,Z473⟩,⟨Z1835,Z7637,Z1835,Z1835⟩,(R u57 Z3022 57),(R (R (R Z4887 u12 12) u76 76) u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z6396 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2128 121),Z3443,Z5294⟩,⟨⟨Z1112,Z6741,Z1112,Z1112⟩,Z2459,Z3713,(R (R Z5507 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5842 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1695 65),Z7061,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2828,Z4683⟩,⟨⟨Z599,Z6172,Z599,Z599⟩,Z1885,(R u126 Z3207 126),(R Z4942 u90 90)⟩,⟨⟨(R Z938 u20 20),Z6472,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2207,Z3519,(R (R Z5362 u90 90) u127 127)⟩,⟨⟨(R u7 Z1145 7),Z6823,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2518 57),Z3782,(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5730 u102 102) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1280 121),Z6893,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2612 u116 116),Z3875⟩,⟨⟨(R u7 Z310 7),(R (R Z5872 u124 124) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1763 u102 102),(R Z7244 u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2928 u128 128),(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨Z657,Z6264,Z657,Z657⟩,(R u7 Z1986 7),Z3324,(R Z5035 u127 127)⟩,⟨⟨Z1032,Z6600,Z1032,Z1032⟩,(R (R Z2319 u46 46) u61 61),Z3593,(R (R Z5415 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5749 u102 102) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1487,(R Z6938 u80 80),Z1487,Z1487⟩,Z2671,(R Z4303 u90 90)⟩,⟨⟨(R u1 Z392 1),Z6032,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1818,(R (R Z7475 u80 80) u108 108),Z1818,Z1818⟩,(R u121 Z2957 121),(R (R (R (R Z4857 u12 12) u76 76) u102 102) u124 124)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z6340 u80 80),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,Z2083,Z3386,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨Z1082,(R (R Z6694 u108 108) u116 116),Z1082,Z1082⟩,Z2402,Z3674,(R Z5483 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5792,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6989,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,Z2767,(R Z4583 u124 124)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6108,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1845,Z7675,Z1845,Z1845⟩,(R u121 Z3058 121),(R (R (R Z4892 u12 12) u76 76) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6416,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2161 u46 46) u58 58),Z3456,(R Z5301 u124 124)⟩,⟨⟨Z1123,Z6753,Z1123,Z1123⟩,Z2463,Z3733,(R (R Z5540 u102 102) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5850 u124 124),Z247,Z247⟩,⟨Z1712,(R (R Z7078 u80 80) u108 108),Z1712,Z1712⟩,Z2836,(R Z4715 u124 124)⟩,⟨⟨Z618,Z6188,Z618,Z618⟩,Z1914,(R u64 Z3219 64),(R Z4958 u91 91)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z6488 u116 116),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,(R Z2239 u108 108),Z3531,(R Z5375 u90 90)⟩,⟨⟨Z1182,Z6833,Z1182,Z1182⟩,(R u121 Z2542 121),Z3803,(R (R Z5586 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5735 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6897 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2623,(R Z4115 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z5972 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1771,(R (R Z7303 u80 80) u108 108),Z1771,Z1771⟩,(R u57 Z2945 57),(R (R (R (R Z4797 u12 12) u76 76) u90 90) u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6280 u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u7 Z1993 7),Z3352,(R Z5041 u127 127)⟩,⟨⟨Z1047,Z6636,Z1047,Z1047⟩,Z2336,Z3609,(R Z5423 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5768,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1498,Z6953,Z1498,Z1498⟩,Z2683,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R u65 Z421 65),Z6048,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1825,Z7509,Z1825,Z1825⟩,(R u121 Z2962 121),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z6356,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,(R u57 Z2095 57),Z3413,(R (R Z5266 u102 102) u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6713,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2423 u15 15),Z3689,(R (R Z5493 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5806 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z7013,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,(R u126 Z2807 126),Z4639⟩,⟨⟨Z493,Z6122,Z493,Z493⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7825 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4897 u12 12) u76 76) u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z6436 u108 108),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z2185 u108 108),Z3471,(R Z5308 u124 124)⟩,⟨⟨Z1127,Z6772,Z1127,Z1127⟩,(R (R Z2501 u108 108) u128 128),Z3741,Z5559⟩⟩,⟨⟨⟨Z269,(R Z5856 u127 127),Z269,Z269⟩,⟨Z1729,(R Z7114 u108 108),Z1729,Z1729⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z625 u15 15),Z6208,(R Z625 u15 15),(R Z625 u15 15)⟩,(R (R Z1922 u69 69) u102 102),(R u64 (R u62 Z3265 62) 64),(R Z4968 u102 102)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z6512,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2245,Z3547,(R (R Z5381 u90 90) u127 127)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),(R Z6874 u108 108),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u121 Z2551 121),Z3809,(R Z5671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5739 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1364 u28 28),Z6911,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2661 u116 116),Z4239⟩,⟨⟨(R u7 Z339 7),Z5988,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1790,(R Z7351 u116 116),Z1790,Z1790⟩,(R u121 Z2949 121),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R Z700 u80 80),(R Z6296 u80 80),(R Z700 u80 80),(R Z700 u80 80)⟩,Z2030,Z3372,(R Z5052 u124 124)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6656,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2346,Z3635,(R Z5447 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5777 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6967 u108 108),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R Z2740 u54 54) u61 61),(R Z4531 u102 102)⟩,⟨⟨Z440,Z6060,Z440,Z440⟩,⟨Z1830,Z7533,Z1830,Z1830⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4874 u12 12) u76 76) u124 124)⟩,⟨⟨Z811,Z6376,Z811,Z811⟩,(R u121 Z2119 121),Z3427,(R Z5276 u127 127)⟩,⟨⟨Z1105,(R Z6727 u108 108),Z1105,Z1105⟩,(R u79 Z2434 79),Z3707,(R (R Z5502 u91 91) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5831 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u1 Z1672 1),Z7026,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2821 u102 102),Z4663⟩,⟨⟨(R Z517 u12 12),Z6144,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1873,(R (R Z7849 u108 108) u116 116),Z1873,Z1873⟩,(R u126 Z3198 126),(R (R (R (R Z4903 u12 12) u76 76) u124 124) u127 127)⟩,⟨⟨(R u84 Z906 84),Z6452,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2189,Z3503,(R (R (R Z5326 u90 90) u91 91) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z6804 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),Z3775,(R Z5565 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5863,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1746,(R Z7141 u108 108),Z1746,Z1746⟩,Z2884,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z635,(R Z6228 u116 116),Z635,Z635⟩,Z1931,(R u64 (R u62 Z3276 62) 64),(R Z5001 u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6532,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2254,Z3563,(R Z5399 u90 90)⟩,⟨⟨(R u96 Z1223 96),Z6884,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R (R Z2581 u54 54) u58 58),Z3837,(R Z5701 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5715 u102 102) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),Z6889,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2608 u116 116),Z3862⟩,⟨⟨(R u7 Z305 7),(R Z5869 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1759 u102 102),Z7158,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2920,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨⟨Z652,Z6248,Z652,Z652⟩,(R (R Z1950 u46 46) u54 54),Z3320,(R Z5020 u127 127)⟩,⟨⟨Z1024,(R Z6588 u108 108),Z1024,Z1024⟩,Z2295,Z3570,(R (R Z5411 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5745 u102 102) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6926,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2667,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z344 7),Z6020,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z7442 u80 80) u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2954 121),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z6324 u80 80),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z2073,Z3382,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z1076,Z6680,Z1076,Z1076⟩,(R u126 Z2390 126),Z3651,(R Z5474 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5786 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1566,(R Z6980 u116 116),Z1566,Z1566⟩,Z2755,Z4563⟩,⟨⟨Z484,Z6092,Z484,Z484⟩,⟨Z1836,(R Z7639 u108 108),Z1836,Z1836⟩,(R u57 Z3029 57),(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6400,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2136,Z3445,(R Z5296 u124 124)⟩,⟨⟨Z1114,Z6742,Z1114,Z1114⟩,(R u64 Z2460 64),Z3715,(R Z5534 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5846 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1698 65),(R Z7064 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2829,(R Z4687 u124 124)⟩,⟨⟨Z605,(R Z6176 u80 80),Z605,Z605⟩,Z1888,(R u126 Z3208 126),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R Z940 u20 20),Z6476,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2236 u108 108),Z3521,(R (R Z5363 u90 90) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R Z6825 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2535 121),Z3783,(R Z5582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5731 u102 102) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6894,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2613,Z3881⟩,⟨⟨(R u7 Z313 7),Z5956,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1764 u102 102),(R (R Z7288 u108 108) u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R (R Z2929 u116 116) u128 128),(R (R (R Z4787 u12 12) u76 76) u90 90)⟩,⟨⟨Z663,Z6268,Z663,Z663⟩,(R u7 Z1987 7),Z3325,Z5036⟩,⟨⟨Z1038,Z6620,Z1038,Z1038⟩,(R (R Z2320 u46 46) u61 61),Z3594,(R (R Z5416 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5750 u102 102) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1495,(R Z6939 u80 80),Z1495,Z1495⟩,Z2674,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u1 Z398 1),Z6036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1822,(R (R (R Z7484 u80 80) u108 108) u116 116),Z1822,Z1822⟩,(R u121 Z2958 121),(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z6344 u80 80) u116 116),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R u57 Z2086 57),Z3388,(R (R Z5221 u91 91) u127 127)⟩,⟨⟨Z1088,(R Z6704 u116 116),Z1088,Z1088⟩,Z2404,Z3675,(R (R Z5487 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5795 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1579 u15 15),(R Z6990 u116 116),(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2770,Z4607⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6112 u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1848,(R (R Z7728 u108 108) u116 116),Z1848,Z1848⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨Z864,Z6424,Z864,Z864⟩,(R (R Z2162 u46 46) u58 58),Z3458,(R Z5302 u127 127)⟩,⟨⟨Z1124,(R Z6762 u116 116),Z1124,Z1124⟩,(R u64 Z2464 64),Z3737,(R (R Z5541 u102 102) u127 127)⟩⟩,⟨⟨⟨Z262,(R Z5851 u127 127),Z262,Z262⟩,⟨Z1723,(R Z7093 u116 116),Z1723,Z1723⟩,Z2839,(R Z4723 u124 124)⟩,⟨⟨(R Z620 u15 15),Z6192,(R Z620 u15 15),(R Z620 u15 15)⟩,(R (R (R Z1919 u69 69) u102 102) u103 103),(R u64 Z3220 64),(R Z4961 u91 91)⟩,⟨⟨(R u84 Z997 84),Z6492,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2241,Z3533,(R Z5376 u90 90)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z6864,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u121 Z2544 121),Z3805,(R (R Z5661 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5736 u102 102) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6898,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2632,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z336 7),Z5976,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1787,Z7308,Z1787,Z1787⟩,(R u57 Z2946 57),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127)⟩,⟨⟨Z683,Z6284,Z683,Z683⟩,(R u7 Z1995 7),Z3353,(R Z5045 u124 124)⟩,⟨⟨Z1049,Z6644,Z1049,Z1049⟩,Z2339,Z3610,(R Z5426 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5770,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6955 u108 108),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R Z2688 u20 20),Z4411⟩,⟨⟨(R u65 Z422 65),Z6052,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1826,(R Z7510 u116 116),Z1826,Z1826⟩,(R u121 Z2963 121),(R (R (R Z4866 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6360,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,(R u121 Z2112 121),Z3415,(R (R Z5267 u102 102) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6715,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2425 u15 15),Z3690,(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5822 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1659,(R Z7023 u108 108),Z1659,Z1659⟩,(R u126 Z2809 126),(R Z4643 u124 124)⟩,⟨⟨Z509,Z6124,Z509,Z509⟩,⟨(R Z1867 u116 116),(R Z7827 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4899 u12 12) u76 76) u124 124)⟩,⟨⟨Z897,Z6440,Z897,Z897⟩,(R Z2186 u108 108),Z3472,(R Z5309 u127 127)⟩,⟨⟨Z1128,(R Z6775 u108 108),Z1128,Z1128⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3754,Z5561⟩⟩,⟨⟨⟨Z270,(R Z5858 u124 124),Z270,Z270⟩,⟨Z1735,(R Z7124 u108 108),Z1735,Z1735⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z4735 u12 12) u76 76) u90 90)⟩,⟨⟨(R u79 Z628 79),Z6212,(R u79 Z628 79),(R u79 Z628 79)⟩,(R (R Z1923 u69 69) u103 103),(R u64 (R u62 Z3266 62) 64),Z4971⟩,⟨⟨(R u84 Z1002 84),Z6516,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2247,Z3548,(R (R Z5389 u90 90) u127 127)⟩,⟨⟨(R (R Z1208 u20 20) u32 32),(R Z6876 u116 116),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2556,Z3823,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5740 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1447,(R Z6913 u108 108),Z1447,Z1447⟩,(R Z2662 u116 116),Z4243⟩,⟨⟨(R u7 Z340 7),Z5996,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1791,(R (R Z7393 u108 108) u116 116),Z1791,Z1791⟩,(R u121 Z2950 121),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z701 u80 80),(R Z6300 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,Z2035,Z3373,(R Z5053 u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6660 u108 108),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u126 Z2377 126),Z3642,(R (R Z5459 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5778 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6974,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R (R Z2741 u54 54) u61 61),(R Z4539 u102 102)⟩,⟨⟨Z459,Z6068,Z459,Z459⟩,⟨Z1832,(R Z7550 u116 116),Z1832,Z1832⟩,(R u57 Z3019 57),(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6380,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2121 121),Z3428,Z5277⟩,⟨⟨Z1106,Z6731,Z1106,Z1106⟩,(R u79 Z2440 79),Z3708,(R Z5503 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5834 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z1689 65),Z7046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2825,(R Z4667 u124 124)⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z6148,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,Z1874,(R u126 Z3199 126),Z4929⟩,⟨⟨(R Z915 u90 90),Z6460,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2194,Z3505,(R (R Z5338 u90 90) u124 124)⟩,⟨⟨(R u7 Z1139 7),Z6807,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2507,Z3776,(R Z5570 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5864 u124 124),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1752,Z7149,Z1752,Z1752⟩,Z2885,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u79 Z638 79),Z6232,(R u79 Z638 79),(R u79 Z638 79)⟩,Z1937,(R u64 (R u62 Z3278 62) 64),(R (R Z5010 u102 102) u124 124)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z6572,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2256,Z3564,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨(R u96 (R u84 Z1226 84) 96),Z6885,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,(R (R Z2582 u54 54) u58 58),Z3840,(R Z5704 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5716 u102 102) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1254 57),Z6890,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2610 u116 116),Z3866⟩,⟨⟨(R u7 Z306 7),(R Z5870 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1760 u102 102),(R (R Z7168 u108 108) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2925 u116 116) u128 128),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨Z653,Z6252,Z653,Z653⟩,(R u7 Z1981 7),Z3321,(R Z5027 u124 124)⟩,⟨⟨Z1025,Z6592,Z1025,Z1025⟩,Z2310,Z3572,(R (R Z5413 u90 90) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z5746 u102 102) u127 127),Z35,Z35⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6928 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2668,(R Z4291 u90 90)⟩,⟨⟨Z387,(R Z6024 u116 116),Z387,Z387⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z7457 u80 80) u108 108),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u121 Z2955 121),(R (R (R Z4847 u12 12) u76 76) u124 124)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z6328 u80 80),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R (R (R Z2078 u72 72) u102 102) u103 103),Z3384,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨Z1077,(R Z6684 u116 116),Z1077,Z1077⟩,(R u126 Z2393 126),Z3663,(R (R Z5480 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5787 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1568,Z6986,Z1568,Z1568⟩,Z2757,Z4575⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6100,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1837,(R Z7641 u116 116),Z1837,Z1837⟩,(R u57 Z3030 57),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6404,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2157 u46 46) u58 58),Z3451,(R Z5297 u127 127)⟩,⟨⟨Z1118,(R Z6744 u108 108),Z1118,Z1118⟩,Z2461,Z3727,(R Z5537 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5848 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1703 65),(R Z7073 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2830,(R Z4691 u127 127)⟩,⟨⟨Z606,Z6180,Z606,Z606⟩,Z1894,(R u126 Z3209 126),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z6480 u108 108),(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2237 u108 108),Z3524,(R (R (R Z5371 u90 90) u102 102) u124 124)⟩,⟨⟨(R u7 Z1148 7),(R Z6827 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2538 121),Z3795,(R Z5583 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5733 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6895,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2619,(R (R (R Z4041 u12 12) u76 76) u124 124)⟩,⟨⟨(R u7 Z316 7),Z5964,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1765,(R Z7298 u80 80),Z1765,Z1765⟩,(R (R Z2930 u116 116) u128 128),(R (R (R Z4793 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6272,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u7 Z1990 7),Z3326,Z5038⟩,⟨⟨Z1044,Z6628,Z1044,Z1044⟩,Z2323,Z3595,(R (R (R Z5417 u90 90) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5751 u102 102) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1496,(R (R Z6942 u80 80) u108 108),Z1496,Z1496⟩,Z2677,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u65 Z415 65),Z6040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1823,Z7506,Z1823,Z1823⟩,(R u121 Z2959 121),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z6348 u80 80),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,(R u57 Z2089 57),Z3390,Z5231⟩,⟨⟨(R Z1097 u30 30),Z6708,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2407,Z3677,(R Z5490 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5800 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z7003,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,(R u126 Z2800 126),Z4623⟩,⟨⟨(R Z491 u90 90),Z6116,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1851,(R (R Z7792 u108 108) u116 116),Z1851,Z1851⟩,(R u64 Z3088 64),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨Z882,Z6428,Z882,Z882⟩,Z2180,Z3469,(R Z5306 u127 127)⟩,⟨⟨Z1125,(R Z6764 u80 80),Z1125,Z1125⟩,Z2472,Z3738,Z5552⟩⟩,⟨⟨⟨Z267,(R (R Z5852 u124 124) u127 127),Z267,Z267⟩,⟨Z1724,(R Z7103 u108 108),Z1724,Z1724⟩,Z2840,(R Z4727 u127 127)⟩,⟨⟨(R Z621 u15 15),Z6200,(R Z621 u15 15),(R Z621 u15 15)⟩,(R (R (R Z1920 u69 69) u102 102) u103 103),(R u64 Z3221 64),(R Z4962 u91 91)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6500,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2243,Z3534,(R Z5378 u90 90)⟩,⟨⟨(R Z1205 u20 20),(R Z6865 u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2547 121),Z3806,(R (R Z5662 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5737 u102 102) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,(R Z6899 u116 116),Z1358,Z1358⟩,Z2658,(R Z4211 u102 102)⟩,⟨⟨(R u7 Z337 7),Z5980,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1788,Z7314,Z1788,Z1788⟩,(R u57 Z2947 57),(R (R (R (R Z4811 u12 12) u76 76) u91 91) u124 124)⟩,⟨⟨Z696,(R Z6288 u116 116),Z696,Z696⟩,(R u7 Z1996 7),Z3355,(R Z5046 u127 127)⟩,⟨⟨Z1058,(R Z6648 u116 116),Z1058,Z1058⟩,Z2342,Z3613,(R Z5427 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5772 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 Z1535 126),(R Z6957 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2719,(R Z4415 u124 124)⟩,⟨⟨(R u65 Z427 65),Z6054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1827,(R Z7518 u108 108),Z1827,Z1827⟩,(R u121 Z2964 121),(R (R (R Z4867 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z6368,(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,(R u121 Z2115 121),Z3422,Z5270⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6716 u80 80),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2428,Z3691,(R Z5499 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5827 u127 127),Z141,Z141⟩,⟨(R u1 Z1663 1),Z7024,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2813 126),Z4651⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z6136,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z7828 u108 108) u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4901 u12 12) u76 76) u124 124)⟩,⟨⟨(R u84 Z902 84),(R Z6444 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2187,Z3498,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z6777 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2504 u80 80) u128 128),Z3756,Z5562⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5859 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1740,(R Z7126 u116 116),Z1740,Z1740⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u79 Z629 79),Z6216,(R u79 Z629 79),(R u79 Z629 79)⟩,Z1925,(R u64 (R u62 Z3267 62) 64),Z4975⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z6524,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2248,Z3550,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨(R u96 (R u84 Z1219 84) 96),(R Z6878 u108 108),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2560,Z3830,(R Z5696 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5741 u102 102) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1461,Z6920,Z1461,Z1461⟩,(R Z2663 u116 116),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z341 7),Z6004,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1799,(R Z7411 u80 80),Z1799,Z1799⟩,(R u121 Z2951 121),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z702 u80 80),(R Z6304 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2036,Z3375,(R Z5055 u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6664,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u126 Z2380 126),Z3645,(R (R (R Z5463 u91 91) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5782 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u126 Z1546 126),Z6976,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2743 u54 54) u61 61),(R Z4543 u102 102)⟩,⟨⟨(R Z461 u12 12),Z6076,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1833,Z7556,Z1833,Z1833⟩,(R u57 Z3020 57),(R (R (R Z4881 u12 12) u76 76) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6390,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2123 121),Z3430,Z5288⟩,⟨⟨Z1107,Z6732,Z1107,Z1107⟩,(R (R Z2448 u103 103) u127 127),Z3710,(R (R Z5504 u91 91) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5839,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u65 Z1692 65),(R Z7049 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2826,(R Z4671 u127 127)⟩,⟨⟨(R Z519 u15 15),Z6160,(R Z519 u15 15),(R Z519 u15 15)⟩,Z1876,(R u126 Z3205 126),(R Z4935 u124 124)⟩,⟨⟨Z917,Z6464,Z917,Z917⟩,Z2196,Z3506,(R (R Z5339 u90 90) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z6818,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2509 57),Z3778,(R Z5571 u127 127)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5865 u127 127),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1753,(R Z7150 u116 116),Z1753,Z1753⟩,(R u64 Z2887 64),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u79 Z641 79),(R Z6236 u80 80),(R u79 Z641 79),(R u79 Z641 79)⟩,(R (R Z1945 u46 46) u54 54),Z3317,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z6576,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2259,Z3566,(R (R Z5402 u90 90) u127 127)⟩,⟨⟨Z1235,(R Z6886 u80 80),Z1235,Z1235⟩,(R (R Z2585 u54 54) u58 58),Z3854,(R Z5706 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19631 ok19631)
